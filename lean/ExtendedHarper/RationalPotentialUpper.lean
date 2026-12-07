import ExtendedHarper.RationalVerticalLog
import ExtendedHarper.RationalPlaneSpectrum

/-! The upper half of the rational proposition: on the plane spectrum
the determinant is bounded by 24 C^q, and a compact torus makes this
upper estimate uniform while the imaginary part is lowered. -/

noncomputable section
namespace ExtendedHarper
open MeasureTheory Set Filter Topology
open scoped Matrix

local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)

theorem verticalHeight_tendsto : Tendsto verticalHeight atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (n : ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  exact tendsto_inv_atTop_zero.comp h

theorem verticalEnergy_tendsto (E : ℝ) : Tendsto (verticalEnergy E) atTop (𝓝 (E : ℂ)) := by
  change Tendsto (fun n : ℕ => (E : ℂ)+(verticalHeight n : ℂ)*Complex.I) atTop (𝓝 (E : ℂ))
  have h := Complex.continuous_ofReal.continuousAt.tendsto.comp verticalHeight_tendsto
  simpa only [verticalEnergy,Function.comp_apply,Complex.ofReal_zero,zero_mul,add_zero] using
    tendsto_const_nhds.add (h.mul_const Complex.I)

theorem boundaryTorus_det_norm_le_on_plane (p : ℤ) (q : ℕ) (hq : 0 < q)
    (hpq : Int.gcd (q : ℤ) p = 1) {C D x y s : ℝ} (hC : 0 < C) (hD : |D| ≤ C)
    (hx : |x| ≤ C+D) (hy : |y| ≤ C+D) (hs : s ∈ Set.Icc 0 1) (E : ℝ)
    (hE : (E : ℂ) ∈ spectrum ℂ (hamiltonian (rationalFlux p q) (restoringHops C D x y s)))
    (k : BlochTorus) :
    ‖((E : ℂ) • 1-boundaryTorusBlock p q hq (restoringHops C D x y s) k.1 k.2).det‖ ≤ 24*C^q := by
  rcases k with ⟨ψ,φ⟩
  obtain ⟨u,rfl⟩ := QuotientAddGroup.mk_surjective ψ
  obtain ⟨v,rfl⟩ := QuotientAddGroup.mk_surjective φ
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have h : (q : ℝ)*(u/q) = u := by rw [mul_comm,div_mul_cancel₀ _ hq']
  rw [boundaryTorusBlock_real,boundaryCircleBlock_real,← h,rationalBoundaryBlock_residual_det]
  exact rationalCharacteristic_norm_le_on_plane_spectrum p q hq hpq hC hD hx hy hs E (u/q) v hE

theorem boundaryTorus_log_continuous (p : ℤ) (q : ℕ) (hq : 0 < q) (t : Hoppings) (z : ℂ)
    (hz : z.im ≠ 0) :
    Continuous (fun k : BlochTorus => Real.log ‖((z : ℂ) • 1-boundaryTorusBlock p q hq t k.1 k.2).det‖) := by
  have h (j : Fin q) := (continuous_log_complex_distance z hz).comp (continuous_blochEigenvalue p q hq t j)
  simp_rw [bloch_log_norm_det_eq_sum p q hq t _ z hz]
  exact continuous_finsetSum _ (fun j _ => h j)

end ExtendedHarper
