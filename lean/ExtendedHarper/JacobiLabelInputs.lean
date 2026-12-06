import ExtendedHarper.JacobiSiteMeasure
import ExtendedHarper.FluxSiteContinuity
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Separation.Connected

/-! Inputs to the cited Johnson–Schwartzman Jacobi gap-labeling proof:
the eastward bond either vanishes identically, or has only finitely many
zero phases. In the latter case a full-measure set of entire orbits is
uncut, without a uniform positive bound on the bonds. -/

noncomputable section
open MeasureTheory Filter Set Topology
namespace ExtendedHarper
set_option maxHeartbeats 1450000

private def eastwardBondPolynomial (α : ℝ) (t : Hoppings) (j : ℤ) : Polynomial ℂ :=
  Polynomial.C ((t.northeast : ℂ)*intMagneticPhase α (landauExponent (1,1) (j,0))) *
      Polynomial.X^2 +
    Polynomial.C (t.east : ℂ)*Polynomial.X +
    Polynomial.C ((t.southeast : ℂ)*intMagneticPhase α (landauExponent (1,-1) (j,0)))

private theorem eastwardBondPolynomial_eval (α : ℝ) (t : Hoppings) (j : ℤ) (φ : AddCircle PhasePeriod) :
    (eastwardBondPolynomial α t j).eval (fourier 1 φ) =
      fourier 1 φ * eastwardBond α t φ j := by
  have h : fourier 1 φ * fourier (-1) φ = 1 := by rw [← fourier_add]; norm_num
  simp only [eastwardBondPolynomial,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_C,Polynomial.eval_X,eastwardBond,eastwardWeight]
  change _ = fourier 1 φ * ((t.east : ℂ) +
    (t.southeast : ℂ)*(intMagneticPhase α (landauExponent (1,-1) (j,0))*fourier (-1) φ) +
    (t.northeast : ℂ)*(intMagneticPhase α (landauExponent (1,1) (j,0))*fourier 1 φ))
  rw [mul_add,mul_add,show
    fourier 1 φ * ((t.southeast : ℂ) * (intMagneticPhase α (landauExponent (1,-1) (j,0))*fourier (-1) φ)) =
      ((t.southeast : ℂ)*intMagneticPhase α (landauExponent (1,-1) (j,0))) *
        (fourier 1 φ*fourier (-1) φ) by ring,h,mul_one]
  ring

theorem eastwardBond_zeroPhases_finite (α : ℝ) (t : Hoppings) (j : ℤ)
    (ht : t.east ≠ 0 ∨ t.southeast ≠ 0 ∨ t.northeast ≠ 0) :
    {φ : AddCircle PhasePeriod | eastwardBond α t φ j = 0}.Finite := by
  let P := eastwardBondPolynomial α t j
  have hP : P ≠ 0 := by
    intro he
    have hc (k : ℕ) : P.coeff k = 0 := by simp [he]
    have h0 := hc 0
    have h1 := hc 1
    have h2 := hc 2
    simp only [P,eastwardBondPolynomial,Polynomial.coeff_add,Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C_mul_X,Polynomial.coeff_C] at h0 h1 h2
    norm_num at h0 h1 h2
    have hz (l : ℤ) : intMagneticPhase α l ≠ 0 := Complex.exp_ne_zero _
    exact ht.elim (fun h => h h1) (fun hu => hu.elim
      (fun h => h (h0.resolve_right (hz _)))
      (fun h => h (h2.resolve_right (hz _))))
  have hF : Function.Injective (fun φ : AddCircle PhasePeriod => fourier 1 φ) := by
    intro φ ψ he
    apply AddCircle.injective_toCircle (show PhasePeriod ≠ 0 by unfold PhasePeriod; positivity)
    apply Subtype.ext
    simpa only [fourier_apply,one_zsmul] using he
  refine ((Polynomial.finite_setOfPred_isRoot hP).preimage hF.injOn).subset ?_
  intro φ hφ
  change P.eval (fourier 1 φ) = 0
  rw [eastwardBondPolynomial_eval,hφ,mul_zero]

theorem ae_eastwardOrbit_uncut (α : ℝ) (t : Hoppings)
    (ht : t.east ≠ 0 ∨ t.southeast ≠ 0 ∨ t.northeast ≠ 0) :
    ∀ᵐ φ ∂(@AddCircle.haarAddCircle PhasePeriod _), ∀ j : ℤ, eastwardBond α t φ j ≠ 0 := by
  let : Nontrivial (AddCircle PhasePeriod) := by
    have hp : 0 < PhasePeriod := phasePeriod_pos.out
    have hh : PhasePeriod/2 ∈ Ico (0 : ℝ) PhasePeriod := ⟨by linarith,by linarith⟩
    refine ⟨⟨((PhasePeriod/2 : ℝ) : AddCircle PhasePeriod),0,?_⟩⟩
    exact fun h => (half_pos hp).ne' ((AddCircle.coe_eq_zero_iff_of_mem_Ico hh).mp h)
  rw [ae_all_iff]
  intro j
  rw [ae_iff]
  simpa only [not_not] using
    (eastwardBond_zeroPhases_finite α t j ht).countable.measure_zero (@AddCircle.haarAddCircle PhasePeriod _)

private theorem pureNorth_phaseEnergy_spectral (α : ℝ) (hα : Irrational α)
    (t : Hoppings) (ha : t.east = 0) (hc : t.southeast = 0) (hd : t.northeast = 0) (φ : ℝ) :
    (2*t.north*Real.cos φ) ∈ realSpectrum (hamiltonian α t) := by
  let ψ : AddCircle PhasePeriod := φ
  let J := eastwardJacobiOperator α t ψ
  let E := 2*t.north*Real.cos φ
  let δ : Row := lp.single 2 (0 : ℤ) 1
  change (E : ℂ) ∈ spectrum ℂ (hamiltonian α t)
  rw [← eastwardJacobi_spectrum_eq_plane α hα t ψ]
  intro hn
  let u := (spectrum.mem_resolventSet_iff.mp hn).unit
  have hu : (u : RowOperator) δ = 0 := by
    rw [IsUnit.unit_spec,Algebra.algebraMap_eq_smul_one]
    ext j
    change ((E : ℂ) • δ - J δ : Row) j = 0
    rw [lp.coeFn_sub,lp.coeFn_smul]
    change (E : ℂ)*δ j - (eastwardJacobiOperator α t ψ) δ j = 0
    rw [eastwardJacobiOperator_apply]
    simp only [jacobiRowAction,eastwardBond,ha,hc,hd,Complex.ofReal_zero,zero_mul,zero_add,
      map_zero,add_zero]
    by_cases hj : j = 0
    · subst j
      have hs : eastwardSiteEnergy α t ψ 0 = E := by
        rw [eastwardSiteEnergy_at_angle]
        simp [E]
      simp [hs]
    · simp [δ,Pi.single_eq_of_ne hj]
  have hh := congrArg (fun f : Row => (↑u⁻¹ : RowOperator) f) hu
  change ((↑u⁻¹ : RowOperator)*(u : RowOperator)) δ = _ at hh
  rw [Units.inv_mul,one_apply_eq_self,map_zero] at hh
  have h0 := congrArg (fun f : Row => f 0) hh
  simp [δ] at h0

/-- The identically cut case in the original eastward row is diagonal,
and has no bounded gaps. -/
theorem no_boundedGap_pureNorth (α : ℝ) (hα : Irrational α)
    (t : Hoppings) (ha : t.east = 0) (hc : t.southeast = 0) (hd : t.northeast = 0)
    (l r : ℝ) : ¬ BoundedGap (hamiltonian α t) l r := by
  intro hg
  let H := hamiltonian α t
  have hnorm : ‖H‖ ≤ 2*|t.north| := by
    simpa [H,fluxUniformNormBound,ha,hc,hd] using hamiltonian_norm_le_fluxUniform α t
  have hb (z : ℝ) (hz : z ∈ realSpectrum H) : |z| ≤ 2*|t.north| := by
    change (z : ℂ) ∈ spectrum ℂ H at hz
    have h := spectrum.norm_le_norm_mul_of_mem hz
    have h₁ : ‖(1 : PlaneOperator)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    have hm := mul_le_of_le_one_right (norm_nonneg H) h₁
    simpa [Complex.norm_real,Real.norm_eq_abs] using (h.trans hm).trans hnorm
  have hb' (z : ℝ) (hz : z ∈ Ioo l r) : |z| ≤ 2*|t.north| := by
    have h₁ := abs_le.mp (hb l hg.2.1)
    have h₂ := abs_le.mp (hb r hg.2.2.1)
    exact abs_le.mpr ⟨h₁.1.trans hz.1.le,hz.2.le.trans h₂.2⟩
  let z := (l+r)/2
  have hz : z ∈ Ioo l r := ⟨by dsimp [z]; linarith [hg.1],by dsimp [z]; linarith [hg.1]⟩
  have he : ∃ φ : ℝ, z = 2*t.north*Real.cos φ := by
    by_cases hb₀ : t.north = 0
    · exact ⟨0,by simpa [hb₀] using abs_eq_zero.mp (le_antisymm (by simpa [hb₀] using hb' z hz) (abs_nonneg _))⟩
    · have hA : 0 < |2*t.north| := abs_pos.mpr (mul_ne_zero (by norm_num) hb₀)
      have hb₁ : |z/(2*t.north)| ≤ 1 := by
        rw [abs_div,div_le_iff₀ hA,one_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
        exact hb' z hz
      obtain ⟨φ,hφ⟩ : z/(2*t.north) ∈ Set.range Real.cos := Real.range_cos.symm ▸ abs_le.mp hb₁
      exact ⟨φ,by simpa only [mul_comm (Real.cos φ)] using
        (div_eq_iff (mul_ne_zero (by norm_num) hb₀)).mp hφ.symm⟩
  obtain ⟨φ,hφ⟩ := he
  exact hg.2.2.2 z hz.1 hz.2 (hφ ▸ pureNorth_phaseEnergy_spectral α hα t ha hc hd φ)

#print axioms ae_eastwardOrbit_uncut
#print axioms no_boundedGap_pureNorth
end ExtendedHarper
