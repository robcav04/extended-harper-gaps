import ExtendedHarper.JMZeroExponent
import ExtendedHarper.FluxLift
import ExtendedHarper.JMSpectralPullback
import ExtendedHarper.ScalarThoulessIntegral

/-! Theorem 4.1, Step 3: the restoring path is placed in the closed regions II and III
of the Jitomirskaya–Marx zero-exponent theorem, with the signed energy normalisation. -/

noncomputable section
namespace ExtendedHarper

open Set Filter MeasureTheory Topology

local notation "𝕋" => AddCircle PhasePeriod
local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)

/-- The printed north-surviving reduction uses Region III, including
equalities and bonds with zeros. -/
theorem jmAxial_north_vanishing_closed {α C D x y s E : ℝ}
    (hα : Irrational α) (hC : 0 < C) (hD : |D| ≤ C)
    (hx : |x| ≤ C+D) (hy : |y| ≤ C+D) (hs : s ∈ Icc 0 1)
    (hn : s*y ≠ 0) (hE : E ∈ realSpectrum (hamiltonian α (restoringHops C D x y s))) :
    physicalDividedLyapunov α C D x y s (E : ℂ) = 0 := by
  let t := restoringHops C D x y s
  let b := |s*y|
  let q := axialEnergySign t / b
  let c : EHCouplings := ⟨s^2*D/b,s*|x|/b,C/b⟩
  let p : ℝ × ℝ × ℝ := (c.leftDiagonal,c.axis,c.rightDiagonal)
  let u := jmCanonicalHops p
  have hb : 0 < b := abs_pos.mpr hn
  have hcanon : axialUnitHops t = u := by
    simp [u,p,c,axialUnitHops,t,restoringHops,jmCanonicalHops,b,
      mul_ne_zero_iff.mp hn,abs_mul s x,abs_of_nonneg hs.1]
  have hμ₀ := axialUnitHops_siteEnergyMeasure α t
  rw [hcanon] at hμ₀
  have hμ :
      siteEnergyMeasure (hamiltonian α u) (hamiltonian_selfAdjoint α u) =
        Measure.map (fun z : ℝ => q*z) (siteEnergyMeasure (hamiltonian α t) (hamiltonian_selfAdjoint α t)) := by
    rw [hμ₀]
    congr 1
    funext z
    change (axialEnergySign t*z)/b = (axialEnergySign t/b)*z
    ring
  have hsign : |axialEnergySign t| = 1 := by
    have hh := axialEnergySign_mul_self t
    rw [← Real.sqrt_sq_eq_abs, pow_two, hh, Real.sqrt_one]
  have hqabs : |q| = b⁻¹ := by
    simp [q,abs_div,hsign,abs_of_pos hb]
  have hq : q ≠ 0 := by
    apply abs_ne_zero.mp
    rw [hqabs]
    exact inv_ne_zero hb.ne'
  have hspec : ((q*E : ℝ) : ℂ) ∈ spectrum ℂ (jmCanonicalRow α p) := by
    unfold jmCanonicalRow
    rw [eastwardJacobi_spectrum_eq_plane α hα]
    change q*E ∈ realSpectrum (hamiltonian α u)
    exact jmAllPaths_spectral_map hμ hE
  have hreg : c.regionIII := jmAxial_actual_regionIII hC hD hx hy hs hn
  have hz : eastwardDividedLyapunov α u ((q*E : ℝ) : ℂ) = 0 :=
    (jm_zeroExponent_closedRegions α hα c (Or.inr hreg) (q*E) hspec).1
  have hC' : 0 < C/b := div_pos hC hb
  have hD' : |s^2*D/b| ≤ C/b := by
    rw [abs_div, abs_of_pos hb, div_le_div_iff_of_pos_right hb, abs_mul, abs_of_nonneg (sq_nonneg s)]
    have hs₂ : s^2 ≤ 1 := by nlinarith [mul_nonneg hs.1 (sub_nonneg.mpr hs.2)]
    exact (mul_le_of_le_one_left (abs_nonneg D) hs₂).trans hD
  have hx' : |(s*|x|/b)| ≤ C/b+s^2*D/b := by
    rw [abs_of_nonneg (div_nonneg (mul_nonneg hs.1 (abs_nonneg x)) hb.le), add_comm]
    exact (le_max_right (1 : ℝ) c.axis).trans hreg.2
  have hm (φ : 𝕋) :
      ‖eastwardBond α u φ 0‖ = ‖restoringCircleBond (C/b) (s^2*D/b) (s*|x|/b) 1 α φ‖ := by
    change ‖eastwardBond α u φ 0‖ =
      ‖eastwardBond α (restoringHops (C/b) (s^2*D/b) (s*|x|/b) 1 1) φ 0‖
    have he : u = restoringHops (C/b) (s^2*D/b) (s*|x|/b) 1 1 := by
      simp [u,p,c,jmCanonicalHops,restoringHops]
    rw [he]
  obtain ⟨ha,hi,hlog⟩ := eastwardMatched_bond_data α u (C/b) (s^2*D/b) (s*|x|/b) hC' hD' hx' hm
  have hp := eastwardDividedThouless_real α u (q*E) ha hi
  rw [hz, zero_add, hlog] at hp
  have he := jmAllPaths_pullback_floor hC hD hx hs hq hμ hp
  rw [hqabs, Real.log_inv, Real.log_div hC.ne' hb.ne'] at he
  linarith

/-- For two vanishing axial hops the parity squares have doubled
irrational flux and, after normalization, a constant Region II bond. -/
theorem jmParity_vanishing_closed {α C D x y s E : ℝ}
    (hα : Irrational α) (hC : 0 < C) (hD : |D| ≤ C)
    (hx : s*x = 0) (hy : s*y = 0) (hxs : |x| ≤ C+D)
    (hs : s ∈ Icc 0 1) (hF : s^2*D ≠ 0)
    (hE : E ∈ realSpectrum (hamiltonian α (restoringHops C D x y s))) :
    physicalDividedLyapunov α C D x y s (E : ℂ) = 0 := by
  let a := C/|s^2*D|
  let e := E/(s^2*D)
  let u := paritySquareHops a 1
  have ha : 0 < a := div_pos hC (abs_pos.mpr hF)
  have hirr := parity_irrational hα
  have hspec : (e : ℂ) ∈ spectrum ℂ (jmCanonicalRow (2*α) (0,a,0)) := by
    unfold jmCanonicalRow
    rw [eastwardJacobi_spectrum_eq_plane (2*α) hirr]
    change e ∈ realSpectrum (hamiltonian (2*α) u)
    exact jmParity_spectral_normalize hC hx hy hF hE
  have hz : eastwardDividedLyapunov (2*α) u (e : ℂ) = 0 :=
    (jm_zeroExponent_closedRegions (2*α) hirr (parityCouplings C D s)
      (Or.inl (parityCouplings_regionII hD hs hF)) e hspec).1
  have hne : ∀ᵐ φ ∂μ₀, eastwardBond (2*α) u φ 0 ≠ 0 := by
    exact Eventually.of_forall (fun φ => by simp [u, ha.ne'])
  have hi : Integrable (fun φ => Real.log ‖eastwardBond (2*α) u φ 0‖) μ₀ := by
    simp [u]
  have hlog : (∫ φ, Real.log ‖eastwardBond (2*α) u φ 0‖ ∂μ₀) = Real.log a := by
    simp only [u, paritySquare_bond, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ha, integral_const, probReal_univ, one_smul]
  have hp := eastwardDividedThouless_real (2*α) u e hne hi
  rw [hz, zero_add, hlog] at hp
  have hpar := jmParity_real_floor hα hC hD hx hy hxs hs hF (E := E) (by
    intro a' _ _
    exact EReal.coe_injective ((jmParitySquare_potential ha).symm.trans hp))
  have ht := (southeastThouless_real α C D x y s E hC hD hxs hs).2
  have hh : ((physicalDividedLyapunov α C D x y s (E : ℂ) + Real.log C : ℝ) : EReal) =
      (Real.log C : EReal) := ht.symm.trans hpar
  linarith [EReal.coe_injective hh]

/-- The printed axial, parity-square, and free-chain cases exhaust the
restoring path; use the same scalar identity to return from each row. -/
theorem physicalDivided_vanishing_of_closedRegions
    (α : ℝ) (hα : Irrational α) (C D x y s E : ℝ)
    (hC : 0 < C) (hD : |D| ≤ C) (hx : |x| ≤ C+D) (hy : |y| ≤ C+D)
    (hs : s ∈ Icc 0 1) (hE : E ∈ realSpectrum (hamiltonian α (restoringHops C D x y s))) :
    physicalDividedLyapunov α C D x y s (E : ℂ) = 0 := by
  by_cases hn : s*y = 0
  · by_cases he : s*x = 0
    · by_cases hF : s^2*D = 0
      · change (E : ℂ) ∈ spectrum ℂ (hamiltonian α (restoringHops C D x y s)) at hE
        exact tendsto_nhds_unique (southeastThouless_real α C D x y s E hC hD hx hs).1
            (freeSoutheast_spectral_zero_growth hC he hn hF hE)
      · exact jmParity_vanishing_closed hα hC hD he hn hx hs hF hE
    · let t := restoringHops C D x y s
      let u := restoringHops C D y x s
      have hμ := siteEnergyMeasure_transposeHops α t
      change siteEnergyMeasure (hamiltonian α t) _ = siteEnergyMeasure (hamiltonian α u) _ at hμ
      have hEu : E ∈ realSpectrum (hamiltonian α u) := by
        rw [← originalFloor_realSpectrum_eq_of_siteEnergyMeasure_eq α t u hμ]
        exact hE
      have hz := jmAxial_north_vanishing_closed hα hC hD hy hx hs he hEu
      have hu := (southeastThouless_real α C D y x s E hC hD hy hs).2
      change siteLogPotential (siteEnergyMeasure (hamiltonian α u) _) E =
        ((physicalDividedLyapunov α C D y x s (E : ℂ) + Real.log C : ℝ) : EReal) at hu
      rw [hz, zero_add, ← hμ] at hu
      have ht := (southeastThouless_real α C D x y s E hC hD hx hs).2
      have hh : ((physicalDividedLyapunov α C D x y s (E : ℂ) + Real.log C : ℝ) : EReal) =
          (Real.log C : EReal) := ht.symm.trans hu
      linarith [EReal.coe_injective hh]
  · exact jmAxial_north_vanishing_closed hα hC hD hx hy hs hn hE

/-- The floor package via precisely the printed closed-region cases. -/
theorem restoringFloor_all : FloorInputs := by
  apply floorInputs_of_nonfreeVanishing
  intro α hα C D x y hC hD hx hy s hs _ E hE
  change E ∈ realSpectrum (hamiltonian α (restoringHops C D x y s)) at hE
  exact physicalDivided_vanishing_of_closedRegions α hα C D x y s E hC hD hx hy hs hE

end ExtendedHarper
