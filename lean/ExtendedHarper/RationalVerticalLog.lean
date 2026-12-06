import ExtendedHarper.RationalBlochLog

/-! Lower the imaginary part to zero as in §4.1. The infima below are
in the extended line, so no convention for Lean's real log at zero
is used to hide a singularity. -/

noncomputable section
namespace ExtendedHarper
open MeasureTheory Set Filter Topology
open scoped Matrix

local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)

def verticalHeight (n : ℕ) : ℝ := ((n : ℝ)+1)⁻¹

theorem verticalHeight_pos (n : ℕ) : 0 < verticalHeight n := by
  unfold verticalHeight
  positivity

theorem verticalHeight_antitone : Antitone verticalHeight := by
  intro a b hab
  unfold verticalHeight
  exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 1)

def verticalEnergy (E : ℝ) (n : ℕ) : ℂ := (E : ℂ)+(verticalHeight n : ℂ)*Complex.I

theorem verticalEnergy_im (E : ℝ) (n : ℕ) : (verticalEnergy E n).im = verticalHeight n := by
  simp [verticalEnergy,Complex.mul_im]

theorem verticalEnergy_im_ne_zero (E : ℝ) (n : ℕ) : (verticalEnergy E n).im ≠ 0 := by
  rw [verticalEnergy_im]
  exact (verticalHeight_pos n).ne'

theorem verticalEnergy_dist_antitone (E e : ℝ) :
    Antitone fun n => ‖verticalEnergy E n-(e : ℂ)‖ := by
  intro a b hab
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by decide : 2 ≠ 0)).1
  have hf (n : ℕ) : ‖verticalEnergy E n-(e : ℂ)‖^2 = (E-e)^2 + verticalHeight n^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp [verticalEnergy,Complex.mul_im,Complex.mul_re,pow_two]
  rw [hf,hf]
  exact add_le_add_right (pow_le_pow_left₀ (verticalHeight_pos b).le (verticalHeight_antitone hab) 2) _

def siteLogPotential (ν : Measure ℝ) (E : ℝ) : EReal :=
  ⨅ n : ℕ, (siteLogPotentialOffReal ν (verticalEnergy E n) : EReal)

def blochLogPotentialOnReal (p : ℤ) (q : ℕ) (hq : 0 < q) (t : Hoppings) (E : ℝ) : EReal :=
  let b (n : ℕ) : ℝ := (q : ℝ)⁻¹ * ∫ φ : AddCircle PhasePeriod, ∫ ψ : AddCircle PhasePeriod,
    Real.log ‖((verticalEnergy E n) • 1-boundaryTorusBlock p q hq t ψ φ).det‖ ∂μ₀ ∂μ₀
  ⨅ n : ℕ, (b n : EReal)

theorem rationalPlane_logPotential_vertical (p : ℤ) (q : ℕ) (hq : 0 < q) (t : Hoppings) (E : ℝ) :
    siteLogPotential
      (siteEnergyMeasure (hamiltonian (rationalFlux p q) t) (hamiltonian_selfAdjoint (rationalFlux p q) t)) E =
      blochLogPotentialOnReal p q hq t E := by
  unfold siteLogPotential blochLogPotentialOnReal
  congr 1
  funext n
  dsimp only
  rw [← rationalPlane_logPotential_offReal p q hq t (verticalEnergy E n)
    (verticalEnergy_im_ne_zero E n),← mul_assoc,
    inv_mul_cancel₀ (by exact_mod_cast hq.ne' : (q : ℝ) ≠ 0),one_mul]

theorem siteLogPotentialOffReal_vertical_antitone (ν : Measure ℝ) [IsFiniteMeasure ν] {M E : ℝ}
    (hν : ∀ᵐ e ∂ν, e ∈ Icc (-M) M) :
    Antitone fun n => siteLogPotentialOffReal ν (verticalEnergy E n) := by
  intro a b hab
  apply integral_mono
  · exact integrable_continuous_of_ae_compact isCompact_Icc hν
      (continuous_log_complex_distance _ (verticalEnergy_im_ne_zero E b))
  · exact integrable_continuous_of_ae_compact isCompact_Icc hν
      (continuous_log_complex_distance _ (verticalEnergy_im_ne_zero E a))
  · intro e
    exact Real.log_le_log (norm_pos_iff.mpr (sub_real_ne_zero_of_im
      (verticalEnergy_im_ne_zero E b) e)) (verticalEnergy_dist_antitone E e hab)

theorem siteLogPotential_vertical_tendsto (ν : Measure ℝ) [IsFiniteMeasure ν] {M E : ℝ}
    (hν : ∀ᵐ e ∂ν, e ∈ Icc (-M) M) :
    Tendsto (fun n => (siteLogPotentialOffReal ν (verticalEnergy E n) : EReal))
      atTop (𝓝 (siteLogPotential ν E)) :=
  tendsto_atTop_iInf (fun _ _ hab => EReal.coe_le_coe_iff.mpr
    (siteLogPotentialOffReal_vertical_antitone ν hν hab))

#print axioms rationalPlane_logPotential_vertical
#print axioms siteLogPotential_vertical_tendsto

end ExtendedHarper
