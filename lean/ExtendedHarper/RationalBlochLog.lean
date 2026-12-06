import ExtendedHarper.RationalBlochMeasure

/-! The complex-energy log identity in §4.1. At a nonreal energy
multiplying eigenvalue distances and taking logs is legitimate in
every finite fibre, with no discarded exceptional phases. -/

noncomputable section
namespace ExtendedHarper
open MeasureTheory
open scoped Matrix

local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)

def siteLogPotentialOffReal (ν : Measure ℝ) (z : ℂ) : ℝ :=
  ∫ e, Real.log ‖z-(e : ℂ)‖ ∂ν

theorem sub_real_ne_zero_of_im {z : ℂ} (hz : z.im ≠ 0) (e : ℝ) : z-(e : ℂ) ≠ 0 := by
  intro hh
  apply hz
  rw [sub_eq_zero.mp hh]
  exact Complex.ofReal_im e

theorem continuous_log_complex_distance (z : ℂ) (hz : z.im ≠ 0) :
    Continuous fun e : ℝ => Real.log ‖z-(e : ℂ)‖ := by
  apply Continuous.log ((continuous_const.sub Complex.continuous_ofReal).norm)
  intro e
  exact norm_ne_zero_iff.mpr (sub_real_ne_zero_of_im hz e)

theorem bloch_log_norm_det_eq_sum (p : ℤ) (q : ℕ) (hq : 0 < q) (t : Hoppings)
    (k : BlochTorus) (z : ℂ) (hz : z.im ≠ 0) :
    Real.log ‖((z : ℂ) • 1-boundaryTorusBlock p q hq t k.1 k.2).det‖ =
      ∑ j : Fin q, Real.log ‖z-(blochEigenvalue p q hq t j k : ℂ)‖ := by
  rw [blochEigenvalue_det_product,norm_prod,Real.log_prod]
  intro j _
  exact norm_ne_zero_iff.mpr (sub_real_ne_zero_of_im hz _)

theorem rationalPlane_logPotential_offReal (p : ℤ) (q : ℕ) (hq : 0 < q) (t : Hoppings)
    (z : ℂ) (hz : z.im ≠ 0) :
    (q : ℝ)*siteLogPotentialOffReal
      (siteEnergyMeasure (hamiltonian (rationalFlux p q) t) (hamiltonian_selfAdjoint (rationalFlux p q) t)) z =
      ∫ φ : AddCircle PhasePeriod, ∫ ψ : AddCircle PhasePeriod,
        Real.log ‖((z : ℂ) • 1-boundaryTorusBlock p q hq t ψ φ).det‖ ∂μ₀ ∂μ₀ := by
  let f (e : ℝ) : ℝ := Real.log ‖z-(e : ℂ)‖
  have hf : Continuous f := continuous_log_complex_distance z hz
  have hfi (j : Fin q) := integrable_blochEigenvalue_comp p q hq t j f hf
  let F (k : BlochTorus) := Real.log ‖((z : ℂ) • 1-boundaryTorusBlock p q hq t k.1 k.2).det‖
  have hF (k : BlochTorus) :
      F k = ∑ j : Fin q, f (blochEigenvalue p q hq t j k) :=
    bloch_log_norm_det_eq_sum p q hq t k z hz
  have hI : Integrable F blochHaar := by
    rw [show F = (fun k => ∑ j : Fin q, f (blochEigenvalue p q hq t j k)) from funext hF]
    exact integrable_finsetSum _ (fun j _ => hfi j)
  have hr := integral_prod_symm F hI
  change _ = ∫ φ, ∫ ψ, F (ψ,φ) ∂μ₀ ∂μ₀
  rw [← hr,siteLogPotentialOffReal,siteEnergyMeasure_eq_blochEnergyMeasure p q hq t,
    integral_blochEnergyMeasure p q hq t _ hf,← mul_assoc,
    mul_inv_cancel₀ (by exact_mod_cast hq.ne' : (q : ℝ) ≠ 0),one_mul]
  simp_rw [hF]
  rw [integral_finsetSum _ (fun j _ => hfi j)]

#print axioms rationalPlane_logPotential_offReal

end ExtendedHarper
