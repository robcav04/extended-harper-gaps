import ExtendedHarper.JacobiRealRow
import ExtendedHarper.JacobiBondLogMean
import ExtendedHarper.JacobiCocycleProducts

/-! The undivided transfer on the real phase circle. Its determinant
has the logarithm of the squared Jacobi bond, including at cuts. -/

noncomputable section
namespace ExtendedHarper
open MeasureTheory Filter Set
open scoped Matrix Matrix.Norms.L2Operator

local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)

def restoringCircleBond (C D x s α : ℝ) (φ : AddCircle PhasePeriod) : ℂ :=
  eastwardBond α (restoringHops C D x 0 s) φ 0

theorem restoringCircleBond_laurent (C D x s α : ℝ) (φ : AddCircle PhasePeriod) :
    restoringCircleBond C D x s α φ =
      windingLaurent (C : ℂ) (s*x : ℝ) (s^2*D : ℝ)
        (fourier 1 (φ+((Real.pi*α : ℝ) : AddCircle PhasePeriod))) := by
  obtain ⟨r,rfl⟩ := QuotientAddGroup.mk_surjective φ
  unfold restoringCircleBond
  rw [eastwardBond_eq_analyticBond,complexBond_eq_circuit,← QuotientAddGroup.mk_add,
    phase_fourier_real]
  simp [eastCircuitBond,windingLaurent,Reflection.phase_inv,mul_comm]
  exact add_comm _ _

theorem restoringCircleBond_ae_ne_zero {C : ℝ} (hC : 0 < C) (D x s α : ℝ) :
    ∀ᵐ φ : AddCircle PhasePeriod ∂μ₀, restoringCircleBond C D x s α φ ≠ 0 := by
  have ha : (C : ℂ) ≠ 0 := by exact_mod_cast hC.ne'
  let τ : AddCircle PhasePeriod → AddCircle PhasePeriod :=
    fun φ => φ+((Real.pi*α : ℝ) : AddCircle PhasePeriod)
  have ht : MeasurePreserving τ μ₀ μ₀ := measurePreserving_add_right μ₀ _
  have hn : ∀ᵐ φ : AddCircle PhasePeriod ∂μ₀,
      windingLaurent (C : ℂ) (s*x : ℝ) (s^2*D : ℝ) (fourier 1 (τ φ)) ≠ 0 :=
    ht.quasiMeasurePreserving.ae (p := fun ψ =>
      windingLaurent (C : ℂ) (s*x : ℝ) (s^2*D : ℝ) (fourier 1 ψ) ≠ 0)
      (windingLaurent_one_ae_ne_zero _ _ _ ha)
  filter_upwards [hn] with φ hφ
  rw [restoringCircleBond_laurent]
  exact hφ

theorem restoringCircleBond_log_integrable (C D x s α : ℝ) :
    Integrable (fun φ => Real.log ‖restoringCircleBond C D x s α φ‖) μ₀ := by
  let f : AddCircle PhasePeriod → ℝ := fun φ =>
    Real.log ‖windingLaurent (C : ℂ) (s*x : ℝ) (s^2*D : ℝ) (fourier 1 φ)‖
  let τ : AddCircle PhasePeriod → AddCircle PhasePeriod :=
    fun φ => φ+((Real.pi*α : ℝ) : AddCircle PhasePeriod)
  have ht : MeasurePreserving τ μ₀ μ₀ := measurePreserving_add_right μ₀ _
  have hf : Integrable f μ₀ := windingLaurent_log_one_integrable _ _ _
  have h : Integrable (f ∘ τ) μ₀ := ht.integrable_comp_of_integrable hf
  have he : (fun φ => Real.log ‖restoringCircleBond C D x s α φ‖) = f ∘ τ := by
    funext φ
    rw [restoringCircleBond_laurent]
    rfl
  rw [he]
  exact h

private theorem restoringCircleBond_repr (C D x s α r : ℝ) :
    restoringCircleBond C D x s α (r : AddCircle PhasePeriod) = complexBond C D x s α (r : ℂ) := by
  unfold restoringCircleBond
  rw [eastwardBond_eq_analyticBond]
  norm_num

theorem restoringCircleBond_log_mean {C D x s : ℝ} (α : ℝ) (hC : 0 < C)
    (hD : |D| ≤ C) (hx : |x| ≤ C+D) (hs : s ∈ Set.Icc 0 1) :
    (∫ φ, Real.log ‖restoringCircleBond C D x s α φ‖ ∂μ₀) = Real.log C := by
  rw [AddCircle.integral_haarAddCircle,← AddCircle.intervalIntegral_preimage PhasePeriod 0]
  simp only [zero_add,PhasePeriod,smul_eq_mul,restoringCircleBond_repr]
  exact jacobi_bond_log_mean α hC hD hx hs

end ExtendedHarper
