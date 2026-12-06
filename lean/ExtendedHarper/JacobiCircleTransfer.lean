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

theorem restoringCircleBond_continuous (C D x s α : ℝ) :
    Continuous (restoringCircleBond C D x s α) := by
  unfold restoringCircleBond eastwardBond eastwardWeight
  fun_prop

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

def undividedCircleTransfer (C D x y s α : ℝ) (z : ℂ) : JacobiCocycle :=
  fun φ => !![z-(eastwardSiteEnergy α (restoringHops C D x y s) φ 0 : ℂ),-1;
    ((‖restoringCircleBond C D x s α φ‖^2 : ℝ) : ℂ),0]

theorem undividedCircleTransfer_repr (C D x y s α : ℝ) (z : ℂ) (r : ℝ) :
    undividedCircleTransfer C D x y s α z (r : AddCircle PhasePeriod) =
      undividedJacobiTransfer C D x y s α z (r : ℂ) := by
  rw [undividedCircleTransfer,undividedJacobiTransfer,eastwardSiteEnergy_eq_cosine,
    restoringCircleBond_repr,squaredAnalyticBond_eq_norm]
  simp [← Complex.ofReal_cos]

theorem undividedCircleTransfer_continuous (C D x y s α : ℝ) (z : ℂ) :
    Continuous (undividedCircleTransfer C D x y s α z) := by
  have hsite : Continuous (fun φ : AddCircle PhasePeriod =>
      (eastwardSiteEnergy α (restoringHops C D x y s) φ 0 : ℂ)) := by
    unfold eastwardSiteEnergy eastwardWeight
    fun_prop
  have hbond := restoringCircleBond_continuous C D x s α
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  fin_cases i <;> fin_cases j
  · exact continuous_const.sub hsite
  · exact continuous_const
  · exact Complex.continuous_ofReal.comp (hbond.norm.pow 2)
  · exact continuous_const

theorem undividedCircleTransfer_det (C D x y s α : ℝ) (z : ℂ) (φ : AddCircle PhasePeriod) :
    (undividedCircleTransfer C D x y s α z φ).det = ((‖restoringCircleBond C D x s α φ‖^2 : ℝ) : ℂ) := by
  simp [undividedCircleTransfer,Matrix.det_fin_two]

theorem undividedCircleTransfer_log_det (C D x y s α : ℝ) (z : ℂ) (φ : AddCircle PhasePeriod) :
    Real.log ‖(undividedCircleTransfer C D x y s α z φ).det‖ =
      2*Real.log ‖restoringCircleBond C D x s α φ‖ := by
  rw [undividedCircleTransfer_det,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),
    Real.log_pow]
  norm_num

#print axioms undividedCircleTransfer_repr
#print axioms restoringCircleBond_log_mean
#print axioms restoringCircleBond_ae_ne_zero

end ExtendedHarper
