import ExtendedHarper.UndividedTransfer
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Subadditive

/-! Ordered transfer products and the elementary subadditive step in
the definition of the mean growth rate used in §4.2. -/

noncomputable section
namespace ExtendedHarper
open MeasureTheory Topology Filter
open scoped Matrix Matrix.Norms.L2Operator
set_option maxHeartbeats 600000

local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)

abbrev JacobiCocycle := AddCircle PhasePeriod → Matrix (Fin 2) (Fin 2) ℂ

def jacobiCocycleProduct (A : JacobiCocycle) (ω : AddCircle PhasePeriod) :
    ℕ → AddCircle PhasePeriod → Matrix (Fin 2) (Fin 2) ℂ
  | 0, _ => 1
  | n+1, φ => A (φ+n • ω)*jacobiCocycleProduct A ω n φ

theorem jacobiCocycleProduct_add (A : JacobiCocycle) (ω : AddCircle PhasePeriod)
    (m n : ℕ) (φ : AddCircle PhasePeriod) :
    jacobiCocycleProduct A ω (m+n) φ =
      jacobiCocycleProduct A ω n (φ+m • ω)*jacobiCocycleProduct A ω m φ := by
  induction n with
  | zero => simp [jacobiCocycleProduct]
  | succ n ih =>
    rw [Nat.add_succ,jacobiCocycleProduct,jacobiCocycleProduct,ih,mul_assoc,
      add_nsmul,add_assoc]

theorem jacobiCocycleProduct_det (A : JacobiCocycle) (ω : AddCircle PhasePeriod) (n : ℕ)
    (φ : AddCircle PhasePeriod) :
    (jacobiCocycleProduct A ω n φ).det = ∏ k ∈ Finset.range n, (A (φ+k • ω)).det := by
  induction n with
  | zero => simp [jacobiCocycleProduct]
  | succ n ih => rw [jacobiCocycleProduct,Matrix.det_mul,ih,Finset.prod_range_succ,mul_comm]

def jacobiCocycleLogMean (A : JacobiCocycle) (ω : AddCircle PhasePeriod) (n : ℕ) : ℝ :=
  ∫ φ, Real.log ‖jacobiCocycleProduct A ω n φ‖ ∂μ₀

theorem jacobiCocycleLogMean_subadditive (A : JacobiCocycle) (ω : AddCircle PhasePeriod)
    (hi : ∀ n, Integrable (fun φ => Real.log ‖jacobiCocycleProduct A ω n φ‖) μ₀)
    (hzero : ∀ n, ∀ᵐ φ ∂μ₀, jacobiCocycleProduct A ω n φ ≠ 0) :
    Subadditive (jacobiCocycleLogMean A ω) := by
  intro m n
  let f (φ : AddCircle PhasePeriod) := Real.log ‖jacobiCocycleProduct A ω n φ‖
  let g (φ : AddCircle PhasePeriod) := Real.log ‖jacobiCocycleProduct A ω m φ‖
  let h (φ : AddCircle PhasePeriod) := Real.log ‖jacobiCocycleProduct A ω (m+n) φ‖
  let τ : AddCircle PhasePeriod → AddCircle PhasePeriod := fun φ => φ+m • ω
  have ht : MeasurePreserving τ μ₀ μ₀ := measurePreserving_add_right μ₀ (m • ω)
  have hf : Integrable f μ₀ := hi n
  have hg : Integrable g μ₀ := hi m
  have hh : Integrable h μ₀ := hi (m+n)
  have hf' : Integrable (f ∘ τ) μ₀ := ht.integrable_comp_of_integrable hf
  have hn' : ∀ᵐ φ : AddCircle PhasePeriod ∂μ₀, jacobiCocycleProduct A ω n (τ φ) ≠ 0 :=
    ht.quasiMeasurePreserving.ae (p := fun φ : AddCircle PhasePeriod =>
      jacobiCocycleProduct A ω n φ ≠ 0) (hzero n)
  have h1 : (∫ φ, h φ ∂μ₀) ≤ ∫ φ, f (φ+m • ω)+g φ ∂μ₀ := by
    apply integral_mono_ae hh (hf'.add hg)
    filter_upwards [hzero (m+n),hn',hzero m] with φ hφ hn hm
    change Real.log ‖jacobiCocycleProduct A ω (m+n) φ‖ ≤
      Real.log ‖jacobiCocycleProduct A ω n (φ+m • ω)‖ +
        Real.log ‖jacobiCocycleProduct A ω m φ‖
    rw [← Real.log_mul (norm_ne_zero_iff.mpr hn) (norm_ne_zero_iff.mpr hm)]
    apply Real.log_le_log (norm_pos_iff.mpr hφ)
    rw [jacobiCocycleProduct_add]
    exact norm_mul_le _ _
  change (∫ φ, h φ ∂μ₀) ≤ ∫ φ, (f ∘ τ) φ+g φ ∂μ₀ at h1
  rw [integral_add hf' hg] at h1
  change (∫ φ, h φ ∂μ₀) ≤ (∫ φ, f (φ+m • ω) ∂μ₀)+(∫ φ, g φ ∂μ₀) at h1
  rw [integral_add_right_eq_self (μ := μ₀) f] at h1
  simpa only [jacobiCocycleLogMean,add_comm _ (∫ φ, g φ ∂μ₀),h,f,g] using h1

theorem jacobiCocycleLogMean_has_growth_rate (A : JacobiCocycle) (ω : AddCircle PhasePeriod)
    (hi : ∀ n, Integrable (fun φ => Real.log ‖jacobiCocycleProduct A ω n φ‖) μ₀)
    (hzero : ∀ n, ∀ᵐ φ ∂μ₀, jacobiCocycleProduct A ω n φ ≠ 0)
    (hbelow : BddBelow (Set.range fun n : ℕ => jacobiCocycleLogMean A ω n / n)) :
    Tendsto (fun n : ℕ => jacobiCocycleLogMean A ω n / n) atTop
      (𝓝 ((jacobiCocycleLogMean_subadditive A ω hi hzero).lim)) :=
  (jacobiCocycleLogMean_subadditive A ω hi hzero).tendsto_lim hbelow

/-- At a rational orbit, products on integral periods are powers of
exactly the same period matrix. -/
theorem jacobiCocycleProduct_mul_period (A : JacobiCocycle) (ω : AddCircle PhasePeriod)
    (q : ℕ) (hω : q • ω = 0) (m : ℕ) (φ : AddCircle PhasePeriod) :
    jacobiCocycleProduct A ω (m*q) φ = (jacobiCocycleProduct A ω q φ)^m := by
  induction m with
  | zero => simp [jacobiCocycleProduct]
  | succ m ih =>
    have hh : (m*q) • ω = 0 := by rw [Nat.mul_comm,mul_nsmul,hω,nsmul_zero]
    rw [Nat.succ_mul,jacobiCocycleProduct_add,ih,hh,add_zero,pow_succ']

#print axioms jacobiCocycleLogMean_has_growth_rate
#print axioms jacobiCocycleProduct_mul_period

end ExtendedHarper
