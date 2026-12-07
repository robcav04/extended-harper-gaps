import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import ExtendedHarper.DividedTransfer
import ExtendedHarper.ReflectionTilings

/-! The scalar Thouless formula (Theorem 4.1, Step 1): the finite Dirichlet determinant
is the numerator of the left-Dirichlet entry of the divided transfer product. -/

noncomputable section
namespace ExtendedHarper
open scoped BigOperators Matrix ComplexConjugate

def dirichletMatrix (b : ℕ → ℂ) (V : ℕ → ℝ) (E : ℂ) (n : ℕ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Reflection.tilingMatrix (fun i => E - (V i : ℂ)) (fun i => -b i)
    (fun i => -conj (b i)) 0 n

def dirichletDet (b : ℕ → ℂ) (V : ℕ → ℝ) (E : ℂ) (n : ℕ) : ℂ :=
  (dirichletMatrix b V E n).det

theorem dirichletDet_zero (b : ℕ → ℂ) (V : ℕ → ℝ) (E : ℂ) :
    dirichletDet b V E 0 = 1 := by simp [dirichletDet]

theorem dirichletDet_one (b : ℕ → ℂ) (V : ℕ → ℝ) (E : ℂ) :
    dirichletDet b V E 1 = E - (V 0 : ℂ) := by
  simp [dirichletDet, dirichletMatrix, Reflection.tilingMatrix]

theorem dirichletDet_recurrence (b : ℕ → ℂ) (V : ℕ → ℝ) (E : ℂ) (n : ℕ) :
    dirichletDet b V E (n+2) =
      (E - (V (n+1) : ℂ))*dirichletDet b V E (n+1) -
        (b n * conj (b n))*dirichletDet b V E n := by
  simp only [dirichletDet, dirichletMatrix, Reflection.tilingMatrix_det]
  rw [Reflection.tilingWeight_split_last]
  simp only [zero_add, neg_mul_neg]
  ring

def dirichletWave (b : ℕ → ℂ) (V : ℕ → ℝ) (E : ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => (E-(V 0 : ℂ))/b 0
  | n+2 => ((E-(V (n+1) : ℂ))*dirichletWave b V E (n+1) -
        conj (b n)*dirichletWave b V E n)/b (n+1)

theorem dirichletWave_mul_bonds (b : ℕ → ℂ) (V : ℕ → ℝ) (E : ℂ)
    (hb : ∀ j, b j ≠ 0) (n : ℕ) :
    dirichletWave b V E n * (∏ j ∈ Finset.range n, b j) =
      dirichletDet b V E n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [dirichletWave, dirichletDet_zero]
  | one => simp [dirichletWave, dirichletDet_one, hb]
  | more n h₀ h₁ =>
    rw [dirichletWave, Finset.prod_range_succ, ← mul_assoc]
    rw [mul_right_comm _ (∏ j ∈ Finset.range (n+1), b j) (b (n+1)),
      div_mul_cancel₀ _ (hb (n+1))]
    rw [dirichletDet_recurrence, ← h₀, ← h₁, Finset.prod_range_succ]
    ring

/-- Ordered product of the ordinary divided transfers on an interval.
The left boundary bond is explicit and the first column is independent of it. -/
def dirichletTransfer (b : ℕ → ℂ) (left : ℂ) (V : ℕ → ℝ) (E : ℂ) :
    ℕ → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => 1
  | n+1 =>
      dividedJacobiStep (b n) (if n = 0 then left else b (n-1)) (V n) E *
        dirichletTransfer b left V E n

theorem dirichletTransfer_firstColumn (b : ℕ → ℂ) (left : ℂ) (V : ℕ → ℝ)
    (E : ℂ) (hb : ∀ n, b n ≠ 0) (n : ℕ) :
    dirichletTransfer b left V E n *ᵥ ![1,0] =
      ![dirichletWave b V E n, if n = 0 then 0 else dirichletWave b V E (n-1)] := by
  induction n with
  | zero => simp [dirichletTransfer, dirichletWave]
  | succ n hn =>
    rw [dirichletTransfer, ← Matrix.mulVec_mulVec, hn]
    cases n with
    | zero =>
      simp only [Nat.succ_ne_zero, ite_false, Nat.succ_sub_one,
        dirichletWave]
      apply dividedJacobiStep_advances (hb 0)
      change conj left * 0 + (V 0 : ℂ) * 1 + b 0 * ((E-(V 0 : ℂ))/b 0) = E * 1
      rw [mul_zero, zero_add, mul_one, mul_comm (b 0), div_mul_cancel₀ _ (hb 0)]
      ring
    | succ n =>
      simp only [Nat.succ_ne_zero, ite_false, Nat.succ_sub_one]
      apply dividedJacobiStep_advances (hb (n+1))
      rw [show dirichletWave b V E (n.succ.succ) =
        ((E-(V (n+1) : ℂ))*dirichletWave b V E (n+1) -
          conj (b n)*dirichletWave b V E n)/b (n+1) from rfl,
        mul_comm (b (n+1)), div_mul_cancel₀ _ (hb (n+1))]
      ring

theorem dirichletTransfer_entry_mul_bonds (b : ℕ → ℂ) (left : ℂ) (V : ℕ → ℝ)
    (E : ℂ) (hb : ∀ n, b n ≠ 0) (n : ℕ) :
    dirichletTransfer b left V E n 0 0 * (∏ j ∈ Finset.range n, b j) =
      dirichletDet b V E n := by
  have h := congrFun (dirichletTransfer_firstColumn b left V E hb n) 0
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one, mul_zero, add_zero] at h
  rw [h, dirichletWave_mul_bonds b V E hb]

/-- The finite row with both end bonds cut, prior to subtracting from energy. -/
def finiteComplexJacobi (b : ℕ → ℂ) (V : ℕ → ℝ) (n : ℕ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Reflection.tilingMatrix (fun j => (V j : ℂ)) b (fun j => conj (b j)) 0 n

theorem finiteComplexJacobi_isHermitian (b : ℕ → ℂ) (V : ℕ → ℝ) (n : ℕ) :
    (finiteComplexJacobi b V n).IsHermitian := by
  ext i j
  change conj (finiteComplexJacobi b V n j i) = finiteComplexJacobi b V n i j
  simp only [finiteComplexJacobi, Reflection.tilingMatrix, Matrix.of_apply, zero_add]
  split_ifs
  all_goals try omega
  all_goals simp_all only [map_zero, Complex.conj_ofReal, Complex.conj_conj]

theorem dirichletDet_eq_eval_charpoly (b : ℕ → ℂ) (V : ℕ → ℝ) (E : ℂ) (n : ℕ) :
    dirichletDet b V E n = (finiteComplexJacobi b V n).charpoly.eval E := by
  rw [dirichletDet, Matrix.eval_charpoly]
  congr 1
  ext i j
  by_cases hd : i = j
  · subst j
    simp [dirichletMatrix, finiteComplexJacobi, Reflection.tilingMatrix]
  · have hval : i.val ≠ j.val := fun h => hd (Fin.ext h)
    simp only [dirichletMatrix, finiteComplexJacobi, Reflection.tilingMatrix,
      Matrix.of_apply, Matrix.sub_apply, zero_add, ite_eq_right hval]
    split_ifs <;> simp [Matrix.diagonal_apply_ne _ hd]

/-- A nonreal energy is never a zero of these finite determinants.
Their logarithms are sums over the physical Dirichlet eigenvalues. -/
theorem dirichletDet_log_offReal (b : ℕ → ℂ) (V : ℕ → ℝ) (E : ℂ)
    (hE : E.im ≠ 0) (n : ℕ) :
    let hA := finiteComplexJacobi_isHermitian b V n
    dirichletDet b V E n ≠ 0 ∧
      Real.log ‖dirichletDet b V E n‖ =
        ∑ i : Fin n, Real.log ‖E - (hA.eigenvalues i : ℂ)‖ := by
  intro hA
  have hz (i : Fin n) : E - (hA.eigenvalues i : ℂ) ≠ 0 := by
    intro h
    apply hE
    simpa using congrArg Complex.im (sub_eq_zero.mp h)
  have he : dirichletDet b V E n = (∏ i : Fin n, (E - (hA.eigenvalues i : ℂ))) := by
    rw [dirichletDet_eq_eval_charpoly, hA.charpoly_eq, Polynomial.eval_prod]
    simp
  constructor
  · rw [he]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => hz i)
  · rw [he, norm_prod, Real.log_prod fun i _ => norm_ne_zero_iff.mpr (hz i)]

open MeasureTheory
local notation "𝕋" => AddCircle PhasePeriod
local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)

theorem dirichletTransfer_eq_cocycleProduct (b : 𝕋 → ℂ) (V : 𝕋 → ℝ)
    (ω φ : 𝕋) (E : ℂ) (n : ℕ) :
    dirichletTransfer (fun j => b (φ+j • ω)) (b (φ-ω))
        (fun j => V (φ+j • ω)) E n =
      jacobiCocycleProduct (dividedJacobiCocycle b V ω E) ω n φ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [dirichletTransfer, jacobiCocycleProduct, ih]
    congr 1
    unfold dividedJacobiCocycle
    cases n with
    | zero => simp
    | succ n => simp only [Nat.succ_ne_zero, ite_false, Nat.succ_sub_one, succ_nsmul]; rw [← add_assoc, add_sub_cancel_right]

/-- For one phase, take the logarithm of the exact first-entry formula.
Nonvanishing of the finite determinant suffices (in particular off the real axis). -/
theorem dirichletTransfer_log_entry (b : ℕ → ℂ) (left : ℂ) (V : ℕ → ℝ)
    (E : ℂ) (hb : ∀ n, b n ≠ 0) (n : ℕ) (hD : dirichletDet b V E n ≠ 0) :
    Real.log ‖dirichletTransfer b left V E n 0 0‖ =
      Real.log ‖dirichletDet b V E n‖ -
        ∑ j ∈ Finset.range n, Real.log ‖b j‖ := by
  have he := dirichletTransfer_entry_mul_bonds b left V E hb n
  have hn : dirichletTransfer b left V E n 0 0 ≠ 0 := by
    intro hh
    apply hD
    rw [← he, hh, zero_mul]
  have hp : (∏ j ∈ Finset.range n, ‖b j‖) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => norm_ne_zero_iff.mpr (hb j)
  rw [← he, norm_mul, norm_prod, Real.log_mul (norm_ne_zero_iff.mpr hn) hp,
    Real.log_prod (fun j _ => norm_ne_zero_iff.mpr (hb j)), add_sub_cancel_right]

set_option maxHeartbeats 400000 in
/-- Phase-averaged finite-size Thouless identity for the Dirichlet
entry: each bond contributes exactly the same Haar mean. -/
theorem dirichlet_log_cocycle_entry_mean (b : 𝕋 → ℂ) (V : 𝕋 → ℝ)
    (ω : 𝕋) (E : ℂ) (n : ℕ) (hb : ∀ᵐ φ ∂μ₀, b φ ≠ 0)
    (hlog : Integrable (fun φ => Real.log ‖b φ‖) μ₀)
    (hD : ∀ᵐ φ ∂μ₀,
      dirichletDet (fun j => b (φ+j • ω)) (fun j => V (φ+j • ω)) E n ≠ 0)
    (hDi : Integrable (fun φ =>
      Real.log ‖dirichletDet (fun j => b (φ+j • ω)) (fun j => V (φ+j • ω)) E n‖) μ₀) :
    (∫ φ, Real.log ‖jacobiCocycleProduct (dividedJacobiCocycle b V ω E) ω n φ 0 0‖ ∂μ₀) =
      (∫ φ, Real.log ‖dirichletDet (fun j => b (φ+j • ω)) (fun j => V (φ+j • ω)) E n‖ ∂μ₀) -
        (n : ℝ) * ∫ φ, Real.log ‖b φ‖ ∂μ₀ := by
  let f : 𝕋 → ℝ := fun φ => Real.log ‖b φ‖
  let d : 𝕋 → ℝ := fun φ => Real.log ‖dirichletDet (fun j => b (φ+j • ω))
        (fun j => V (φ+j • ω)) E n‖
  let c : 𝕋 → ℝ := fun φ => Real.log ‖jacobiCocycleProduct
      (dividedJacobiCocycle b V ω E) ω n φ 0 0‖
  let g : 𝕋 → ℝ := fun φ => ∑ j ∈ Finset.range n, f (φ+j • ω)
  change (∫ φ, c φ ∂μ₀) = (∫ φ, d φ ∂μ₀) - (n : ℝ) * ∫ φ, f φ ∂μ₀
  have hT (j : ℕ) : MeasurePreserving (fun φ : 𝕋 => φ+j • ω) μ₀ μ₀ :=
    measurePreserving_add_right μ₀ _
  have hshift (j : ℕ) : ∀ᵐ φ : 𝕋 ∂μ₀, b (φ+j • ω) ≠ 0 :=
    (hT j).quasiMeasurePreserving.ae (p := fun φ : 𝕋 => b φ ≠ 0) hb
  have hbo : ∀ᵐ φ : 𝕋 ∂μ₀, ∀ j : ℕ, b (φ+j • ω) ≠ 0 :=
    ae_all_iff.mpr hshift
  have he : c =ᵐ[μ₀] fun φ => d φ - g φ := by
    filter_upwards [hbo,hD] with φ hφ hd
    have h1 := dirichletTransfer_log_entry (fun j => b (φ+j • ω))
      (b (φ-ω)) (fun j => V (φ+j • ω)) E hφ n hd
    have h2 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => Real.log ‖M 0 0‖)
      (dirichletTransfer_eq_cocycleProduct b V ω φ E n)
    exact h2.symm.trans h1
  have hfi : Integrable f μ₀ := hlog
  have hi (j : ℕ) : Integrable (fun φ : 𝕋 => f (φ+j • ω)) μ₀ := by
    change Integrable (f ∘ fun φ : 𝕋 => φ+j • ω) μ₀
    exact (hT j).integrable_comp_of_integrable hfi
  have hg0 : Integrable (fun φ : 𝕋 => ∑ j ∈ Finset.range n, f (φ+j • ω)) μ₀ :=
    integrable_finsetSum (Finset.range n) (fun j _ => hi j)
  have hg : Integrable g μ₀ := hg0
  have hs : (∫ φ, g φ ∂μ₀) = (n : ℝ) * ∫ φ, f φ ∂μ₀ := by
    change (∫ φ, ∑ j ∈ Finset.range n, f (φ+j • ω) ∂μ₀) = _
    rw [integral_finsetSum _ (fun j _ => hi j)]
    simp_rw [integral_add_right_eq_self (μ := μ₀) f]
    simp [nsmul_eq_mul]
  calc
    (∫ φ, c φ ∂μ₀) = ∫ φ, d φ - g φ ∂μ₀ := integral_congr_ae he
    _ = (∫ φ, d φ ∂μ₀) - ∫ φ, g φ ∂μ₀ := integral_sub (show Integrable d μ₀ from hDi) hg
    _ = _ := congrArg ((∫ φ, d φ ∂μ₀) - ·) hs

/-- At a nonreal energy the finite determinant has a continuous logarithm
of its modulus. This removes the two determinant-side conditions of the
finite phase-averaged identity for continuous Jacobi coefficients. -/
theorem dirichlet_log_cocycle_entry_mean_offReal
    (b : 𝕋 → ℂ) (V : 𝕋 → ℝ) (cb : Continuous b) (cV : Continuous V)
    (ω : 𝕋) (E : ℂ) (hE : E.im ≠ 0) (n : ℕ) (hb : ∀ᵐ φ ∂μ₀, b φ ≠ 0)
    (hlog : Integrable (fun φ => Real.log ‖b φ‖) μ₀) :
    (∫ φ, Real.log ‖jacobiCocycleProduct (dividedJacobiCocycle b V ω E) ω n φ 0 0‖ ∂μ₀) =
      (∫ φ, Real.log ‖dirichletDet (fun j => b (φ+j • ω)) (fun j => V (φ+j • ω)) E n‖ ∂μ₀) -
        (n : ℝ) * ∫ φ, Real.log ‖b φ‖ ∂μ₀ := by
  let D (φ : 𝕋) := dirichletDet (fun j => b (φ+j • ω)) (fun j => V (φ+j • ω)) E n
  have hD (φ : 𝕋) : D φ ≠ 0 :=
    (dirichletDet_log_offReal _ _ E hE n).1
  have hA : Continuous (fun φ : 𝕋 =>
      dirichletMatrix (fun j => b (φ+j • ω)) (fun j => V (φ+j • ω)) E n) := by
    apply continuous_matrix
    intro i j
    simp only [dirichletMatrix, Reflection.tilingMatrix, Matrix.of_apply, zero_add]
    split_ifs
    · exact continuous_const.sub
        (Complex.continuous_ofReal.comp (cV.comp (continuous_id.add continuous_const)))
    · exact (cb.comp (continuous_id.add continuous_const)).neg
    · exact (Complex.continuous_conj.comp (cb.comp (continuous_id.add continuous_const))).neg
    · exact continuous_const
  have hC : Continuous D := hA.matrix_det
  have hi : Integrable (fun φ : 𝕋 => Real.log ‖D φ‖) μ₀ :=
    (hC.norm.log fun φ => norm_ne_zero_iff.mpr (hD φ)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  exact dirichlet_log_cocycle_entry_mean b V ω E n hb hlog (.of_forall hD) hi

end ExtendedHarper
