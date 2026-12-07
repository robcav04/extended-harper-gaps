import Mathlib.Analysis.CStarAlgebra.Matrix
import ExtendedHarper.ScalarThouless
import ExtendedHarper.TransferHilbertEnergy

/-! The uniform off-axis transfer bound starts with the two finite
Dirichlet endpoint Green functions and the off-real resolvent bound. -/

noncomputable section
namespace ExtendedHarper
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexConjugate

theorem hermitian_resolvent_norm_le {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) {E : ℂ} (hE : E.im ≠ 0) :
    ‖(algebraMap ℂ (Matrix (Fin N) (Fin N) ℂ) E - A)⁻¹‖ ≤ |E.im|⁻¹ := by
  let M := Matrix (Fin N) (Fin N) ℂ
  let U : M := hA.eigenvectorUnitary
  let F := Unitary.conjStarAlgAut ℂ M hA.eigenvectorUnitary
  let d : Fin N → ℂ := fun j => E - (hA.eigenvalues j : ℂ)
  let D := Matrix.diagonal d
  let K := Matrix.diagonal fun j => (d j)⁻¹
  have hd (j : Fin N) : d j ≠ 0 := by
    intro hz
    apply hE
    simpa [d] using congrArg Complex.im hz
  have hdiag : algebraMap ℂ M E - A = F D := by
    rw [show A = F (Matrix.diagonal fun j => (hA.eigenvalues j : ℂ)) from hA.spectral_theorem,
      ← AlgHomClass.commutes F E, ← map_sub, Matrix.algebraMap_eq_diagonal, Matrix.diagonal_sub]; rfl
  have hunitD : IsUnit D.det := by
    rw [Matrix.det_diagonal]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun j _ => hd j)
  have hunitFD : IsUnit (F D).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      (((Matrix.isUnit_iff_isUnit_det _).mpr hunitD).map F.toMonoidHom)
  have hDK : D*K = 1 := by
    rw [show D = Matrix.diagonal d from rfl, show K = Matrix.diagonal (fun j => (d j)⁻¹) from rfl,
      Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    ext j
    exact mul_inv_cancel₀ (hd j)
  have he : (F D)⁻¹ = F K := by
    have hmul : F D * F K = 1 := by rw [← map_mul, hDK, map_one]
    calc
      (F D)⁻¹ = (F D)⁻¹ * (F D * F K) := by rw [hmul, mul_one]
      _ = F K := by rw [← mul_assoc, Matrix.nonsing_inv_mul _ hunitFD, one_mul]
  rw [hdiag, he]
  change ‖F K‖ ≤ _
  rw [show ‖F K‖ = ‖K‖ by
    dsimp [F]
    simp only [← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
      CStarRing.norm_coe_unitary_mul]]
  rw [show K = Matrix.diagonal (fun j => (d j)⁻¹) from rfl, Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  rw [norm_inv]
  apply inv_anti₀ (abs_pos.mpr hE)
  simpa [d] using Complex.abs_im_le_norm (d j)

/-- The entry is the determinant of the principal minor deleting that
site, divided by the entire Dirichlet determinant. -/
theorem inverse_diagonal_eq_minor {n : ℕ}
    (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) (j : Fin (n+1)) :
    A⁻¹ j j = (A.submatrix j.succAbove j.succAbove).det / A.det := by
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv,
    Matrix.adjugate_fin_succ_eq_det_submatrix]
  have h : (-1 : ℂ)^((j.val : ℕ)+j.val) = 1 := by rw [pow_add, ← mul_pow]; norm_num
  rw [h, one_mul, div_eq_mul_inv, mul_comm]

private theorem dirichletMatrix_eq_scalar_sub (b : ℕ → ℂ) (V : ℕ → ℝ) (E : ℂ) (n : ℕ) :
    dirichletMatrix b V E n =
      algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) E - finiteComplexJacobi b V n := by
  ext i j
  rw [Matrix.algebraMap_eq_diagonal]
  by_cases hd : i = j
  · subst j
    simp [dirichletMatrix, finiteComplexJacobi, Reflection.tilingMatrix]
  · have hv : i.val ≠ j.val := fun h => hd (Fin.ext h)
    simp only [dirichletMatrix, finiteComplexJacobi, Reflection.tilingMatrix,
      Matrix.of_apply, Matrix.sub_apply, Matrix.diagonal_apply_ne _ hd, zero_add, ite_eq_right hv]
    split_ifs <;> simp

theorem dirichletMatrix_tail (b : ℕ → ℂ) (V : ℕ → ℝ) (E : ℂ) (n : ℕ) :
    (dirichletMatrix b V E (n+1)).submatrix Fin.succ Fin.succ =
      dirichletMatrix (fun j => b (j+1)) (fun j => V (j+1)) E n := by
  ext i j
  simp [dirichletMatrix, Reflection.tilingMatrix, Matrix.submatrix_apply, Fin.val_succ]

theorem dirichletMatrix_head (b : ℕ → ℂ) (V : ℕ → ℝ) (E : ℂ) (n : ℕ) :
    (dirichletMatrix b V E (n+1)).submatrix Fin.castSucc Fin.castSucc =
      dirichletMatrix b V E n := by
  ext i j
  rfl

/-- Removing either endpoint gives a consecutive Dirichlet interval;
the normalized minor is bounded uniformly in the interval and phase. -/
theorem dirichlet_endpoint_ratios_le (b : ℕ → ℂ) (V : ℕ → ℝ)
    {E : ℂ} (hE : E.im ≠ 0) (n : ℕ) :
    ‖dirichletDet (fun j => b (j+1)) (fun j => V (j+1)) E n /
      dirichletDet b V E (n+1)‖ ≤ |E.im|⁻¹ ∧
    ‖dirichletDet b V E n / dirichletDet b V E (n+1)‖ ≤ |E.im|⁻¹ := by
  let A := dirichletMatrix b V E (n+1)
  have hnorm : ‖A⁻¹‖ ≤ |E.im|⁻¹ := by
    change ‖(dirichletMatrix b V E (n+1))⁻¹‖ ≤ _
    rw [dirichletMatrix_eq_scalar_sub]
    exact hermitian_resolvent_norm_le (finiteComplexJacobi_isHermitian b V _) hE
  have hentry (j : Fin (n+1)) : ‖A⁻¹ j j‖ ≤ |E.im|⁻¹ :=
    (matrix_l2_entry_le A⁻¹ j j).trans hnorm
  constructor
  · have hz := hentry 0
    rw [inverse_diagonal_eq_minor, Fin.succAbove_zero,
      dirichletMatrix_tail] at hz
    exact hz
  · have hz := hentry (Fin.last n)
    rw [inverse_diagonal_eq_minor, Fin.succAbove_last,
      dirichletMatrix_head] at hz
    exact hz

theorem dirichletTransfer_split_first (b : ℕ → ℂ) (left : ℂ) (V : ℕ → ℝ)
    (E : ℂ) (n : ℕ) :
    dirichletTransfer b left V E (n+1) =
      dirichletTransfer (fun j => b (j+1)) (b 0) (fun j => V (j+1)) E n *
        dividedJacobiStep (b 0) left (V 0) E := by
  induction n with
  | zero => simp [dirichletTransfer]
  | succ n ih =>
    rw [dirichletTransfer, ih, dirichletTransfer, ← mul_assoc]
    congr 3
    cases n <;> simp

theorem dirichletTransfer_secondColumn_entry (b : ℕ → ℂ) (left : ℂ) (V : ℕ → ℝ)
    (E : ℂ) (n : ℕ) (i : Fin 2) :
    dirichletTransfer b left V E (n+1) i 1 =
      dirichletTransfer (fun j => b (j+1)) (b 0) (fun j => V (j+1)) E n i 0 *
        ((-conj left) / b 0) := by
  rw [dirichletTransfer_split_first, Matrix.mul_apply, Fin.sum_univ_two]
  let T := dirichletTransfer (fun j => b (j+1)) (b 0) (fun j => V (j+1)) E n
  change T i 0 * ((b 0)⁻¹ * (-conj left)) +
    T i 1 * ((b 0)⁻¹ * 0) = T i 0 * ((-conj left)/b 0)
  simp only [mul_zero, add_zero, div_eq_mul_inv, mul_comm (b 0)⁻¹ (-conj left)]

theorem dirichletTransfer_entry_eq_quotient (b : ℕ → ℂ) (left : ℂ) (V : ℕ → ℝ)
    (E : ℂ) (hb : ∀ j, b j ≠ 0) (n : ℕ) :
    dirichletTransfer b left V E n 0 0 =
      dirichletDet b V E n / (∏ j ∈ Finset.range n, b j) := by
  apply (eq_div_iff (Finset.prod_ne_zero_iff.mpr (fun j _ => hb j))).mpr
  exact dirichletTransfer_entry_mul_bonds b left V E hb n

theorem dirichletTransfer_lower_entry_eq_quotient (b : ℕ → ℂ) (left : ℂ)
    (V : ℕ → ℝ) (E : ℂ) (hb : ∀ j, b j ≠ 0) (n : ℕ) :
    dirichletTransfer b left V E (n+1) 1 0 =
      dirichletDet b V E n / (∏ j ∈ Finset.range n, b j) := by
  have h := congrFun (dirichletTransfer_firstColumn b left V E hb (n+1)) 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, mul_one, mul_zero, add_zero, Nat.succ_ne_zero, ite_false,
    Nat.succ_sub_one] at h
  rw [h]
  exact (eq_div_iff (Finset.prod_ne_zero_iff.mpr (fun j _ => hb j))).mpr
    (dirichletWave_mul_bonds b V E hb n)

private theorem bond_product_tail (b : ℕ → ℂ) (n : ℕ) :
    (∏ j ∈ Finset.range (n+1), b j) = b 0 * ∏ j ∈ Finset.range n, b (j+1) := by
  rw [Finset.prod_range_succ', mul_comm]

/-- Each entry besides the Dirichlet entry is that entry times endpoint
bond factors and at most two consecutive principal-minor ratios. No
off-diagonal Green entry estimate is needed. -/
theorem dirichletTransfer_entries_via_ratios (b : ℕ → ℂ) (left : ℂ)
    (V : ℕ → ℝ) {E : ℂ} (hE : E.im ≠ 0) (hb : ∀ j, b j ≠ 0) (n : ℕ) :
    let T := dirichletTransfer b left V E (n+2)
    let D := dirichletDet b V E (n+2)
    let L := dirichletDet (fun j => b (j+1)) (fun j => V (j+1)) E (n+1)
    let R := dirichletDet b V E (n+1)
    let I := dirichletDet (fun j => b (j+1)) (fun j => V (j+1)) E n
    T 0 0 ≠ 0 ∧
    T 1 0 = (R/D) * b (n+1) * T 0 0 ∧
    T 0 1 = (L/D) * (-conj left) * T 0 0 ∧
    T 1 1 = ((I/L)*(L/D)) * (b (n+1) * (-conj left)) * T 0 0 := by
  intro T D L R I
  let P (k : ℕ) := ∏ j ∈ Finset.range k, b j
  let Q (k : ℕ) := ∏ j ∈ Finset.range k, b (j+1)
  have hp (k : ℕ) : P k ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ => hb j)
  have hq (k : ℕ) : Q k ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ => hb (j+1))
  have hD : D ≠ 0 := (dirichletDet_log_offReal _ _ E hE _).1
  have hL : L ≠ 0 := (dirichletDet_log_offReal _ _ E hE _).1
  have h00 : T 0 0 = D / P (n+2) := dirichletTransfer_entry_eq_quotient b left V E hb _
  have h10 : T 1 0 = R / P (n+1) := dirichletTransfer_lower_entry_eq_quotient b left V E hb _
  have h01 : T 0 1 = L / Q (n+1) * ((-conj left)/b 0) := by
    dsimp only [T]
    rw [dirichletTransfer_secondColumn_entry, dirichletTransfer_entry_eq_quotient
      _ _ _ _ (fun j => hb (j+1))]
  have h11 : T 1 1 = I / Q n * ((-conj left)/b 0) := by
    dsimp only [T]
    rw [dirichletTransfer_secondColumn_entry, dirichletTransfer_lower_entry_eq_quotient
      _ _ _ _ (fun j => hb (j+1))]
  have hP : P (n+2) = P (n+1) * b (n+1) := Finset.prod_range_succ b (n+1)
  have hQ : Q (n+1) = Q n * b (n+1) := Finset.prod_range_succ (fun j => b (j+1)) n
  have hPQ : P (n+2) = b 0 * Q (n+1) := bond_product_tail b (n+1)
  refine ⟨by rw [h00]; exact div_ne_zero hD (hp _), ?_, ?_, ?_⟩
  · rw [h00, h10, hP]
    field_simp [hD, hp, hb]
  · rw [h00, h01, hPQ]
    field_simp [hD, hq, hb]
  · rw [h00, h11, hPQ, hQ]
    field_simp [hD, hL, hq, hb]

private theorem matrix_two_norm_le_of_entries (M : Matrix (Fin 2) (Fin 2) ℂ)
    {r : ℝ} (hr : 0 ≤ r) (hM : ∀ i j, ‖M i j‖ ≤ r) : ‖M‖ ≤ 8*r := by
  refine (matrix_norm_le_four_transferHilbert M).trans ?_
  have ht : ‖transferHilbert M‖ ≤ 2*r := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [EuclideanSpace.norm_sq_eq]
    calc
      _ ≤ ∑ _ : Fin 2 × Fin 2, r^2 := Finset.sum_le_sum fun p _ =>
        pow_le_pow_left₀ (norm_nonneg _) (hM p.1 p.2) 2
      _ = _ := by simp [Finset.sum_const,nsmul_eq_mul]; ring
  linarith

/-- The full transfer norm and the upper left entry are comparable
with constants independent of the interval and phase. -/
theorem dirichletTransfer_offReal_norm_comparison (b : ℕ → ℂ) (left : ℂ)
    (V : ℕ → ℝ) {E : ℂ} (hE : E.im ≠ 0) (hb : ∀ j, b j ≠ 0)
    {B : ℝ} (hB : 0 ≤ B) (hleft : ‖left‖ ≤ B) (hbound : ∀ j, ‖b j‖ ≤ B) (n : ℕ) :
    let T := dirichletTransfer b left V E (n+2)
    ‖T 0 0‖ ≤ ‖T‖ ∧ ‖T‖ ≤ (8*(1+B*|E.im|⁻¹)^2) * ‖T 0 0‖ := by
  intro T
  refine ⟨matrix_l2_entry_le T 0 0, ?_⟩
  let a : ℝ := |E.im|⁻¹
  have ha : 0 ≤ a := by positivity
  let k : ℝ := (1+B*a)^2
  have hk : 0 ≤ k := sq_nonneg _
  obtain ⟨_, h10, h01, h11⟩ := dirichletTransfer_entries_via_ratios b left V hE hb n
  obtain ⟨hL, hR⟩ := dirichlet_endpoint_ratios_le b V hE (n+1)
  obtain ⟨_, hI⟩ := dirichlet_endpoint_ratios_le (fun j => b (j+1)) (fun j => V (j+1)) hE n
  have h₁ : 1 ≤ k := by dsimp [k]; nlinarith [mul_nonneg hB ha, sq_nonneg (B*a)]
  have h₂ : a*B ≤ k := by dsimp [k]; nlinarith [mul_nonneg hB ha, sq_nonneg (B*a)]
  have h₃ : (a*a)*(B*B) ≤ k := by dsimp [k]; nlinarith [mul_nonneg hB ha]
  suffices h : ∀ i j, ‖T i j‖ ≤ k*‖T 0 0‖ by
    have hh := matrix_two_norm_le_of_entries T (mul_nonneg hk (norm_nonneg _)) h
    convert hh using 1
    ring
  intro i j
  fin_cases i <;> fin_cases j
  · exact le_mul_of_one_le_left (norm_nonneg _) h₁
  · change ‖T 0 1‖ ≤ _
    rw [show T 0 1 = _ from h01, norm_mul, norm_mul, norm_neg, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul hL hleft (norm_nonneg _) ha).trans h₂) (norm_nonneg _)
  · change ‖T 1 0‖ ≤ _
    rw [show T 1 0 = _ from h10, norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul hR (hbound (n+1)) (norm_nonneg _) ha).trans h₂) (norm_nonneg _)
  · change ‖T 1 1‖ ≤ _
    rw [show T 1 1 = _ from h11, norm_mul, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul
      (mul_le_mul hI hL (norm_nonneg _) ha) (mul_le_mul (hbound (n+1)) hleft (norm_nonneg _) hB)
      (by positivity) (by positivity)).trans h₃) (norm_nonneg _)

/-- The additive logarithmic error is uniform in the interval length and
vanishes after dividing by the number of sites. -/
theorem dirichletTransfer_offReal_log_error (b : ℕ → ℂ) (left : ℂ)
    (V : ℕ → ℝ) {E : ℂ} (hE : E.im ≠ 0) (hb : ∀ j, b j ≠ 0)
    {B : ℝ} (hB : 0 ≤ B) (hleft : ‖left‖ ≤ B) (hbound : ∀ j, ‖b j‖ ≤ B) (n : ℕ) :
    let T := dirichletTransfer b left V E (n+2)
    0 ≤ Real.log ‖T‖ - Real.log ‖T 0 0‖ ∧
      Real.log ‖T‖ - Real.log ‖T 0 0‖ ≤ Real.log (8*(1+B*|E.im|⁻¹)^2) := by
  intro T
  let R := 8*(1+B*|E.im|⁻¹)^2
  have hr : 0 < R := by dsimp [R]; positivity
  obtain ⟨hsmall, hlarge⟩ :=
    dirichletTransfer_offReal_norm_comparison b left V hE hb hB hleft hbound n
  have he : 0 < ‖T 0 0‖ := norm_pos_iff.mpr
    (dirichletTransfer_entries_via_ratios b left V hE hb n).1
  have hn : 0 < ‖T‖ := he.trans_le hsmall
  refine ⟨sub_nonneg.mpr (Real.log_le_log he hsmall), ?_⟩
  have hh := Real.log_le_log hn hlarge
  change Real.log ‖T‖ ≤ Real.log (R * ‖T 0 0‖) at hh
  rw [Real.log_mul hr.ne' he.ne'] at hh
  linarith

end ExtendedHarper
