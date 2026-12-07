import ExtendedHarper.ResponseCone
import ExtendedHarper.IrrationalReflection

/-! The leading basis and its bounded inverse in the response argument.
The carrier and mixture determinants are retained separately before the
uniform perturbation estimate. -/

noncomputable section
namespace ExtendedHarper
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℂ

private theorem responseBasis_norm_le (A : M₂) {M : ℝ}
    (hM : 0 ≤ M) (h : ∀ i j, ‖A i j‖ ≤ M) : ‖A‖ ≤ 8*M := by
  apply (matrix_norm_le_four_transferHilbert A).trans
  have ht : ‖transferHilbert A‖ ≤ 2*M := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [EuclideanSpace.norm_sq_eq]
    calc
      _ ≤ ∑ _ : Fin 2 × Fin 2, M^2 := Finset.sum_le_sum fun p _ =>
        pow_le_pow_left₀ (norm_nonneg _) (h p.1 p.2) 2
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  linarith

/-- An entry perturbation `η` around an entry bound `M` changes the
determinant by at most (2η(2M+η)), with no spectral assumptions. -/
theorem responseBasis_det_perturb (A B : M₂) {M η : ℝ} (hη : 0 ≤ η)
    (hB : ∀ i j, ‖B i j‖ ≤ M) (hAB : ∀ i j, ‖A i j - B i j‖ ≤ η) :
    ‖A.det - B.det‖ ≤ 2*η*(2*M+η) := by
  have hA (i j : Fin 2) : ‖A i j‖ ≤ M+η := by
    calc
      _ = ‖B i j+(A i j-B i j)‖ := by congr 1; ring
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add (hB i j) (hAB i j))
  have hmul (i j k l : Fin 2) :
      ‖A i j * A k l - B i j * B k l‖ ≤ η*(2*M+η) := by
    calc
      _ = ‖(A i j-B i j)*A k l + B i j*(A k l-B k l)‖ := by congr 1; ring
      _ ≤ ‖(A i j-B i j)*A k l‖ + ‖B i j*(A k l-B k l)‖ := norm_add_le _ _
      _ ≤ η*(M+η) + M*η := by
        simp only [norm_mul]
        exact add_le_add (mul_le_mul (hAB i j) (hA k l) (norm_nonneg _) hη)
          (mul_le_mul (hB i j) (hAB k l) (norm_nonneg _) ((norm_nonneg _).trans (hB i j)))
      _ = _ := by ring
  rw [Matrix.det_fin_two, Matrix.det_fin_two]
  calc
    _ = ‖(A 0 0*A 1 1-B 0 0*B 1 1) - (A 0 1*A 1 0-B 0 1*B 1 0)‖ := by congr 1; ring
    _ ≤ _ := (norm_sub_le _ _).trans (by linarith [hmul 0 0 1 1, hmul 0 1 1 0])

/-- Inverse and direct bounds for a uniformly nondegenerate perturbed wave
basis. A single constant works for all sites and phases. -/
theorem responseBasis_uniform_inverse (A B : M₂) {M η D : ℝ}
    (hη : 0 ≤ η) (hD : 0 < D) (hBd : D ≤ ‖B.det‖)
    (hB : ∀ i j, ‖B i j‖ ≤ M) (hAB : ∀ i j, ‖A i j-B i j‖ ≤ η)
    (hsmall : 2*η*(2*M+η) ≤ D/2) :
    ∃ AInv : M₂, A*AInv = 1 ∧ AInv*A = 1 ∧
      ‖A‖ ≤ 8*(M+η) ∧ ‖AInv‖ ≤ 16*(M+η)/D := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hB 0 0)
  have hA (i j : Fin 2) : ‖A i j‖ ≤ M+η := by
    calc
      _ = ‖B i j+(A i j-B i j)‖ := by congr 1; ring
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add (hB i j) (hAB i j))
  have hdet := responseBasis_det_perturb A B hη hB hAB
  have hn : D/2 ≤ ‖A.det‖ := by
    have h := norm_sub_le A.det (A.det-B.det)
    rw [sub_sub_cancel] at h
    linarith
  have hdet₀ : A.det ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  let Adj : M₂ := !![A 1 1,-A 0 1;-A 1 0,A 0 0]
  let AInv : M₂ := A.det⁻¹ • Adj
  have hii : ∀ i j, ‖AInv i j‖ ≤ (M+η)/(D/2) := by
    have he (z : ℂ) (hz : ‖z‖ ≤ M+η) : ‖A.det⁻¹*z‖ ≤ (M+η)/(D/2) := by
      rw [norm_mul, norm_inv, ← div_eq_inv_mul]
      exact (div_le_div_of_nonneg_right hz (norm_nonneg _)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hn)
    intro i j
    fin_cases i <;> fin_cases j
    · exact he _ (hA 1 1)
    · exact he (-A 0 1) (by simpa only [norm_neg] using hA 0 1)
    · exact he (-A 1 0) (by simpa only [norm_neg] using hA 1 0)
    · exact he _ (hA 0 0)
  have hL : A * Adj = A.det • (1 : M₂) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Adj, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two, smul_eq_mul] <;> ring
  have hR : Adj * A = A.det • (1 : M₂) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Adj, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two, smul_eq_mul] <;> ring
  refine ⟨AInv, ?_, ?_, responseBasis_norm_le A (by positivity) hA, ?_⟩
  · rw [show AInv = A.det⁻¹ • Adj from rfl, mul_smul_comm, hL, smul_smul,
      inv_mul_cancel₀ hdet₀, one_smul]
  · rw [show AInv = A.det⁻¹ • Adj from rfl, smul_mul_assoc, hR, smul_smul,
      inv_mul_cancel₀ hdet₀, one_smul]
  · convert responseBasis_norm_le AInv
        (show 0 ≤ (M+η)/(D/2) by positivity) hii using 1
    ring

/-- Plane-wave profile in its site-normalized form. The mixture ratio and
phase are constant in the site index. -/
def responseCarrier (k : ℝ) (ρ r : ℂ) (j : ℤ) : ℂ :=
  Reflection.phase ((j : ℝ)*k) + ρ*r*Reflection.phase (-(j : ℝ)*k)

/-- Each column is divided by its exponential at site `j`. Thus the
second row includes the two inverse step multipliers, not just the
profiles at site `j-1`. -/
def normalizedResponseBasis (u v : ℤ → ℂ) (a d : ℂ) (j : ℤ) : M₂ :=
  !![u j,v j;a⁻¹*u (j-1),d⁻¹*v (j-1)]

end ExtendedHarper
