import ExtendedHarper.AvalancheDetNormalization
import Mathlib.Analysis.Matrix.PosDef

/-! For 2×2 matrices the level sets of the determinant-normalized norm
are Gram-trace inequalities. Squaring yields polynomial inequalities,
which will control the complexity of near-rational bad phase sets. -/

noncomputable section
namespace ExtendedHarper
open Matrix
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℂ
set_option maxHeartbeats 1000000

def gramTrace (A : M₂) : ℝ := (Matrix.trace (star A*A)).re

theorem gramTrace_eq_sum_sq (A : M₂) :
    gramTrace A = ∑ i : Fin 2, ∑ j : Fin 2, ‖A j i‖^2 := by
  unfold gramTrace Matrix.trace
  simp only [Matrix.diag_apply,Matrix.mul_apply,Matrix.star_apply,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change ((starRingEnd ℂ) (A j i) * A j i).re = _
  rw [mul_comm,Complex.mul_conj,Complex.ofReal_re,Complex.sq_norm]

theorem gramTrace_nonneg (A : M₂) : 0 ≤ gramTrace A := by
  rw [gramTrace_eq_sum_sq]
  positivity

theorem gramTrace_smul (A : M₂) (c : ℂ) :
    gramTrace (c • A) = ‖c‖^2*gramTrace A := by
  simp only [gramTrace_eq_sum_sq,Matrix.smul_apply,smul_eq_mul,norm_mul,mul_pow,Finset.mul_sum]

/-- The eigenvalues of the determinant-one Gram matrix are
the squared operator norm and its reciprocal. -/
theorem matrix_two_detOne_gramTrace (A : M₂) (hd : ‖A.det‖ = 1) :
    1 ≤ ‖A‖ ∧ gramTrace A = ‖A‖^2+(‖A‖^2)⁻¹ := by
  classical
  let G := star A*A
  have hG : G.PosSemidef := posSemidef_conjTranspose_mul_self A
  let H : G.IsHermitian := hG.1
  let U := H.eigenvectorUnitary
  let d (j : Fin 2) : ℂ := (H.eigenvalues j : ℂ)
  have he (j : Fin 2) : ‖d j‖ = H.eigenvalues j :=
    Complex.norm_of_nonneg (hG.eigenvalues_nonneg j)
  have hprod : H.eigenvalues 0 * H.eigenvalues 1 = 1 := by
    have hdet := H.det_eq_prod_eigenvalues
    rw [Fin.prod_univ_two] at hdet
    change (star A * A).det = d 0 * d 1 at hdet
    have hn := congrArg norm hdet
    rw [Matrix.det_mul,Matrix.star_eq_conjTranspose,Matrix.det_conjTranspose,norm_mul,norm_mul,
      norm_star,hd,one_mul,he,he] at hn
    exact hn.symm
  obtain ⟨i,j,hij,hmax,hijprod,hsum⟩ : ∃ i j : Fin 2, i ≠ j ∧
      H.eigenvalues j ≤ H.eigenvalues i ∧ H.eigenvalues i * H.eigenvalues j = 1 ∧
        H.eigenvalues i+H.eigenvalues j = H.eigenvalues 0+H.eigenvalues 1 := by
    rcases le_total (H.eigenvalues 0) (H.eigenvalues 1) with hh | hh
    · exact ⟨1,0,by decide,hh,by rwa [mul_comm],add_comm _ _⟩
    · exact ⟨0,1,by decide,hh,hprod,rfl⟩
  have huniv (k : Fin 2) : k = i ∨ k = j := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
  have hdA : ‖A‖^2 = H.eigenvalues i := by
    rw [pow_two,← CStarRing.norm_star_mul_self]
    change ‖G‖ = _
    calc
      ‖G‖ = ‖d‖ := by
        have hs : G = Unitary.conjStarAlgAut ℂ M₂ U (diagonal d) := H.spectral_theorem
        rw [congrArg norm hs]
        simp only [Unitary.conjStarAlgAut_apply,← Unitary.coe_star,
          CStarRing.norm_coe_unitary_mul,CStarRing.norm_mul_coe_unitary,l2_opNorm_diagonal]
      _ = H.eigenvalues i := ?_
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg (hG.eigenvalues_nonneg i)).mpr
      intro k
      rw [he]
      rcases huniv k with rfl | rfl
      · rfl
      · exact hmax
    · exact (he i) ▸ norm_le_pi_norm d i
  have hAi : 1 ≤ H.eigenvalues i := by
    have hB : 1 ≤ (H.eigenvalues i)^2 := by
      rw [← hijprod,pow_two]
      exact mul_le_mul_of_nonneg_left hmax (hG.eigenvalues_nonneg _)
    exact le_of_sq_le_sq (by simpa only [one_pow] using hB) (hG.eigenvalues_nonneg _)
  have hN : 1 ≤ ‖A‖ := by
    have hB : 1 ≤ ‖A‖^2 := hdA ▸ hAi
    exact le_of_sq_le_sq (by simpa only [one_pow] using hB) (norm_nonneg _)
  refine ⟨hN,?_⟩
  have hJ : H.eigenvalues j = (H.eigenvalues i)⁻¹ := by
    rw [← one_div]
    apply (eq_div_iff (ne_of_gt (zero_lt_one.trans_le hAi))).mpr
    rwa [mul_comm]
  unfold gramTrace
  change G.trace.re = _
  rw [H.trace_eq_sum_eigenvalues,Fin.sum_univ_two]
  simp only [Complex.add_re,Complex.ofReal_re,RCLike.ofReal_eq_complex_ofReal]
  rw [← hsum,hJ,hdA]

theorem matrix_two_normalized_gramTrace {A : M₂} (hd : A.det ≠ 0) :
    1 ≤ ‖avalancheNormalize A‖ ∧
      gramTrace A / ‖A.det‖ = ‖avalancheNormalize A‖^2+(‖avalancheNormalize A‖^2)⁻¹ := by
  obtain ⟨h,hg⟩ := matrix_two_detOne_gramTrace _ (avalancheNormalize_det_norm A hd)
  refine ⟨h,?_⟩
  rw [← hg,avalancheNormalize,gramTrace_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),inv_pow,Real.sq_sqrt (norm_nonneg _),
    div_eq_inv_mul]

private theorem gram_level_fun_strictMono : StrictMonoOn (fun t : ℝ => t+t⁻¹) (Set.Ici 1) := by
  intro x hx y hy hxy
  change 1 ≤ x at hx
  change 1 ≤ y at hy
  have hx' : 0 < x := zero_lt_one.trans_le hx
  have hy' : 0 < y := hx'.trans hxy
  have hp : 1 < x*y := by nlinarith [mul_nonneg (sub_nonneg.mpr hx) hy'.le]
  have hi : (x*y)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp
  have he : (y+y⁻¹)-(x+x⁻¹) = (y-x)*(1-(x*y)⁻¹) := by
    field_simp [hx'.ne',hy'.ne']
    <;> ring
  have hpp := mul_pos (sub_pos.mpr hxy) (sub_pos.mpr hi)
  change x+x⁻¹ < y+y⁻¹
  linarith only [he,hpp]

theorem normalized_norm_level_iff {A : M₂} (hd : A.det ≠ 0)
    {r : ℝ} (hr : 1 ≤ r) :
    (r ≤ ‖avalancheNormalize A‖ ↔
      (‖A.det‖*(r^2+(r^2)⁻¹))^2 ≤ (gramTrace A)^2) ∧
    (‖avalancheNormalize A‖ ≤ r ↔
      (gramTrace A)^2 ≤ (‖A.det‖*(r^2+(r^2)⁻¹))^2) := by
  obtain ⟨hn,h⟩ := matrix_two_normalized_gramTrace hd
  have hn' : (‖avalancheNormalize A‖^2) ∈ Set.Ici (1 : ℝ) := by
    change (1 : ℝ) ≤ ‖avalancheNormalize A‖^2
    nlinarith [sq_nonneg (‖avalancheNormalize A‖-1)]
  have hr' : r^2 ∈ Set.Ici (1 : ℝ) := by
    change (1 : ℝ) ≤ r^2
    nlinarith [sq_nonneg (r-1)]
  have hdp : 0 < ‖A.det‖ := norm_pos_iff.mpr hd
  have hrpos : 0 ≤ ‖A.det‖*(r^2+(r^2)⁻¹) := by positivity
  constructor
  · rw [sq_le_sq₀ hrpos (gramTrace_nonneg _),mul_comm,← le_div_iff₀ hdp,h]
    exact (sq_le_sq₀ (zero_le_one.trans hr) (norm_nonneg _)).symm.trans
      (gram_level_fun_strictMono.le_iff_le hr' hn').symm
  · rw [sq_le_sq₀ (gramTrace_nonneg _) hrpos,mul_comm,← div_le_iff₀ hdp,h]
    exact (sq_le_sq₀ (norm_nonneg _) (zero_le_one.trans hr)).symm.trans
      (gram_level_fun_strictMono.le_iff_le hn' hr').symm

#print axioms normalized_norm_level_iff
end ExtendedHarper
