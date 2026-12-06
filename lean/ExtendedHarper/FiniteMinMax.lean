import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic

/-! The finite-dimensional min–max comparison used for the same square in
§2.1. Intersect the upper and lower spectral subspaces at each index. -/

noncomputable section

namespace ExtendedHarper

open scoped BigOperators InnerProductSpace
open Set

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [FiniteDimensional ℂ X]

private def spectralSpan {n : ℕ} (b : OrthonormalBasis (Fin n) ℂ X)
    (s : Finset (Fin n)) : Submodule ℂ X :=
  Submodule.span ℂ (Set.range fun j : s => b j.val)

omit [FiniteDimensional ℂ X] in
private theorem finrank_spectralSpan {n : ℕ} (b : OrthonormalBasis (Fin n) ℂ X)
    (s : Finset (Fin n)) : Module.finrank ℂ (spectralSpan b s) = s.card := by
  change Module.finrank ℂ (Submodule.span ℂ (Set.range (b.toBasis ∘ (Subtype.val : s → Fin n)))) = _
  rw [finrank_span_eq_card (b.toBasis.linearIndependent.comp _ Subtype.val_injective)]
  simp

omit [FiniteDimensional ℂ X] in
private theorem inner_eq_zero_of_mem_spectralSpan {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℂ X) (s : Finset (Fin n)) {v : X}
    (hv : v ∈ spectralSpan b s) (j : Fin n) (hj : j ∉ s) :
    inner ℂ (b j) v = 0 := by
  apply Submodule.span_induction (p := fun w _ => inner ℂ (b j) w = 0) ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨i, rfl⟩
    exact b.orthonormal.inner_eq_zero (fun h => hj (h.symm ▸ i.property))
  · simp
  · intro u w _ _ h₁ h₂
    simp [inner_add_right, h₁, h₂]
  · intro r w _ h
    simp [inner_smul_right, h]

omit [FiniteDimensional ℂ X] in
private theorem rayleigh_eq_sum {n : ℕ} (b : OrthonormalBasis (Fin n) ℂ X)
    (A : X →L[ℂ] X) (hA : A.toLinearMap.IsSymmetric) (e : Fin n → ℝ)
    (ha : ∀ j, A (b j) = (e j : ℂ) • b j) (x : X) :
    (inner ℂ x (A x)).re = ∑ j, e j * ‖inner ℂ (b j) x‖^2 := by
  rw [← b.sum_inner_mul_inner x (A x)]
  change Complex.reCLM (∑ i, inner ℂ x (b i) * inner ℂ (b i) (A x)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← hA.apply_clm (b j) x, ha j, inner_smul_left]
  change (inner ℂ x (b j) * ((starRingEnd ℂ) (e j : ℂ) * inner ℂ (b j) x)).re = _
  have hc : (starRingEnd ℂ) ((e j : ℝ) : ℂ) = (e j : ℂ) := Complex.conj_ofReal _
  rw [hc, mul_left_comm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [show (inner ℂ x (b j) * inner ℂ (b j) x).re =
      ‖inner ℂ x (b j) * inner ℂ (b j) x‖ from inner_mul_symm_re_eq_norm (𝕜 := ℂ) x (b j),
    norm_mul, norm_inner_symm x (b j), pow_two]


omit [FiniteDimensional ℂ X] in
private theorem rayleigh_ge_of_mem {n : ℕ} (b : OrthonormalBasis (Fin n) ℂ X)
    (A : X →L[ℂ] X) (hA : A.toLinearMap.IsSymmetric) (e : Fin n → ℝ)
    (ha : ∀ j, A (b j) = (e j : ℂ) • b j)
    (s : Finset (Fin n)) {x : X} (hx : x ∈ spectralSpan b s)
    (c : ℝ) (hc : ∀ j ∈ s, c ≤ e j) :
    c * ‖x‖^2 ≤ (inner ℂ x (A x)).re := by
  rw [rayleigh_eq_sum b A hA e ha x, ← b.sum_sq_norm_inner_right x, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  by_cases hj : j ∈ s
  · exact mul_le_mul_of_nonneg_right (hc j hj) (by positivity)
  · rw [inner_eq_zero_of_mem_spectralSpan b s hx j hj, norm_zero, zero_pow (by decide),
      mul_zero, mul_zero]

omit [FiniteDimensional ℂ X] in
private theorem rayleigh_le_of_mem {n : ℕ} (b : OrthonormalBasis (Fin n) ℂ X)
    (A : X →L[ℂ] X) (hA : A.toLinearMap.IsSymmetric) (e : Fin n → ℝ)
    (ha : ∀ j, A (b j) = (e j : ℂ) • b j)
    (s : Finset (Fin n)) {x : X} (hx : x ∈ spectralSpan b s)
    (c : ℝ) (hc : ∀ j ∈ s, e j ≤ c) :
    (inner ℂ x (A x)).re ≤ c * ‖x‖^2 := by
  rw [rayleigh_eq_sum b A hA e ha x, ← b.sum_sq_norm_inner_right x, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  by_cases hj : j ∈ s
  · exact mul_le_mul_of_nonneg_right (hc j hj) (by positivity)
  · rw [inner_eq_zero_of_mem_spectralSpan b s hx j hj, norm_zero, zero_pow (by decide),
      mul_zero, mul_zero]

omit [FiniteDimensional ℂ X] in
private theorem rayleigh_difference_le (A B : X →L[ℂ] X) (x : X) :
    (inner ℂ x (A x)).re - (inner ℂ x (B x)).re ≤ ‖A-B‖ * ‖x‖^2 := by
  have h : (inner ℂ x ((A-B) x)).re = (inner ℂ x (A x)).re - (inner ℂ x (B x)).re := by
    simp [inner_sub_right]
  rw [← h]
  calc
    _ ≤ ‖inner ℂ x ((A-B) x)‖ := Complex.re_le_norm _
    _ ≤ ‖x‖ * ‖(A-B) x‖ := norm_inner_le_norm _ _
    _ ≤ ‖x‖ * (‖A-B‖ * ‖x‖) :=
      mul_le_mul_of_nonneg_left ((A-B).le_opNorm x) (norm_nonneg _)
    _ = _ := by ring

private theorem eigenvalue_sub_le {n : ℕ} (hn : Module.finrank ℂ X = n)
    (A B : X →L[ℂ] X) (hA : A.toLinearMap.IsSymmetric) (hB : B.toLinearMap.IsSymmetric)
    (i : Fin n) : hA.eigenvalues hn i - hB.eigenvalues hn i ≤ ‖A-B‖ := by
  classical
  let a := hA.eigenvectorBasis hn
  let b := hB.eigenvectorBasis hn
  let S := spectralSpan a (Finset.Iic i)
  let T := spectralSpan b (Finset.Ici i)
  have hS : Module.finrank ℂ S = i.val + 1 := by rw [finrank_spectralSpan, Fin.card_Iic]
  have hT : Module.finrank ℂ T = n - i.val := by rw [finrank_spectralSpan, Fin.card_Ici]
  have hnd : ¬ Disjoint S T := by
    intro hd
    have hh := Submodule.finrank_add_finrank_le_of_disjoint hd
    rw [hn, hS, hT] at hh
    omega
  have hnall : ¬ ∀ x, x ∈ S → x ∈ T → x = 0 := fun ht => hnd (Submodule.disjoint_def.mpr ht)
  push Not at hnall
  obtain ⟨x, hxS, hxT, hx⟩ := hnall
  have hl : (hA.eigenvalues hn i) * ‖x‖^2 ≤ (inner ℂ x (A x)).re :=
    rayleigh_ge_of_mem a A hA (hA.eigenvalues hn) (hA.apply_eigenvectorBasis hn) _ hxS _
      (fun j hj => hA.eigenvalues_antitone hn (Finset.mem_Iic.mp hj))
  have hu : (inner ℂ x (B x)).re ≤ (hB.eigenvalues hn i) * ‖x‖^2 :=
    rayleigh_le_of_mem b B hB (hB.eigenvalues hn) (hB.apply_eigenvectorBasis hn) _ hxT _
      (fun j hj => hB.eigenvalues_antitone hn (Finset.mem_Ici.mp hj))
  have hmul : (hA.eigenvalues hn i - hB.eigenvalues hn i) * ‖x‖^2 ≤ ‖A-B‖ * ‖x‖^2 := by
    rw [sub_mul]
    linarith [rayleigh_difference_le A B x]
  exact le_of_mul_le_mul_right hmul (pow_pos (norm_pos_iff.mpr hx) _)

/-- The ordered eigenvalues of two self-adjoint operators on the same
finite-dimensional space differ by at most their operator-norm distance. -/
theorem ordered_eigenvalue_abs_sub_le {n : ℕ} (hn : Module.finrank ℂ X = n)
    (A B : X →L[ℂ] X) (hA : A.toLinearMap.IsSymmetric) (hB : B.toLinearMap.IsSymmetric)
    (i : Fin n) : |hA.eigenvalues hn i - hB.eigenvalues hn i| ≤ ‖A-B‖ := by
  apply abs_le.mpr
  refine ⟨?_, eigenvalue_sub_le hn A B hA hB i⟩
  have h := eigenvalue_sub_le hn B A hB hA i
  rw [norm_sub_rev] at h
  linarith

#print axioms ordered_eigenvalue_abs_sub_le

end ExtendedHarper
