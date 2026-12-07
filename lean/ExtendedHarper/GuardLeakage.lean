import Mathlib.Analysis.Normed.Ring.Units
import ExtendedHarper.FinitePath

/-! The guard estimate for the tridiagonal harmonic matrix. In the eliminated equation
one bond is already spent by the initial insertion; each Neumann power can move by at
most one further bond, so all shorter summands vanish exactly, uniformly in the offset
and in the energy of the finite eigenvector. -/

noncomputable section
namespace ExtendedHarper

open Filter Topology
open scoped Matrix Matrix.Norms.Operator BigOperators NNReal ComplexConjugate

section Finite
variable {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]

omit [DecidableEq I] in
private theorem guard_matrix_entry_norm_le
    (A : Matrix I S ℂ) (i : I) (j : S) : ‖A i j‖ ≤ ‖A‖ := by
  rw [Matrix.linfty_opNorm_def]
  exact_mod_cast (Finset.single_le_sum (fun j _ => (zero_le : 0 ≤ ‖A i j‖₊))
    (Finset.mem_univ j)).trans (Finset.le_sup (f := fun i : I => ∑ j : S, ‖A i j‖₊)
      (Finset.mem_univ i))

omit [Fintype S] in
/-- A nonzero entry of the n-th Neumann summand with one insertion
cannot join sites separated by more than n+1 tridiagonal steps. -/
theorem guard_power_insertion_zero
    (coord : I → ℤ) (source : S → ℤ) (Q : Matrix I I ℂ) (B : Matrix I S ℂ)
    (hQ : ∀ i j, (coord j + 1 < coord i ∨ coord i + 1 < coord j) → Q i j = 0)
    (hB : ∀ i j, (source j + 1 < coord i ∨ coord i + 1 < source j) → B i j = 0)
    (n : ℕ) (i : I) (j : S)
    (hd : source j + (n : ℤ) + 1 < coord i ∨ coord i + (n : ℤ) + 1 < source j) :
    (Q^n * B) i j = 0 := by
  induction n generalizing i with
  | zero =>
    rw [pow_zero, Matrix.one_mul]
    apply hB
    simpa only [Nat.cast_zero, add_zero] using hd
  | succ n ih =>
    rw [pow_succ', Matrix.mul_assoc, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : coord k + 1 < coord i ∨ coord i + 1 < coord k
    · rw [hQ i k hk, zero_mul]
    · rw [ih k (by omega), mul_zero]

/-- A genuine Neumann remainder bound for the eliminated response.
The initial coupling already has size O(s); all orders less than g
vanish at a site at least g bonds away from the retained pair. -/
theorem guard_neumann_bound
    (coord : I → ℤ) (source : S → ℤ) (Q : Matrix I I ℂ) (B : Matrix I S ℂ)
    (hQ : ∀ i j, (coord j + 1 < coord i ∨ coord i + 1 < coord j) → Q i j = 0)
    (hB : ∀ i j, (source j + 1 < coord i ∨ coord i + 1 < source j) → B i j = 0)
    {s M L : ℝ} (hsmall : ‖Q‖ ≤ 1/2) (hMq : ‖Q‖ ≤ M * |s|)
    (hLB : ‖B‖ ≤ L * |s|) (n : ℕ) (i : I) (j : S)
    (hd : source j + (n : ℤ) + 1 ≤ coord i ∨ coord i + (n : ℤ) + 1 ≤ source j) :
    ‖(Ring.inverse (1-Q) * B) i j‖ ≤ (2 * M^n * L) * |s|^(n+1) := by
  let _ : Nonempty I := ⟨i⟩
  have hq : ‖Q‖ < 1 := hsmall.trans_lt (by norm_num)
  have hsum : (((∑ k ∈ Finset.range n, Q^k) * B) i j) = 0 := by
    rw [Matrix.sum_mul, Matrix.sum_apply]
    apply Finset.sum_eq_zero
    intro k hk
    exact guard_power_insertion_zero coord source Q B hQ hB k i j (by
      have hk' := Finset.mem_range.mp hk
      omega)
  have hG : ‖Ring.inverse (1-Q)‖ ≤ 2 := by
    rw [← geom_series_eq_inverse Q hq]
    have hgeom := tsum_geometric_le_of_norm_lt_one Q hq
    simp only [norm_one, sub_self, zero_add] at hgeom
    exact hgeom.trans (by
      rw [← one_div]
      apply (div_le_iff₀ (sub_pos.mpr hq)).2
      linarith)
  have hpow : ‖Q^n‖ ≤ (M * |s|)^n := by
    by_cases hn : n = 0
    · subst n; simp
    · exact (norm_pow_le' _ (Nat.pos_of_ne_zero hn)).trans
        (pow_le_pow_left₀ (norm_nonneg _) hMq _)
  have he : (Ring.inverse (1-Q) * B) i j =
      (Q^n * (Ring.inverse (1-Q) * B)) i j := by
    conv_lhs => rw [NormedRing.inverse_one_sub_nth_order' n hq]
    rw [Matrix.add_mul, Matrix.add_apply, hsum, zero_add, Matrix.mul_assoc]
  rw [he]
  calc
    _ ≤ ‖Q^n * (Ring.inverse (1-Q) * B)‖ := guard_matrix_entry_norm_le .. 
    _ ≤ ‖Q^n‖ * (‖Ring.inverse (1-Q)‖ * ‖B‖) :=
      (Matrix.linfty_opNorm_mul _ _).trans
        (mul_le_mul_of_nonneg_left (Matrix.linfty_opNorm_mul _ _) (norm_nonneg _))
    _ ≤ (M * |s|)^n * (2 * (L * |s|)) := by
      refine mul_le_mul hpow
        (mul_le_mul hG hLB (norm_nonneg _) (by norm_num))
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ?_
      exact pow_nonneg ((norm_nonneg Q).trans hMq) _
    _ = _ := by rw [mul_pow, pow_succ]; ring

omit [Fintype S] in
/-- Rewrite the solved eliminated block as a Neumann response with the
diagonal detuning inverse attached to each insertion. -/
theorem guard_neumann_factor (D P : Matrix I I ℂ) (B : Matrix I S ℂ)
    (hD : IsUnit D) (hq : ‖Ring.inverse D * P‖ < 1) :
    Ring.inverse (D-P) * B =
      Ring.inverse (1-Ring.inverse D * P) * (Ring.inverse D * B) := by
  obtain ⟨u, rfl⟩ := hD
  let Q := Ring.inverse (u : Matrix I I ℂ) * P
  let v := Units.oneSub Q hq
  have h : (↑(u*v) : Matrix I I ℂ) = (u : Matrix I I ℂ) - P := by
    change (u : Matrix I I ℂ) * (1-Q) = (u : Matrix I I ℂ) - P
    rw [mul_sub, mul_one]
    simp only [Q, Ring.inverse_unit, ← mul_assoc, Units.mul_inv, one_mul]
  rw [← h, Ring.inverse_unit, mul_inv_rev, Units.val_mul]
  have hv : (1 - Ring.inverse (u : Matrix I I ℂ) * P) = (v : Matrix I I ℂ) := rfl
  rw [hv, Ring.inverse_unit, Ring.inverse_unit, Matrix.mul_assoc]

end Finite

/-- The two nonresonant end sites of the h+1 guarded path. -/
def guardEnd (h : ℕ) (e : Fin 2) : HarmonicInterior h :=
  ⟨if e = 0 then -(h : ℤ)-1 else 2*(h : ℤ)+1, by
    rw [Finset.mem_filter]
    simp only [guardedIndices, Finset.mem_Icc]
    split_ifs <;> omega⟩

end ExtendedHarper
