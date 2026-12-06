import ExtendedHarper.JacobiPhase

/-! The closed-walk bond argument of §2.2. The two directed crossing
counts of a bond have difference equal to the change of half-line
indicator. No division by bonds is used. -/

noncomputable section

namespace ExtendedHarper

open scoped ComplexConjugate

inductive RowStep
  | down | stay | up
  deriving DecidableEq

namespace RowStep

def offset : RowStep → ℤ
  | down => -1
  | stay => 0
  | up => 1

/-- A backward crossing is recorded at its left endpoint, just like a forward crossing. -/
def sites (s : RowStep) (j : ℤ) (w : List RowStep) : List ℤ :=
  match w with
  | [] => []
  | d :: ds =>
    let rest := sites s (j + d.offset) ds
    if d = s then (if d = down then j - 1 else j) :: rest else rest

def finish (j : ℤ) (w : List RowStep) : ℤ :=
  match w with
  | [] => j
  | d :: ds => finish (j + d.offset) ds

/-- Net crossings telescope over a walk. -/
theorem signed_crossings (k j : ℤ) (w : List RowStep) :
    ((sites up j w).count k : ℤ) - (sites down j w).count k =
      (if k < finish j w then 1 else 0) - (if k < j then 1 else 0) := by
  induction w generalizing j with
  | nil => by_cases h : k < j <;> simp [sites, finish, h]
  | cons d w ih =>
    cases d with
    | up =>
      simp only [sites, offset, ↓reduceIte, reduceCtorEq, List.count_cons, beq_iff_eq,
        finish, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      have h := ih (j+1)
      split_ifs at * <;> omega
    | down =>
      simp only [sites, offset, ↓reduceIte, reduceCtorEq, List.count_cons, beq_iff_eq,
        finish, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      have h := ih (j + -1)
      split_ifs at * <;> omega
    | stay => simpa [sites, offset, finish] using ih j

theorem closed_crossings (j : ℤ) (w : List RowStep) (h : finish j w = j) (k : ℤ) :
    (sites up j w).count k = (sites down j w).count k := by
  have hh := signed_crossings k j w
  rw [h, sub_self] at hh
  omega

def factor (β : ℤ → ℂ) (V : ℤ → ℂ) (j : ℤ) : RowStep → ℂ
  | down => conj (β (j-1))
  | stay => V j
  | up => β j

def weight (β V : ℤ → ℂ) (j : ℤ) (w : List RowStep) : ℂ :=
  match w with
  | [] => 1
  | d :: ds => factor β V j d * weight β V (j + d.offset) ds

theorem weight_eq_grouped (β V : ℤ → ℂ) (j : ℤ) (w : List RowStep) :
    weight β V j w = ((sites stay j w).map V).prod *
      ((sites up j w).map β).prod * ((sites down j w).map (fun k => conj (β k))).prod := by
  induction w generalizing j with
  | nil => simp [weight, sites]
  | cons d w ih =>
    cases d <;> simp only [weight, factor, sites, ↓reduceIte, reduceCtorEq, List.map_cons, List.prod_cons, ih] <;> ring

private theorem conj_mul_eq_of_sq (x y : ℂ) (h : ‖x‖ ^ 2 = ‖y‖ ^ 2) :
    x * conj x = y * conj y := by
  rw [Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, h]

/-- Each bond of a closed walk contributes only a power of its squared
modulus, even if the bond vanishes. -/
theorem closed_weight_swap (β β' V : ℤ → ℂ) (j : ℤ) (w : List RowStep) (h : finish j w = j)
    (hβ : ∀ k, ‖β k‖ ^ 2 = ‖β' k‖ ^ 2) :
    weight β V j w = weight β' V j w := by
  classical
  let a := sites up j w
  let b := sites down j w
  have hc : ∀ k, a.count k = b.count k := closed_crossings j w h
  have hs : a.toFinset = b.toFinset := by
    ext k
    simp only [List.mem_toFinset, ← List.count_pos_iff, hc]
  have hp (γ : ℤ → ℂ) : (a.map γ).prod * (b.map (fun k => conj (γ k))).prod =
      ∏ k ∈ a.toFinset, (γ k * conj (γ k)) ^ a.count k := by
    rw [Finset.prod_list_map_count, Finset.prod_list_map_count, ← hs, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro k _
    rw [← hc, mul_pow]
  rw [weight_eq_grouped, weight_eq_grouped, mul_assoc, mul_assoc]
  change _ * ((a.map β).prod * (b.map fun k => conj (β k)).prod) =
    _ * ((a.map β').prod * (b.map fun k => conj (β' k)).prod)
  rw [hp, hp]
  simp_rw [fun k => conj_mul_eq_of_sq (β k) (β' k) (hβ k)]

/-- The finite list of all words of length n in the three row steps. -/
def words : ℕ → List (List RowStep)
  | 0 => [[]]
  | n+1 => ((words n).map (down :: ·)) ++ ((words n).map (stay :: ·)) ++ ((words n).map (up :: ·))

theorem pow_apply_eq_walk_sum (A : RowOperator) (β V : ℤ → ℂ)
    (hA : ∀ (f : Row) (j : ℤ), A f j =
      conj (β (j-1)) * f (j-1) + V j * f j + β j * f (j+1))
    (f : Row) (n : ℕ) (j : ℤ) :
    (A^n) f j = ((words n).map (fun w => weight β V j w * f (finish j w))).sum := by
  induction n generalizing j with
  | zero => simp [words, weight, finish]
  | succ n ih =>
    rw [pow_succ' A]
    change A ((A^n) f) j = _
    simp only [hA, ih, words, List.map_append, List.sum_append, List.map_map, Function.comp_def,
      weight, finish, factor, offset, add_zero, ← sub_eq_add_neg, mul_assoc, List.sum_map_mul_left]

/-- For the diagonal matrix element of a power, only closed walks
contribute. Its value depends solely on the on-site values and squared
bond moduli. -/
theorem pow_origin_swap (A A' : RowOperator) (β β' V : ℤ → ℂ)
    (hA : ∀ (f : Row) (j : ℤ), A f j =
      conj (β (j-1)) * f (j-1) + V j * f j + β j * f (j+1))
    (hA' : ∀ (f : Row) (j : ℤ), A' f j =
      conj (β' (j-1)) * f (j-1) + V j * f j + β' j * f (j+1))
    (hβ : ∀ k, ‖β k‖ ^ 2 = ‖β' k‖ ^ 2) (n : ℕ) :
    (A^n) rowOrigin 0 = (A'^n) rowOrigin 0 := by
  rw [pow_apply_eq_walk_sum A β V hA, pow_apply_eq_walk_sum A' β' V hA']
  congr 1
  apply List.map_congr_left
  intro w _
  by_cases h : finish 0 w = 0
  · rw [closed_weight_swap β β' V 0 w h hβ]
  · have hz : rowOrigin (finish 0 w) = 0 := by
      classical
      simp [rowOrigin, h]
    rw [hz, mul_zero, mul_zero]

end RowStep

#print axioms RowStep.closed_crossings
#print axioms RowStep.closed_weight_swap
#print axioms RowStep.pow_origin_swap

end ExtendedHarper
