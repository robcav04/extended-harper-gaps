import ExtendedHarper.JMDichotomyGauge

/-! From an invariant pair of lines to exponential Green propagators.
Only the expanding line needs a positive uniform average. The determinant
identity controls the other line without any second ergodic hypothesis. -/

noncomputable section
namespace ExtendedHarper
open scoped BigOperators Topology Matrix
open Finset Filter

private def jmSplitPrimitive (q : ℤ → ℂ) : ℤ → ℂ
  | .ofNat n => Nat.rec (1 : ℂ) (fun k x => q (k : ℤ) * x) n
  | .negSucc n => Nat.rec ((q (-1))⁻¹) (fun k x => (q (Int.negSucc (k+1)))⁻¹ * x) n

private theorem jmSplitPrimitive_ne (q : ℤ → ℂ) (hq : ∀ n, q n ≠ 0) (n : ℤ) :
    jmSplitPrimitive q n ≠ 0 := by
  cases n with
  | ofNat n =>
    induction n with
    | zero => exact one_ne_zero
    | succ n ih =>
      change q (n : ℤ) * jmSplitPrimitive q (Int.ofNat n) ≠ 0
      exact mul_ne_zero (hq _) ih
  | negSucc n =>
    induction n with
    | zero => exact inv_ne_zero (hq (-1))
    | succ n ih =>
      change (q (Int.negSucc (n+1)))⁻¹ * jmSplitPrimitive q (Int.negSucc n) ≠ 0
      exact mul_ne_zero (inv_ne_zero (hq _)) ih

private theorem jmSplitPrimitive_step (q : ℤ → ℂ) (hq : ∀ n, q n ≠ 0) (n : ℤ) :
    jmSplitPrimitive q (n+1) = q n * jmSplitPrimitive q n := by
  cases n with
  | ofNat n => rfl
  | negSucc n =>
    cases n with
    | zero => exact (mul_inv_cancel₀ (hq (-1))).symm
    | succ n =>
      change _ = q (Int.negSucc (n+1)) *
        ((q (Int.negSucc (n+1)))⁻¹ * jmSplitPrimitive q (Int.negSucc n))
      rw [← mul_assoc, mul_inv_cancel₀ (hq _), one_mul]
      rfl

private def jmSplitRatio (q : ℤ → ℂ) (n m : ℤ) : ℂ :=
  jmSplitPrimitive q n / jmSplitPrimitive q m

private theorem jmSplitRatio_self (q : ℤ → ℂ) (hq : ∀ n, q n ≠ 0) (n : ℤ) :
    jmSplitRatio q n n = 1 :=
  div_self (jmSplitPrimitive_ne q hq n)

private theorem jmSplitRatio_step (q : ℤ → ℂ) (hq : ∀ n, q n ≠ 0) (n m : ℤ) :
    jmSplitRatio q (n+1) m = q n * jmSplitRatio q n m := by
  unfold jmSplitRatio
  rw [jmSplitPrimitive_step q hq, mul_div_assoc]

private theorem jmSplitRatio_rev (q : ℤ → ℂ) (n m : ℤ) :
    jmSplitRatio q m n = (jmSplitRatio q n m)⁻¹ := by
  simp [jmSplitRatio, inv_div]

private theorem jmSplitRatio_forward (q : ℤ → ℂ) (hq : ∀ n, q n ≠ 0)
    (m : ℤ) (N : ℕ) :
    ‖jmSplitRatio q (m+(N : ℤ)) m‖ =
      Real.exp (∑ j ∈ range N, Real.log ‖q (m+(j : ℤ))‖) := by
  induction N with
  | zero => simp [jmSplitRatio_self q hq]
  | succ N ih =>
    rw [Nat.cast_succ, ← add_assoc, jmSplitRatio_step q hq, norm_mul,ih,
      sum_range_succ, Real.exp_add, Real.exp_log (norm_pos_iff.mpr (hq _)),mul_comm]

/-- A positive uniform phase-average lower bound for long words and a
bounded one-step observable give the same lower bound at every length,
with a single additive constant. -/
theorem jm_uniform_log_growth_all_lengths (f : ℤ → ℝ) (γ M : ℝ)
    (hγ : 0 < γ) (hM : 0 ≤ M) (hbound : ∀ n, -M ≤ f n) (N₀ : ℕ)
    (hlong : ∀ m : ℤ, ∀ N ≥ N₀, γ*(N : ℝ) ≤ ∑ j ∈ range N, f (m+(j : ℤ))) :
    ∀ m : ℤ, ∀ N : ℕ,
      γ*(N : ℝ) - (γ+M)*(N₀ : ℝ) ≤ ∑ j ∈ range N, f (m+(j : ℤ)) := by
  intro m N
  by_cases hN : N₀ ≤ N
  · exact (sub_le_self _ (by positivity)).trans (hlong m N hN)
  · have hNN : (N : ℝ) ≤ N₀ := by exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge hN))
    have hsum : (-M)*(N : ℝ) ≤ ∑ j ∈ range N, f (m+(j : ℤ)) := by
      calc
        _ = ∑ _ ∈ range N, -M := by simp [nsmul_eq_mul, mul_comm]
        _ ≤ _ := sum_le_sum fun j _ => hbound (m+(j : ℤ))
    exact (by nlinarith [mul_le_mul_of_nonneg_left hNN (show 0 ≤ γ+M by positivity)] :
      γ*(N : ℝ) - (γ+M)*(N₀ : ℝ) ≤ (-M)*(N : ℝ)).trans hsum

private theorem jmSplitRatio_expanding_backwards (q : ℤ → ℂ)
    (hq : ∀ n, q n ≠ 0) (γ H : ℝ)
    (hlog : ∀ m : ℤ, ∀ N : ℕ,
      γ*(N : ℝ)-H ≤ ∑ j ∈ range N, Real.log ‖q (m+(j : ℤ))‖)
    (n m : ℤ) (hnm : n ≤ m) :
    ‖jmSplitRatio q n m‖ ≤ Real.exp H * expDecay γ (n-m) := by
  let N := (m-n).toNat
  have hN : (N : ℤ) = m-n := Int.toNat_of_nonneg (sub_nonneg.mpr hnm)
  have hm : m = n+(N : ℤ) := by omega
  have hNR : (N : ℝ) = (m : ℝ)-(n : ℝ) := by exact_mod_cast hN
  calc
    _ = (Real.exp (∑ j ∈ range N, Real.log ‖q (n+(j : ℤ))‖))⁻¹ := by
      rw [jmSplitRatio_rev q m n, norm_inv]
      congr 1
      nth_rw 1 [hm]
      exact jmSplitRatio_forward q hq n N
    _ ≤ (Real.exp (γ*(N : ℝ)-H))⁻¹ :=
      inv_anti₀ (Real.exp_pos _) (Real.exp_le_exp.mpr (hlog n N))
    _ = _ := by
      rw [← Real.exp_neg, expDecay, ← Real.exp_add,
        abs_of_nonpos (by exact_mod_cast sub_nonpos.mpr hnm : (↑(n-m) : ℝ) ≤ 0),
        Int.cast_sub, hNR]
      congr 1
      ring

/-- Wedge of the two columns, in the physical solution coordinates. -/
def jmWedge (x y : ℂ × ℂ) : ℂ := x.1*y.2-x.2*y.1

private theorem jmWedge_smul (a b : ℂ) (x y : ℂ × ℂ) :
    jmWedge (a • x) (b • y) = a*b*jmWedge x y := by
  simp only [jmWedge,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

private theorem jmSplitRatio_contracting_forward (q r d : ℤ → ℂ)
    (hq : ∀ n, q n ≠ 0) (hr : ∀ n, r n ≠ 0)
    (hstep : ∀ n, r n*q n*d (n+1) = d n)
    (D : ℝ) (hD : 0 ≤ D) (hd : ∀ n m, d n ≠ 0 ∧ ‖d m‖ / ‖d n‖ ≤ D)
    (γ H : ℝ) (hlog : ∀ m : ℤ, ∀ N : ℕ,
      γ*(N : ℝ)-H ≤ ∑ j ∈ range N, Real.log ‖q (m+(j : ℤ))‖)
    (n m : ℤ) (hmn : m ≤ n) :
    ‖jmSplitRatio r n m‖ ≤ (D*Real.exp H) * expDecay γ (n-m) := by
  have ht (N : ℕ) :
      jmSplitRatio r (m+(N : ℤ)) m * jmSplitRatio q (m+(N : ℤ)) m *
        d (m+(N : ℤ)) = d m := by
    induction N with
    | zero => simp [jmSplitRatio_self r hr,jmSplitRatio_self q hq]
    | succ N ih =>
      simp only [Nat.cast_succ, ← add_assoc]
      rw [jmSplitRatio_step r hr,jmSplitRatio_step q hq]
      linear_combination
        jmSplitRatio r (m+(N : ℤ)) m * jmSplitRatio q (m+(N : ℤ)) m *
          hstep (m+(N : ℤ)) + ih
  have h := ht (n-m).toNat
  rw [Int.toNat_of_nonneg (sub_nonneg.mpr hmn),add_sub_cancel] at h
  have hdN : ‖d n‖ ≠ 0 := norm_ne_zero_iff.mpr (hd n m).1
  have hqN : ‖jmSplitRatio q n m‖ ≠ 0 :=
    norm_ne_zero_iff.mpr <| div_ne_zero (jmSplitPrimitive_ne q hq n)
      (jmSplitPrimitive_ne q hq m)
  have hprod := congrArg norm h
  simp only [norm_mul] at hprod
  have hratio : ‖jmSplitRatio r n m‖ =
      (‖d m‖ / ‖d n‖) * ‖jmSplitRatio q m n‖ := by
    rw [jmSplitRatio_rev q n m,norm_inv]
    field_simp
    nlinarith only [hprod]
  have hs := jmSplitRatio_expanding_backwards q hq γ H hlog m n hmn
  have he : expDecay γ (m-n) = expDecay γ (n-m) := by
    unfold expDecay
    rw [show m-n = -(n-m) by ring,Int.cast_neg,abs_neg]
  rw [he] at hs
  exact (hratio.trans_le (mul_le_mul (hd n m).2 hs (norm_nonneg _) hD)).trans_eq (by ring)

private def jmLineCoordinate (v : ℂ × ℂ) : ℂ × ℂ →L[ℂ] ℂ :=
  if ‖v.1‖ = 1 then v.1⁻¹ • ContinuousLinearMap.fst ℂ ℂ ℂ
  else v.2⁻¹ • ContinuousLinearMap.snd ℂ ℂ ℂ

private theorem jmLineCoordinate_second_norm {v : ℂ × ℂ} (hv : ‖v‖ = 1)
    (h : ‖v.1‖ ≠ 1) : ‖v.2‖ = 1 := by
  rw [Prod.norm_def] at hv
  exact (max_choice ‖v.1‖ ‖v.2‖).elim (fun ha => False.elim (h (ha.symm.trans hv)))
    (fun hb => hb.symm.trans hv)

private theorem jmLineCoordinate_apply_self {v : ℂ × ℂ} (hv : ‖v‖ = 1) :
    jmLineCoordinate v v = 1 := by
  unfold jmLineCoordinate
  split_ifs with h
  · exact inv_mul_cancel₀ (norm_ne_zero_iff.mp (by rw [h]; norm_num))
  · exact inv_mul_cancel₀ (norm_ne_zero_iff.mp (by rw [jmLineCoordinate_second_norm hv h]; norm_num))

private theorem jmLineCoordinate_bound {v z : ℂ × ℂ} (hv : ‖v‖ = 1) :
    ‖jmLineCoordinate v z‖ ≤ ‖z‖ := by
  unfold jmLineCoordinate
  split_ifs with h
  · change ‖v.1⁻¹*z.1‖ ≤ _
    rw [norm_mul,norm_inv,h,inv_one,one_mul,Prod.norm_def]
    exact le_max_left _ _
  · change ‖v.2⁻¹*z.2‖ ≤ _
    rw [norm_mul,norm_inv,jmLineCoordinate_second_norm hv h,inv_one,one_mul,Prod.norm_def]
    exact le_max_right _ _

private def jm_linePropagator (w : ℤ → ℂ × ℂ) (q : ℤ → ℂ)
    (P : ℤ → (ℂ × ℂ →L[ℂ] ℂ × ℂ)) (n m : ℤ) : ℂ × ℂ →L[ℂ] ℂ × ℂ :=
  (ContinuousLinearMap.toSpanSingleton ℂ (jmSplitRatio q n m • w n)).comp
    ((jmLineCoordinate (w m)).comp (P m))

private theorem jm_linePropagator_apply (w : ℤ → ℂ × ℂ) (q : ℤ → ℂ)
    (P : ℤ → (ℂ × ℂ →L[ℂ] ℂ × ℂ)) (n m : ℤ) (z : ℂ × ℂ) :
    jm_linePropagator w q P n m z =
      jmLineCoordinate (w m) (P m z) • (jmSplitRatio q n m • w n) := rfl

private theorem jm_linePropagator_bound (w : ℤ → ℂ × ℂ) (q : ℤ → ℂ)
    (P : ℤ → (ℂ × ℂ →L[ℂ] ℂ × ℂ)) (hw : ∀ n, ‖w n‖ = 1)
    (K : ℝ) (hK : 0 ≤ K) (hP : ∀ n, ‖P n‖ ≤ K)
    (n m : ℤ) : ‖jm_linePropagator w q P n m‖ ≤ K*‖jmSplitRatio q n m‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  rw [jm_linePropagator_apply, norm_smul, norm_smul,hw, mul_one]
  have hz : ‖jmLineCoordinate (w m) (P m z)‖ ≤ K*‖z‖ :=
    (jmLineCoordinate_bound (hw m)).trans ((ContinuousLinearMap.le_opNorm (P m) z).trans
      (mul_le_mul_of_nonneg_right (hP m) (norm_nonneg _)))
  exact (mul_le_mul_of_nonneg_right hz (norm_nonneg _)).trans_eq (by ring)

private theorem jm_linePropagator_self (w : ℤ → ℂ × ℂ) (q : ℤ → ℂ)
    (P : ℤ → (ℂ × ℂ →L[ℂ] ℂ × ℂ)) (hw : ∀ n, ‖w n‖ = 1) (hq : ∀ n, q n ≠ 0)
    (hP : ∀ n z, ∃ a : ℂ, P n z = a • w n) (m : ℤ) (z : ℂ × ℂ) :
    jm_linePropagator w q P m m z = P m z := by
  obtain ⟨a,ha⟩ := hP m z
  rw [jm_linePropagator_apply,jmSplitRatio_self q hq,one_smul,ha,map_smul,
    jmLineCoordinate_apply_self (hw m),smul_eq_mul,mul_one]

private theorem jm_linePropagator_step (T : ℤ → ℂ × ℂ → ℂ × ℂ)
    (hT : ∀ n (a : ℂ) z, T n (a • z) = a • T n z) (w : ℤ → ℂ × ℂ) (q : ℤ → ℂ)
    (P : ℤ → (ℂ × ℂ →L[ℂ] ℂ × ℂ)) (hq : ∀ n, q n ≠ 0)
    (hw : ∀ n, T n (w n) = q n • w (n+1)) (n m : ℤ) (z : ℂ × ℂ) :
    jm_linePropagator w q P (n+1) m z = T n (jm_linePropagator w q P n m z) := by
  simp only [jm_linePropagator_apply,hT,hw,jmSplitRatio_step q hq,← mul_smul]
  congr 1
  ring
  
/-- From two invariant complementary unit lines, bounded projections, a
uniform bound on the ratio of wedge moduli, and positive uniform log growth
on one line, construct both full two-sided exponential propagators. -/
def jmStepDichotomy_of_unit_lines (T : ℤ → ℂ × ℂ → ℂ × ℂ)
    (hT : ∀ n (a : ℂ) z, T n (a • z) = a • T n z)
    (hdet : ∀ n x y, jmWedge (T n x) (T n y) = jmWedge x y)
    (v u : ℤ → ℂ × ℂ) (hv : ∀ n, ‖v n‖ = 1) (hu : ∀ n, ‖u n‖ = 1)
    (P Q : ℤ → (ℂ × ℂ →L[ℂ] ℂ × ℂ))
    (hP : ∀ n z, ∃ a : ℂ, P n z = a • v n) (hQ : ∀ n z, ∃ a : ℂ, Q n z = a • u n)
    (hPQ : ∀ n z, P n z + Q n z = z)
    (K : ℝ) (hK : 0 ≤ K) (hPK : ∀ n, ‖P n‖ ≤ K) (hQK : ∀ n, ‖Q n‖ ≤ K)
    (D : ℝ) (hD : 0 ≤ D)
    (hd : ∀ n m, jmWedge (v n) (u n) ≠ 0 ∧
      ‖jmWedge (v m) (u m)‖ / ‖jmWedge (v n) (u n)‖ ≤ D)
    (r q : ℤ → ℂ) (hr : ∀ n, T n (v n) = r n • v (n+1))
    (hq : ∀ n, T n (u n) = q n • u (n+1))
    (γ H : ℝ) (hγ : 0 < γ)
    (hlog : ∀ m : ℤ, ∀ N : ℕ,
      γ*(N : ℝ)-H ≤ ∑ j ∈ range N, Real.log ‖T (m+(j : ℤ)) (u (m+(j : ℤ)))‖) :
    JMStepDichotomy T := by
  let d (n : ℤ) := jmWedge (v n) (u n)
  have hd_step (n : ℤ) : r n*q n*d (n+1) = d n := by
    have h := hdet n (v n) (u n)
    rwa [hr,hq,jmWedge_smul] at h
  have hqn (n : ℤ) : q n ≠ 0 := by
    intro h
    exact (hd n n).1 (by simpa [d,h] using (hd_step n).symm)
  have hrn (n : ℤ) : r n ≠ 0 := by
    intro h
    exact (hd n n).1 (by simpa [d,h] using (hd_step n).symm)
  have hlog' (m : ℤ) (N : ℕ) :
      γ*(N : ℝ)-H ≤ ∑ j ∈ range N, Real.log ‖q (m+(j : ℤ))‖ := by
    simpa only [hq,norm_smul,hu,mul_one] using hlog m N
  refine {
    stable := jm_linePropagator v r P
    unstable := jm_linePropagator u q Q
    stable_step := jm_linePropagator_step T hT v r P hrn hr
    unstable_step := jm_linePropagator_step T hT u q Q hqn hq
    split := ?_
    gamma := γ
    constant := K*(max D 1*Real.exp H)
    gamma_pos := hγ
    constant_nonneg := by positivity
    stable_bound := ?_
    unstable_bound := ?_ }
  · intro m z
    rw [jm_linePropagator_self v r P hv hrn hP,jm_linePropagator_self u q Q hu hqn hQ]
    exact hPQ m z
  · intro n m hmn
    have hb := jmSplitRatio_contracting_forward q r d hqn hrn hd_step
      D hD hd γ H hlog' n m hmn
    calc
      _ ≤ K*‖jmSplitRatio r n m‖ := jm_linePropagator_bound v r P hv K hK hPK n m
      _ ≤ K*(D*Real.exp H*expDecay γ (n-m)) := mul_le_mul_of_nonneg_left hb hK
      _ ≤ _ := by
        rw [← mul_assoc K _ (expDecay γ (n-m))]
        apply mul_le_mul_of_nonneg_right _ (by unfold expDecay; positivity)
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (le_max_left D 1) (Real.exp_pos _).le) hK
  · intro n m hnm
    have hb := jmSplitRatio_expanding_backwards q hqn γ H hlog' n m hnm
    calc
      _ ≤ K*‖jmSplitRatio q n m‖ := jm_linePropagator_bound u q Q hu K hK hQK n m
      _ ≤ K*(Real.exp H*expDecay γ (n-m)) := mul_le_mul_of_nonneg_left hb hK
      _ ≤ _ := by
        rw [← mul_assoc K _ (expDecay γ (n-m))]
        apply mul_le_mul_of_nonneg_right _ (by unfold expDecay; positivity)
        have hf : Real.exp H ≤ max D 1 * Real.exp H := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_right D 1)
            (Real.exp_pos H).le
        exact mul_le_mul_of_nonneg_left hf hK

private theorem jmWedge_unit_bound (x y : ℂ × ℂ) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖jmWedge x y‖ ≤ 2 := by
  have hx₁ : ‖x.1‖ ≤ 1 := hx ▸ le_max_left ‖x.1‖ ‖x.2‖
  have hx₂ : ‖x.2‖ ≤ 1 := hx ▸ le_max_right ‖x.1‖ ‖x.2‖
  have hy₁ : ‖y.1‖ ≤ 1 := hy ▸ le_max_left ‖y.1‖ ‖y.2‖
  have hy₂ : ‖y.2‖ ≤ 1 := hy ▸ le_max_right ‖y.1‖ ‖y.2‖
  unfold jmWedge
  apply (norm_sub_le _ _).trans
  rw [norm_mul,norm_mul,show (2 : ℝ) = 1*1+1*1 by norm_num]
  exact add_le_add (mul_le_mul hx₁ hy₂ (norm_nonneg _) zero_le_one)
    (mul_le_mul hx₂ hy₁ (norm_nonneg _) zero_le_one)

private theorem jmWedge_lower_of_split
    (v u : ℂ × ℂ) (hv : ‖v‖ = 1) (hu : ‖u‖ = 1)
    (P Q : ℂ × ℂ →L[ℂ] ℂ × ℂ) (K : ℝ) (hK : ‖P‖ ≤ K)
    (hP : ∀ z, ∃ a : ℂ, P z = a • v) (hQ : ∀ z, ∃ a : ℂ, Q z = a • u)
    (hPQ : ∀ z, P z + Q z = z) :
    1 ≤ K*‖jmWedge v u‖ := by
  have hz : ∃ z : ℂ × ℂ, ‖z‖ = 1 ∧ ‖jmWedge z u‖ = 1 := by
    by_cases h : ‖u.1‖ = 1
    · exact ⟨(0,1),by norm_num [Prod.norm_def],by simpa [jmWedge] using h⟩
    · exact ⟨(1,0),by norm_num [Prod.norm_def],
        by simpa [jmWedge] using jmLineCoordinate_second_norm hu h⟩
  obtain ⟨z,hz,hzu⟩ := hz
  obtain ⟨a,ha⟩ := hP z
  obtain ⟨b,hb⟩ := hQ z
  have hm : jmWedge z u = a*jmWedge v u := by
    nth_rw 1 [← hPQ z]
    rw [ha,hb]
    simp only [jmWedge,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  have haK : ‖a‖ ≤ K := by
    have hh := ContinuousLinearMap.le_opNorm P z
    rw [ha,norm_smul,hv,hz,mul_one,mul_one] at hh
    exact hh.trans hK
  have h := mul_le_mul_of_nonneg_right haK (norm_nonneg (jmWedge v u))
  rwa [← norm_mul, ← hm,hzu] at h

/-- Explicit rank-one projection data. This is an algebraic formulation:
the norm-one generator need not be chosen continuously. -/
def jmRankOneProjection (P : ℂ × ℂ →L[ℂ] ℂ × ℂ) : Prop :=
  ∃ v : ℂ × ℂ, ‖v‖ = 1 ∧ P v = v ∧ ∀ z, ∃ a : ℂ, P z = a • v

/-- An invariant pair of complementary rank-one projections on the phase
orbit gives exponential dichotomy once the unit expanding-line logarithms
have a uniform positive Cesàro lower bound. No continuous choice of line
generators and no stability assumption are needed. -/
def jmStepDichotomy_of_rankOne_projections
    (T : ℤ → ℂ × ℂ → ℂ × ℂ)
    (hT : ∀ n (a : ℂ) z, T n (a • z) = a • T n z)
    (hdet : ∀ n x y, jmWedge (T n x) (T n y) = jmWedge x y)
    (P Q : ℤ → (ℂ × ℂ →L[ℂ] ℂ × ℂ))
    (hP : ∀ n, jmRankOneProjection (P n)) (hQ : ∀ n, jmRankOneProjection (Q n))
    (hPQ : ∀ n z, P n z + Q n z = z)
    (hPT : ∀ n z, P (n+1) (T n z) = T n (P n z))
    (hQT : ∀ n z, Q (n+1) (T n z) = T n (Q n z))
    (K : ℝ) (hK : 0 ≤ K) (hPK : ∀ n, ‖P n‖ ≤ K) (hQK : ∀ n, ‖Q n‖ ≤ K)
    (f : ℤ → ℝ) (hf : ∀ n u, ‖u‖ = 1 → Q n u = u → f n = Real.log ‖T n u‖)
    (γ M : ℝ) (hγ : 0 < γ) (hM : 0 ≤ M) (hshort : ∀ n, -M ≤ f n)
    (N₀ : ℕ) (hlong : ∀ m : ℤ, ∀ N ≥ N₀, γ*(N : ℝ) ≤ ∑ j ∈ range N, f (m+(j : ℤ))) :
    JMStepDichotomy T := by
  choose v hv hPv hvspan using hP
  choose u hu hQu huspan using hQ
  have hd (n m : ℤ) : jmWedge (v n) (u n) ≠ 0 ∧
      ‖jmWedge (v m) (u m)‖ / ‖jmWedge (v n) (u n)‖ ≤ 2*K := by
    have hn := jmWedge_lower_of_split (v n) (u n) (hv n) (hu n)
      (P n) (Q n) K (hPK n) (hvspan n) (huspan n) (hPQ n)
    have hne : jmWedge (v n) (u n) ≠ 0 := by
      intro h
      rw [h,norm_zero,mul_zero] at hn
      norm_num at hn
    refine ⟨hne,(div_le_iff₀ (norm_pos_iff.mpr hne)).mpr ?_⟩
    exact (jmWedge_unit_bound (v m) (u m) (hv m) (hu m)).trans (by linarith)
  have hr (n : ℤ) : ∃ a : ℂ, T n (v n) = a • v (n+1) := by
    simpa only [hPT,hPv] using hvspan (n+1) (T n (v n))
  have hq (n : ℤ) : ∃ a : ℂ, T n (u n) = a • u (n+1) := by
    simpa only [hQT,hQu] using huspan (n+1) (T n (u n))
  choose r hr using hr
  choose q hq using hq
  refine jmStepDichotomy_of_unit_lines T hT hdet v u hv hu P Q hvspan huspan hPQ
    K hK hPK hQK (2*K) (by positivity) hd r q hr hq γ ((γ+M)*(N₀ : ℝ)) hγ ?_
  intro m N
  simpa only [hf _ (u _) (hu _) (hQu _)] using
    jm_uniform_log_growth_all_lengths f γ M hγ hM hshort N₀ hlong m N

/-- On a compact phase space continuity supplies the projection and
short-word bounds. It is enough to have a strictly positive limit of the
uniform Cesàro averages of the expanding-line logarithmic observable. -/
def jmStepDichotomy_of_compact_phase_split {X : Type*} [TopologicalSpace X]
    [CompactSpace X] (σ : X → X) (orbit : ℤ → X)
    (horbit : ∀ m : ℤ, ∀ j : ℕ, orbit (m+(j : ℤ)) = σ^[j] (orbit m))
    (T : X → ℂ × ℂ → ℂ × ℂ)
    (hT : ∀ p (a : ℂ) z, T p (a • z) = a • T p z)
    (hdet : ∀ p x y, jmWedge (T p x) (T p y) = jmWedge x y)
    (P Q : X → (ℂ × ℂ →L[ℂ] ℂ × ℂ))
    (hP : ∀ p, jmRankOneProjection (P p)) (hQ : ∀ p, jmRankOneProjection (Q p))
    (hPQ : ∀ p z, P p z + Q p z = z)
    (hPT : ∀ p z, P (σ p) (T p z) = T p (P p z))
    (hQT : ∀ p z, Q (σ p) (T p z) = T p (Q p z))
    (hPc : Continuous P) (hQc : Continuous Q)
    (f : X → ℝ) (hfc : Continuous f)
    (hf : ∀ p u, ‖u‖ = 1 → Q p u = u → f p = Real.log ‖T p u‖)
    (L : ℝ) (hL : 0 < L)
    (havg : ∀ ε > (0 : ℝ), ∃ N₀ : ℕ, ∀ p : X, ∀ N ≥ N₀,
      |((∑ j ∈ range N, f (σ^[j] p)) / (N : ℝ))-L| ≤ ε) :
    JMStepDichotomy (fun n => T (orbit n)) := by
  choose KP hKP using (isCompact_range hPc.norm).bddAbove
  choose KQ hKQ using (isCompact_range hQc.norm).bddAbove
  choose Mf hMf using (isCompact_range hfc).bddBelow
  choose N₀ hN₀ using havg (L/2) (by positivity)
  let K := max 0 (max KP KQ)
  let M := max 0 (-Mf)
  have hin (n : ℤ) : orbit (n+1) = σ (orbit n) := by
    simpa using horbit n 1
  refine jmStepDichotomy_of_rankOne_projections
    (fun n => T (orbit n)) (fun n => hT (orbit n)) (fun n => hdet (orbit n))
    (fun n => P (orbit n)) (fun n => Q (orbit n))
    (fun n => hP (orbit n)) (fun n => hQ (orbit n)) (fun n => hPQ (orbit n))
    (fun n z => by rw [hin]; exact hPT (orbit n) z)
    (fun n z => by rw [hin]; exact hQT (orbit n) z)
    K (le_max_left _ _) ?_ ?_
    (fun n => f (orbit n)) (fun n => hf (orbit n)) (L/2) M (by positivity)
    (le_max_left _ _) ?_ (max 1 N₀) ?_
  · intro n
    exact (hKP ⟨orbit n,rfl⟩).trans ((le_max_left _ _).trans (le_max_right _ _))
  · intro n
    exact (hKQ ⟨orbit n,rfl⟩).trans ((le_max_right _ _).trans (le_max_right _ _))
  · intro n
    have h := le_max_right 0 (-Mf)
    have hf := hMf ⟨orbit n,rfl⟩
    change Mf ≤ f (orbit n) at hf
    linarith
  · intro m N hN
    have hNp : (0 : ℝ) < N := by
      exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one ((le_max_left _ _).trans hN)
    have ha := hN₀ (orbit m) N ((le_max_right _ _).trans hN)
    have hb := (abs_le.mp ha).1
    have hc : L/2 ≤ (∑ j ∈ range N, f (σ^[j] (orbit m))) / (N : ℝ) := by linarith
    simpa only [horbit] using (le_div_iff₀ hNp).mp hc

end ExtendedHarper
