import ExtendedHarper.AvalanchePrinciple
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The long-chain extension in the near-rational step, by grouping
consecutive triples as in the Bourgain–Jitomirskaya argument. -/

noncomputable section
namespace ExtendedHarper
open scoped Matrix Matrix.Norms.L2Operator
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℂ
set_option maxHeartbeats 1300000

def avalancheSegment (A : ℕ → M₂) (k n : ℕ) : M₂ :=
  avalancheProduct (fun j => A (k+j)) n

def avalancheLogSize (A : ℕ → M₂) (k : ℕ) : ℝ :=
  Real.log ‖A k‖

def avalancheLogLoss (A : ℕ → M₂) (k : ℕ) : ℝ :=
  avalancheLogSize A k + avalancheLogSize A (k+1) - Real.log ‖A (k+1)*A k‖

def avalancheWeight (A : ℕ → M₂) (k : ℕ) : ℕ → ℝ
  | 0 => 0
  | 1 => avalancheLogSize A k
  | n+2 => avalancheWeight A k (n+1) + avalancheLogSize A (k+(n+1)) - avalancheLogLoss A (k+n)

def avalancheError (A : ℕ → M₂) (k n : ℕ) : ℝ :=
  Real.log ‖avalancheSegment A k n‖ - avalancheWeight A k n

def avalancheTriples (A : ℕ → M₂) (k : ℕ) : M₂ :=
  avalancheSegment A (3*k) 3

theorem avalancheSegment_append (A : ℕ → M₂) (k n m : ℕ) :
    avalancheSegment A k (n+m) = avalancheSegment A (k+n) m * avalancheSegment A k n := by
  induction m with
  | zero => simp [avalancheSegment,avalancheProduct]
  | succ m ih =>
    rw [Nat.add_succ]
    change A (k+(n+m)) * avalancheSegment A k (n+m) =
      (A ((k+n)+m) * avalancheSegment A (k+n) m) * avalancheSegment A k n
    rw [ih,mul_assoc,Nat.add_assoc]

theorem avalancheTriples_segment (A : ℕ → M₂) (k n : ℕ) :
    avalancheSegment (avalancheTriples A) k n = avalancheSegment A (3*k) (3*n) := by
  induction n with
  | zero => simp [avalancheSegment,avalancheProduct]
  | succ n ih =>
    rw [Nat.mul_succ,avalancheSegment_append]
    rw [show avalancheSegment (avalancheTriples A) (k+n) 1 = avalancheTriples A (k+n) by
      simp [avalancheSegment,avalancheProduct]]
    rw [ih,avalancheTriples,Nat.mul_add]
    exact (avalancheSegment_append A (3*k) (3*n) 3).symm

theorem avalancheSegment_det_norm (A : ℕ → M₂) (hd : ∀ k, ‖(A k).det‖ = 1) (k n : ℕ) :
    ‖(avalancheSegment A k n).det‖ = 1 := by
  induction n with
  | zero => simp [avalancheSegment,avalancheProduct]
  | succ n ih =>
    change ‖(A (k+n)*avalancheSegment A k n).det‖ = 1
    rw [Matrix.det_mul,norm_mul,hd,ih,one_mul]

theorem avalancheSegment_norm_pos (A : ℕ → M₂) (hd : ∀ k, ‖(A k).det‖ = 1) (k n : ℕ) :
    0 < ‖avalancheSegment A k n‖ :=
  norm_pos_iff.mpr (fun he => by simpa [he] using avalancheSegment_det_norm A hd k n)

theorem avalancheWeight_sum (A : ℕ → M₂) (k n : ℕ) :
    avalancheWeight A k (n+1) =
      (∑ j ∈ Finset.range (n+1), avalancheLogSize A (k+j)) -
      ∑ j ∈ Finset.range n, avalancheLogLoss A (k+j) := by
  induction n with
  | zero => simp [avalancheWeight]
  | succ n ih =>
    rw [avalancheWeight,ih,Finset.sum_range_succ (fun j => avalancheLogSize A (k+j)) (n+1),
      Finset.sum_range_succ (fun j => avalancheLogLoss A (k+j)) n]
    ring

private theorem avalancheWeight_append (A : ℕ → M₂) (k n m : ℕ) (hn : 0 < n) (hm : 0 < m) :
    avalancheWeight A k (n+m) =
      avalancheWeight A k n + avalancheWeight A (k+n) m - avalancheLogLoss A (k+(n-1)) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  clear hm
  induction m with
  | zero => simp [avalancheWeight,Nat.succ_eq_add_one]
  | succ m ih =>
    have he : n.succ + (m+1).succ = (n.succ+m)+2 := by omega
    rw [he]
    simp only [avalancheWeight]
    change avalancheWeight A k (n.succ + m.succ) +
        avalancheLogSize A (k+((n.succ+m)+1))-avalancheLogLoss A (k+(n.succ+m)) =
      avalancheWeight A k n.succ +
        (avalancheWeight A (k+n.succ) m.succ + avalancheLogSize A ((k+n.succ)+(m+1)) -
          avalancheLogLoss A ((k+n.succ)+m))-avalancheLogLoss A (k+(n.succ-1))
    rw [ih,show k+((n.succ+m)+1)=(k+n.succ)+(m+1) by omega,
      show k+(n.succ+m)=(k+n.succ)+m by omega]
    ring

theorem avalancheError_eq_shortExpr (A : ℕ → M₂) (k m : ℕ) (hm : 0 < m) :
    avalancheError A k (m+1) =
      Real.log ‖avalancheSegment A k (m+1)‖ +
        (∑ j ∈ Finset.range (m-1), avalancheLogSize A (k+(j+1))) -
        ∑ j ∈ Finset.range m, Real.log ‖A (k+(j+1))*A (k+j)‖ := by
  unfold avalancheError
  rw [avalancheWeight_sum]
  simp only [avalancheLogLoss,Finset.sum_sub_distrib,Finset.sum_add_distrib,Nat.add_assoc]
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [show m.succ-1 = m by omega]
  rw [Finset.sum_range_succ (fun j => avalancheLogSize A (k+j)) (m+1),
    Finset.sum_range_succ (fun j => avalancheLogSize A (k+(j+1))) m]
  ring

theorem avalanche_short_segment_error (A : ℕ → M₂) (hd : ∀ k, ‖(A k).det‖ = 1)
    (k m : ℕ) (hm : 0 < m) {μ : ℝ} (hμ : 16*((m : ℝ)+1) ≤ μ)
    (hA : ∀ j < m+1, μ ≤ ‖A (k+j)‖)
    (hL : ∀ j < m, avalancheLogLoss A (k+j) ≤ Real.log μ/2) :
    |avalancheError A k (m+1)| ≤ 22*((m : ℝ)+1)/μ := by
  let B (j : ℕ) := A (k+j)
  have hpos (j : ℕ) : 0 < ‖B j‖ := by
    have hh := hd (k+j)
    apply norm_pos_iff.mpr
    intro hz
    change B j = 0 at hz
    change ‖(B j).det‖ = 1 at hh
    simp [hz] at hh
  have hmup : 0 < μ := by
    have : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
    linarith
  have hp (j : ℕ) (hj : j < m) :
      (Real.sqrt μ)⁻¹ ≤ ‖B (j+1)*B j‖/(‖B (j+1)‖*‖B j‖) := by
    have hP : 0 < ‖B (j+1)*B j‖ := by
      apply norm_pos_iff.mpr
      intro hz
      have h1 : ‖(B (j+1)*B j).det‖ = 1 := by
        rw [Matrix.det_mul,norm_mul,show ‖(B (j+1)).det‖ = 1 from hd _,show ‖(B j).det‖ = 1 from hd _,mul_one]
      simp [hz] at h1
    apply (Real.log_le_log_iff (inv_pos.mpr (Real.sqrt_pos.mpr hmup))
      (div_pos hP (mul_pos (hpos _) (hpos _)))).mp
    rw [Real.log_inv, Real.log_sqrt hmup.le, Real.log_div hP.ne' (mul_pos (hpos _) (hpos _)).ne',
      Real.log_mul (hpos _).ne' (hpos _).ne']
    have h := hL j hj
    change Real.log ‖A (k+j)‖+Real.log ‖A (k+j+1)‖-
      Real.log ‖A (k+j+1)*A (k+j)‖ ≤ _ at h
    simpa only [B,Nat.add_assoc,neg_div] using (show - (Real.log μ/2) ≤
      Real.log ‖A (k+j+1)*A (k+j)‖ - (Real.log ‖A (k+j+1)‖+Real.log ‖A (k+j)‖) by linarith only [h])
  rw [avalancheError_eq_shortExpr A k m hm]
  exact avalanche_short_chain B (fun j => hd _) m hm hμ hA hp

#print axioms avalanche_short_segment_error

def AvalancheGood (A : ℕ → M₂) (k n : ℕ) (μ : ℝ) : Prop :=
  (∀ j < n, μ ≤ ‖A (k+j)‖) ∧
  (∀ j, j+1 < n → avalancheLogLoss A (k+j) ≤ Real.log μ/2)


private theorem avalancheGood_segment {A : ℕ → M₂} {k n u v : ℕ} {μ : ℝ}
    (h : AvalancheGood A k n μ) (huv : u+v ≤ n) : AvalancheGood A (k+u) v μ := by
  constructor
  · intro j hj
    rw [add_assoc]
    exact h.1 _ (by omega)
  · intro j hj
    rw [add_assoc]
    exact h.2 _ (by omega)

private theorem avalancheGood_short_error {A : ℕ → M₂} (hd : ∀ k, ‖(A k).det‖ = 1)
    {k m : ℕ} {μ : ℝ} (hm : 0 < m) (hμ : 16*((m : ℝ)+1) ≤ μ)
    (h : AvalancheGood A k (m+1) μ) :
    |avalancheError A k (m+1)| ≤ 22*((m : ℝ)+1)/μ :=
  avalanche_short_segment_error A hd k m hm hμ h.1 (fun j hj => h.2 j (Nat.succ_lt_succ hj))

private theorem avalancheTriples_loss_eq (A : ℕ → M₂) (k : ℕ) :
    avalancheLogLoss (avalancheTriples A) k =
      avalancheLogLoss A (3*k+2)+avalancheError A (3*k) 3+
        avalancheError A (3*k+3) 3-avalancheError A (3*k) 6 := by
  have hs := avalancheSegment_append A (3*k) 3 3
  have he : avalancheTriples A (k+1)*avalancheTriples A k = avalancheSegment A (3*k) 6 := by
    rw [avalancheTriples,avalancheTriples,Nat.mul_add, mul_one]
    exact hs.symm
  have hw := avalancheWeight_append A (3*k) 3 3 (by decide) (by decide)
  unfold avalancheLogLoss
  rw [he]
  unfold avalancheLogSize avalancheTriples avalancheError
  change _ = _ + _ + _ - _
  rw [show 3*(k+1)=3*k+3 by omega,hw]
  simp only [show (3 : ℕ)-1 = 2 by decide,avalancheLogLoss,avalancheLogSize]
  ring

private theorem log_four_ge_one : 1 ≤ Real.log 4 := by
  rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
  norm_num
  linarith [Real.log_two_gt_d9]

private theorem avalancheTriples_good {A : ℕ → M₂} (hd : ∀ k, ‖(A k).det‖ = 1)
    {k n : ℕ} {μ : ℝ} (hμ : 2048 ≤ μ) (h : AvalancheGood A (3*k) (3*n) μ) :
    AvalancheGood (avalancheTriples A) k n (4*μ) := by
  have hμp : 0 < μ := by linarith
  have hμ₄ : 16 ≤ μ := by linarith
  have hx : Real.log 4+Real.log 4 ≤ Real.log μ := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    exact Real.log_le_log (by norm_num) (by norm_num; exact hμ₄)
  have h66 : 66/μ ≤ 1 := (div_le_one hμp).mpr (by linarith)
  have h264 : 264/μ ≤ 1/2 := (div_le_iff₀ hμp).mpr (by linarith)
  constructor
  · intro j hj
    have hs : AvalancheGood A (3*(k+j)) 3 μ := by
      rw [Nat.mul_add]
      exact avalancheGood_segment h (u := 3*j) (v := 3) (by omega)
    have hshort := avalancheGood_short_error hd (m := 2) (by decide)
      (by norm_num; linarith) hs
    have hweight : 2*Real.log μ ≤ avalancheWeight A (3*(k+j)) 3 := by
      have hlog (u : ℕ) (hu : u < 3) : Real.log μ ≤ avalancheLogSize A (3*(k+j)+u) :=
        Real.log_le_log hμp (hs.1 u hu)
      have hLoss₀ := hs.2 0 (by decide)
      have hLoss₁ := hs.2 1 (by decide)
      have he₀ := hlog 0 (by decide)
      have he₁ := hlog 1 (by decide)
      have he₂ := hlog 2 (by decide)
      norm_num [avalancheWeight] at he₀ he₁ he₂ hLoss₀ hLoss₁ ⊢
      linarith only [he₀,he₁,he₂,hLoss₀,hLoss₁]
    have hlog : Real.log (4*μ) ≤ Real.log ‖avalancheTriples A (k+j)‖ := by
      rw [Real.log_mul (by norm_num) hμp.ne']
      change Real.log 4+Real.log μ ≤ Real.log ‖avalancheSegment A (3*(k+j)) 3‖
      have he := (abs_le.mp hshort).1
      dsimp only [avalancheError] at he
      norm_num at he
      linarith only [he,hweight,hx,h66,log_four_ge_one]
    exact (Real.log_le_log_iff (by positivity) (avalancheSegment_norm_pos A hd _ _)).mp hlog
  · intro j hj
    rw [avalancheTriples_loss_eq,Real.log_mul (by norm_num) hμp.ne']
    have hS : AvalancheGood A (3*(k+j)) 6 μ := by
      rw [Nat.mul_add]
      exact avalancheGood_segment h (u := 3*j) (v := 6) (by omega)
    have hS₁ : AvalancheGood A (3*(k+j)) 3 μ := by
      simpa using (avalancheGood_segment hS (u := 0) (v := 3) (by decide))
    have hS₂ : AvalancheGood A (3*(k+j)+3) 3 μ :=
      avalancheGood_segment hS (u := 3) (v := 3) (by decide)
    have e₁ := (abs_le.mp (avalancheGood_short_error hd (m := 2) (by decide) (by norm_num; linarith) hS₁)).2
    have e₂ := (abs_le.mp (avalancheGood_short_error hd (m := 2) (by decide) (by norm_num; linarith) hS₂)).2
    have e₃ := (abs_le.mp (avalancheGood_short_error hd (m := 5) (by decide) (by norm_num; linarith) hS)).1
    norm_num at e₁ e₂ e₃
    have hl := hS.2 2 (by decide)
    linarith only [e₁,e₂,e₃,hl,h264,log_four_ge_one,
      show 66/μ+66/μ+132/μ = 264/μ by ring]

#print axioms avalancheTriples_good

private theorem avalancheTriples_weight_step (A : ℕ → M₂) (k n : ℕ) :
    (avalancheWeight (avalancheTriples A) k (n+2) - avalancheWeight A (3*k) (3*(n+2))) =
      (avalancheWeight (avalancheTriples A) k (n+1) - avalancheWeight A (3*k) (3*(n+1))) -
        avalancheError A (3*(k+n)) 3 + avalancheError A (3*(k+n)) 6 := by
  rw [show 3*(n+2) = 3*(n+1)+3 by omega,
    avalancheWeight_append A (3*k) (3*(n+1)) 3 (by omega) (by decide)]
  rw [avalancheWeight,avalancheTriples_loss_eq]
  unfold avalancheLogSize avalancheTriples
  rw [show 3*(k+(n+1)) = 3*(k+n)+3 by omega,
    show 3*k+3*(n+1) = 3*(k+n)+3 by omega,
    show 3*k+(3*(n+1)-1) = 3*(k+n)+2 by omega]
  unfold avalancheError
  ring

private theorem avalancheTriples_weight_error {A : ℕ → M₂}
    (hd : ∀ k, ‖(A k).det‖ = 1) {k n : ℕ} {μ : ℝ} (hμ : 2048 ≤ μ)
    (h : AvalancheGood A (3*k) (3*n) μ) :
    |avalancheWeight (avalancheTriples A) k n - avalancheWeight A (3*k) (3*n)| ≤
      198*(n : ℝ)/μ := by
  have hμp : 0 < μ := by linarith
  induction n with
  | zero => simp [avalancheWeight]
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      have he := avalancheGood_short_error hd (m := 2) (by decide)
        (by norm_num; linarith) (by simpa using h : AvalancheGood A (3*k) 3 μ)
      change |avalancheError A (3*k) 3| ≤ _
      push_cast
      exact he.trans (div_le_div_of_nonneg_right (by norm_num) hμp.le)
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      have hp : AvalancheGood A (3*k) (3*j.succ) μ := by
        simpa only [add_zero] using (avalancheGood_segment h (u := 0) (v := 3*j.succ) (by omega))
      have hind := ih hp
      have hs : AvalancheGood A (3*(k+j)) 6 μ := by
        rw [Nat.mul_add]
        exact avalancheGood_segment h (u := 3*j) (v := 6) (by omega)
      have ht : AvalancheGood A (3*(k+j)) 3 μ := by
        simpa using (avalancheGood_segment hs (u := 0) (v := 3) (by decide))
      have e₃ := avalancheGood_short_error hd (m := 2) (by decide) (by norm_num; linarith) ht
      have e₆ := avalancheGood_short_error hd (m := 5) (by decide) (by norm_num; linarith) hs
      norm_num at e₃ e₆
      rw [avalancheTriples_weight_step]
      refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hind e₃)) e₆) |>.trans ?_
      push_cast
      ring_nf
      rfl

theorem avalanche_long_triple_error (A : ℕ → M₂) (hd : ∀ k, ‖(A k).det‖ = 1)
    (s k t : ℕ) (ht : t = 1 ∨ t = 2) {μ : ℝ} (hμ : 2048 ≤ μ)
    (h : AvalancheGood A k (3^s*t) μ) :
    |avalancheError A k (3^s*t)| ≤ 200*((3^s*t : ℕ) : ℝ)/μ := by
  induction s generalizing A k μ with
  | zero =>
    rcases ht with rfl | rfl
    · have he : avalancheError A k 1 = 0 := by
        simp [avalancheError,avalancheWeight,avalancheLogSize,avalancheSegment,avalancheProduct]
      simpa [he] using (show 0 ≤ 200/μ by positivity)
    · have he : avalancheError A k 2 = 0 := by
        simp only [avalancheError,avalancheWeight,avalancheLogLoss,avalancheLogSize,
          avalancheSegment,avalancheProduct,Nat.add_zero,mul_one]
        ring
      simpa [he] using (show 0 ≤ 200*2/μ by positivity)
  | succ s ih =>
    -- Reindex once so that the grouped chain starts at zero.
    let B (j : ℕ) := A (k+j)
    have hdB (j : ℕ) : ‖(B j).det‖ = 1 := hd _
    have hb : AvalancheGood B 0 (3*(3^s*t)) μ := by
      rw [pow_succ',mul_assoc] at h
      refine ⟨fun j hj => by simpa [B] using h.1 j hj,fun j hj => ?_⟩
      have hh : avalancheLogLoss B (0+j) = avalancheLogLoss A (k+j) := by
        simp [avalancheLogLoss,avalancheLogSize,B,Nat.add_assoc]
      rw [hh]
      exact h.2 j hj
    have htrip : AvalancheGood (avalancheTriples B) 0 (3^s*t) (4*μ) :=
      avalancheTriples_good hdB (by linarith) (by simpa using hb)
    have hdetT (j : ℕ) : ‖(avalancheTriples B j).det‖ = 1 :=
      avalancheSegment_det_norm B hdB _ _
    have hi := ih (A := avalancheTriples B) (k := 0) hdetT (by linarith) htrip
    have hw := avalancheTriples_weight_error hdB (k := 0) (by linarith : 2048 ≤ μ)
      (by simpa using hb)
    rw [pow_succ',mul_assoc]
    have hEq (n : ℕ) : avalancheError A k n = avalancheError B 0 n := by
      have hp : avalancheSegment A k n = avalancheSegment B 0 n := by
        simp [avalancheSegment,B]
      have hw (i : ℕ) : avalancheWeight A k i = avalancheWeight B 0 i := by
        cases i with
        | zero => rfl
        | succ i => simp only [avalancheWeight_sum,avalancheLogSize,avalancheLogLoss,B,
            Nat.zero_add,Nat.add_assoc]
      simp only [avalancheError,hp,hw]
    rw [hEq]
    have hf : avalancheError B 0 (3*(3^s*t)) = avalancheError (avalancheTriples B) 0 (3^s*t) +
        (avalancheWeight (avalancheTriples B) 0 (3^s*t)-avalancheWeight B 0 (3*(3^s*t))) := by
      unfold avalancheError
      rw [avalancheTriples_segment,mul_zero]
      ring
    rw [hf]
    simp only [mul_zero] at hw
    refine (abs_add_le _ _).trans ((add_le_add hi hw).trans ?_)
    push_cast
    have hn : 0 ≤ ((3 : ℝ)^s)*(t : ℝ) := by positivity
    rw [show 200*((3 : ℝ)^s*(t : ℝ))/(4*μ) = 50*((3 : ℝ)^s*(t : ℝ))/μ by ring,← add_div]
    apply div_le_div_of_nonneg_right _ (by linarith)
    nlinarith only [hn]

#print axioms avalanche_long_triple_error
end ExtendedHarper
