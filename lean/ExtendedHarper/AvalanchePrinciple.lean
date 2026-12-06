import ExtendedHarper.AvalancheSingularSplit
import ExtendedHarper.AvalancheDetNormalization

/-! The short-chain estimate used in the Bourgain–Jitomirskaya
large-scale step, with an explicit sufficient bound on chain length.
It holds for complex matrices of determinant modulus one. -/

noncomputable section
namespace ExtendedHarper
open scoped Matrix Matrix.Norms.L2Operator
open Matrix

local notation "M₂" => Matrix (Fin 2) (Fin 2) ℂ
set_option maxHeartbeats 1500000

private theorem avalancheProduct_scaled (A : ℕ → M₂) (c : ℕ → ℂ) (n : ℕ) :
    avalancheProduct (fun k => c k • A k) n =
      (∏ k ∈ Finset.range n, c k) • avalancheProduct A n := by
  induction n with
  | zero => simp [avalancheProduct]
  | succ n ih =>
    simp only [avalancheProduct,ih,Finset.prod_range_succ,smul_mul_assoc,mul_smul_comm,smul_smul]

private theorem short_binomial {x : ℝ} {N : ℕ} (hx : 0 ≤ x) (hN : (N : ℝ)*x ≤ 1/4) :
    (1+x)^N-1 ≤ 2*((N : ℝ)*x) := by
  let t := (N : ℝ)*x
  have ht : 0 ≤ t := by positivity
  have h1t : 0 < 1-t := by linarith
  have h := Real.prod_one_add_le_exp_sum (Finset.range N) (f := fun _ => x) (fun _ => hx)
  have hh : (1+x)^N ≤ Real.exp t := by simpa [t,Finset.prod_const,nsmul_eq_mul] using h
  have hhh := (Real.exp_bound_div_one_sub_of_interval ht (by linarith : t < 1))
  refine sub_le_iff_le_add.mpr (hh.trans (hhh.trans ?_))
  apply (div_le_iff₀ h1t).mpr
  nlinarith [mul_nonneg ht (show 0 ≤ 1-2*t by linarith)]

private theorem avalanche_dimless (A : ℕ → M₂) (hd : ∀ k, ‖(A k).det‖ = 1)
    (n : ℕ) {μ : ℝ} (hμ : 16*((n : ℝ)+1) ≤ μ)
    (hlarge : ∀ k < n+1, μ ≤ ‖A k‖)
    (hpair : ∀ k < n, (Real.sqrt μ)⁻¹ ≤ ‖A (k+1)*A k‖/(‖A (k+1)‖*‖A k‖)) :
    let B (k : ℕ) := (((‖A k‖)⁻¹ : ℝ) : ℂ) • A k
    |Real.log ‖avalancheProduct B (n+1)‖ -
        ∑ k ∈ Finset.range n, Real.log ‖B (k+1)*B k‖| ≤ 22*((n : ℝ)+1)/μ := by
  dsimp only
  have h16 : (16 : ℝ) ≤ μ := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hm : 0 < μ := by linarith
  have hnorm (k : ℕ) : 0 < ‖A k‖ :=
    norm_pos_iff.mpr (fun hz => by simpa [hz] using hd k)
  choose u v E hs using fun k => matrix_two_singular_split (A k) (hd k)
  let c (k : ℕ) : ℂ := (((‖A k‖)⁻¹ : ℝ) : ℂ)
  let B (k : ℕ) := c k • A k
  let F (k : ℕ) := c k • E k
  let U (k : ℕ) := c k • u k
  have hc (k : ℕ) : ‖c k‖ = (‖A k‖)⁻¹ := by
    simp [c,Complex.norm_real]
  have hB (k : ℕ) : B k = vecMulVec (U k) (v k) + F k := by
    unfold B F U
    rw [smul_vecMulVec, ← smul_add, ← (hs k).1]
  have hBN (k : ℕ) : ‖B k‖ = 1 := by
    rw [show B k = c k • A k by rfl,norm_smul,hc,inv_mul_cancel₀ (hnorm k).ne']
  have hRN (k : ℕ) : ‖(vecMulVec (U k) (v k) : M₂)‖ = 1 := by
    rw [show U k = c k • u k by rfl,smul_vecMulVec,norm_smul,hc,(hs k).2.1,
      inv_mul_cancel₀ (hnorm k).ne']
  let η := μ⁻¹^2
  let θ := (Real.sqrt μ)⁻¹
  have hθ : 0 < θ := inv_pos.mpr (Real.sqrt_pos.2 hm)
  have hθ1 : θ ≤ 1 :=
    inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by linarith))
  have hF (k : ℕ) (hk : k < n+1) : ‖F k‖ ≤ η := by
    rw [show F k = c k • E k by rfl,norm_smul,hc,(hs k).2.2,← pow_two]
    exact pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) (inv_anti₀ hm (hlarge k hk)) _
  have hPB (k : ℕ) (hk : k < n) : θ ≤ ‖B (k+1)*B k‖ := by
    unfold B
    rw [smul_mul_assoc,mul_smul_comm,smul_smul,norm_smul,norm_mul,hc,hc,
      ← mul_inv, mul_comm, ← div_eq_mul_inv]
    exact hpair k hk
  have hsqrt : Real.sqrt μ ≤ μ := Real.sqrt_le_iff.mpr ⟨hm.le,by nlinarith [sq_nonneg (μ-1)]⟩
  have hθμ : μ⁻¹ ≤ θ := inv_anti₀ (Real.sqrt_pos.mpr hm) hsqrt
  have hημ : η ≤ μ⁻¹/6 := by
    change μ⁻¹^2 ≤ μ⁻¹/6
    rw [← one_div μ]
    have hi : (1 : ℝ)/μ ≤ 1/6 :=
      (div_le_div_iff₀ hm (by norm_num)).mpr (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hi (show (0 : ℝ) ≤ 1/μ by positivity)]
  have hηθ : 3*η ≤ θ/2 := by linarith
  have hratio : η * (θ/2)⁻¹^2 = 4/μ := by
    dsimp [η,θ]
    rw [inv_div,div_inv_eq_mul,pow_two,pow_two]
    have hh : Real.sqrt μ * Real.sqrt μ = μ := Real.mul_self_sqrt hm.le
    field_simp
    nlinarith
  have hbin : (1+η * (θ/2)⁻¹^2)^(n+1)-1 ≤ 8*((n : ℝ)+1)/μ := by
    rw [hratio]
    have ht : ((n+1 : ℕ) : ℝ) * (4/μ) ≤ 1/4 := by
      rw [Nat.cast_add,Nat.cast_one,← mul_div_assoc,div_le_iff₀ hm]
      linarith
    refine (short_binomial (show 0 ≤ 4/μ by positivity) ht).trans_eq ?_
    push_cast
    ring
  have hbin' : (1+η * (θ/2)⁻¹^2)^(n+1)-1 ≤ 1/2 :=
    hbin.trans ((div_le_iff₀ hm).mpr (by linarith))
  have hterm : 6*η/θ ≤ 6/μ := by
    refine (div_le_div_of_nonneg_left (by positivity : 0 ≤ 6*η) (inv_pos.mpr hm) hθμ).trans_eq ?_
    dsimp [η]
    field_simp
  change |Real.log ‖avalancheProduct B (n+1)‖ -
        ∑ k ∈ Finset.range n, Real.log ‖B (k+1)*B k‖| ≤ _
  refine (avalanche_normalized_log_estimate B U v F hB hBN hRN n
    (sq_nonneg _) hθ hθ1 hηθ hF hPB hbin').trans ?_
  calc
    _ ≤ 2*(8*((n : ℝ)+1)/μ) + (n : ℝ)*(6/μ) :=
      add_le_add (mul_le_mul_of_nonneg_left hbin (by norm_num))
        (mul_le_mul_of_nonneg_left hterm (Nat.cast_nonneg n))
    _ ≤ _ := by
      field_simp [hm.ne']
      linarith

#print axioms avalanche_dimless

private theorem avalancheProduct_det (A : ℕ → M₂) (n : ℕ) :
    (avalancheProduct A n).det = ∏ k ∈ Finset.range n, (A k).det := by
  induction n with
  | zero => simp [avalancheProduct]
  | succ n ih => simp [avalancheProduct,Matrix.det_mul,ih,Finset.prod_range_succ,mul_comm]

/-- Bourgain–Jitomirskaya's adjacent cancellations for a short chain.
The parameter (n) counts adjacent pairs, so the chain has (n+1) blocks.
Here (16(n+1)leqmu) is a sufficient (stronger) length hypothesis
than the usual (n+1<mu). -/
theorem avalanche_short_chain (A : ℕ → M₂) (hd : ∀ k, ‖(A k).det‖ = 1)
    (n : ℕ) (hn : 0 < n) {μ : ℝ} (hμ : 16*((n : ℝ)+1) ≤ μ)
    (hlarge : ∀ k < n+1, μ ≤ ‖A k‖)
    (hpair : ∀ k < n, (Real.sqrt μ)⁻¹ ≤ ‖A (k+1)*A k‖/(‖A (k+1)‖*‖A k‖)) :
    |Real.log ‖avalancheProduct A (n+1)‖ +
        (∑ k ∈ Finset.range (n-1), Real.log ‖A (k+1)‖) -
        ∑ k ∈ Finset.range n, Real.log ‖A (k+1)*A k‖| ≤ 22*((n : ℝ)+1)/μ := by
  let c (k : ℕ) : ℂ := (((‖A k‖)⁻¹ : ℝ) : ℂ)
  let B (k : ℕ) := c k • A k
  have det_ne (k : ℕ) : (A k).det ≠ 0 := by
    intro hk
    have hh := hd k
    rw [hk] at hh
    norm_num at hh
  have hnorm (k : ℕ) : 0 < ‖A k‖ :=
    norm_pos_iff.mpr (fun hz => det_ne k (by simp [hz]))
  have hc (k : ℕ) : ‖c k‖ = (‖A k‖)⁻¹ := by
    simp [c,Complex.norm_real]
  have hprod : ‖avalancheProduct A (n+1)‖ ≠ 0 := by
    intro hz
    have hD : (avalancheProduct A (n+1)).det ≠ 0 := by
      rw [avalancheProduct_det]
      exact Finset.prod_ne_zero_iff.mpr (fun k _ => det_ne k)
    exact hD (by simp [norm_eq_zero.mp hz])
  have hfirst : Real.log ‖avalancheProduct B (n+1)‖ =
      Real.log ‖avalancheProduct A (n+1)‖ -
        ∑ k ∈ Finset.range (n+1), Real.log ‖A k‖ := by
    rw [show B = (fun k => c k • A k) by rfl,avalancheProduct_scaled,norm_smul,norm_prod]
    rw [Real.log_mul (Finset.prod_ne_zero_iff.mpr (fun k _ => by rw [hc]; exact inv_ne_zero (hnorm k).ne')) hprod,
      Real.log_prod (fun k _ => by rw [hc]; exact inv_ne_zero (hnorm k).ne')]
    simp only [hc,Real.log_inv,Finset.sum_neg_distrib,sub_eq_add_neg]
    ring
  have hsecond (k : ℕ) : Real.log ‖B (k+1)*B k‖ =
      Real.log ‖A (k+1)*A k‖ - (Real.log ‖A (k+1)‖+Real.log ‖A k‖) := by
    have hnz : ‖A (k+1) * A k‖ ≠ 0 := by
      intro hz
      have he := mul_ne_zero (det_ne (k+1)) (det_ne k)
      apply he
      rw [← Matrix.det_mul,norm_eq_zero.mp hz,Matrix.det_zero]
    unfold B
    rw [smul_mul_assoc,mul_smul_comm,smul_smul,norm_smul,norm_mul,hc,hc,
      Real.log_mul (mul_ne_zero (inv_ne_zero (hnorm _).ne') (inv_ne_zero (hnorm _).ne')) hnz,
      Real.log_mul (inv_ne_zero (hnorm _).ne') (inv_ne_zero (hnorm _).ne'),Real.log_inv,Real.log_inv]
    ring
  have h := avalanche_dimless A hd n hμ hlarge hpair
  change |Real.log ‖avalancheProduct B (n+1)‖ - ∑ k ∈ Finset.range n, Real.log ‖B (k+1)*B k‖| ≤ _ at h
  rw [hfirst] at h
  simp only [hsecond,Finset.sum_sub_distrib,Finset.sum_add_distrib] at h
  cases n with
  | zero => exact (Nat.lt_irrefl _ hn).elim
  | succ n =>
    have ht := Finset.sum_range_succ (fun j => Real.log ‖A j‖) (n+1)
    have hf := Finset.sum_range_succ (fun j => Real.log ‖A (j+1)‖) n
    rw [ht,hf] at h
    have Eq :
        Real.log ‖avalancheProduct A (n+1+1)‖ +
          (∑ k ∈ Finset.range n, Real.log ‖A (k+1)‖) -
          ∑ k ∈ Finset.range (n+1), Real.log ‖A (k+1)*A k‖ =
        Real.log ‖avalancheProduct A (n+1+1)‖ -
          ((∑ k ∈ Finset.range (n+1), Real.log ‖A k‖) + Real.log ‖A (n+1)‖) -
          ((∑ k ∈ Finset.range (n+1), Real.log ‖A (k+1)*A k‖) -
            ((∑ k ∈ Finset.range n, Real.log ‖A (k+1)‖) + Real.log ‖A (n+1)‖ +
              ∑ k ∈ Finset.range (n+1), Real.log ‖A k‖)) := by ring
    simpa only [Nat.add_sub_cancel,Eq] using h

#print axioms avalanche_short_chain

theorem avalancheProduct_eq_cocycle_blocks (A : JacobiCocycle) (ω : AddCircle PhasePeriod)
    (N m : ℕ) (φ : AddCircle PhasePeriod) :
    avalancheProduct (fun k => jacobiCocycleProduct A ω N (φ+(k*N) • ω)) m =
      jacobiCocycleProduct A ω (m*N) φ := by
  induction m with
  | zero => simp [avalancheProduct,jacobiCocycleProduct]
  | succ m ih =>
    rw [avalancheProduct,ih,Nat.succ_mul,jacobiCocycleProduct_add]

/-- Apply short-chain avalanche directly to blocks of an actual cocycle.
This is a pointwise estimate. Its hypotheses on the good phase set
still need the indicated large-deviation estimates. -/
theorem avalanche_short_cocycle_blocks (A : JacobiCocycle) (ω : AddCircle PhasePeriod)
    (N m : ℕ) (hm : 0 < m) (φ : AddCircle PhasePeriod) {μ : ℝ}
    (hμ : 16*((m : ℝ)+1) ≤ μ) (hdet : ∀ ψ, ‖(A ψ).det‖ = 1)
    (hlarge : ∀ k < m+1, μ ≤ ‖jacobiCocycleProduct A ω N (φ+(k*N) • ω)‖)
    (hpair : ∀ k < m, (Real.sqrt μ)⁻¹ ≤ ‖jacobiCocycleProduct A ω (N+N) (φ+(k*N) • ω)‖ /
      (‖jacobiCocycleProduct A ω N (φ+((k+1)*N) • ω)‖ * ‖jacobiCocycleProduct A ω N (φ+(k*N) • ω)‖)) :
    |Real.log ‖jacobiCocycleProduct A ω ((m+1)*N) φ‖ +
        (∑ k ∈ Finset.range (m-1), Real.log ‖jacobiCocycleProduct A ω N (φ+((k+1)*N) • ω)‖) -
        ∑ k ∈ Finset.range m, Real.log ‖jacobiCocycleProduct A ω (N+N) (φ+(k*N) • ω)‖| ≤
      22*((m : ℝ)+1)/μ := by
  let B (k : ℕ) := jacobiCocycleProduct A ω N (φ+(k*N) • ω)
  have hd (k : ℕ) : ‖(B k).det‖ = 1 := by
    simp only [B,jacobiCocycleProduct_det,norm_prod,hdet,Finset.prod_const_one]
  have hb (k : ℕ) : B (k+1) * B k = jacobiCocycleProduct A ω (N+N) (φ+(k*N) • ω) := by
    rw [jacobiCocycleProduct_add]
    simp only [B,Nat.add_mul,one_mul,add_nsmul,add_assoc]
  have hh := avalanche_short_chain B hd m hm hμ hlarge (fun k hk => by rw [hb]; exact hpair k hk)
  simp only [hb,B] at hh
  rw [avalancheProduct_eq_cocycle_blocks] at hh
  exact hh

#print axioms avalanche_short_cocycle_blocks
end ExtendedHarper
