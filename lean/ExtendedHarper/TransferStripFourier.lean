import ExtendedHarper.StripAnalyticEnergy
import ExtendedHarper.TransferHilbertEnergy
import ExtendedHarper.ShiftedLyapunovConvexity
import ExtendedHarper.TransferParameterContinuity

/-! A smooth subharmonic representative of the finite-scale,
determinant-normalized growth in the noncut strip. It differs from the
operator log norm by a controlled O(1/n) term. -/

noncomputable section
namespace ExtendedHarper
open Set MeasureTheory Topology
open scoped Matrix Matrix.Norms.L2Operator
set_option maxHeartbeats 1000000

def determinantNormalizedLog (A : TransferMatrix) (n : ℕ) : ℝ :=
  (Real.log ‖A‖-Real.log ‖A.det‖/2) / n

def determinantNormalizedHilbertLog (A : TransferMatrix) (n : ℕ) : ℝ :=
  (Real.log ‖transferHilbert A‖-Real.log ‖A.det‖/2) / n

theorem determinantNormalizedHilbert_error {A : TransferMatrix} (hA : A ≠ 0) {n : ℕ}
    (hn : 0 < n) :
    |determinantNormalizedHilbertLog A n-determinantNormalizedLog A n| ≤ Real.log 4/n := by
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  unfold determinantNormalizedHilbertLog determinantNormalizedLog
  rw [← sub_div,abs_div,abs_of_pos hnR]
  exact div_le_div_of_nonneg_right (by simpa only [sub_sub_sub_cancel_right]
    using transferHilbert_log_norm_error hA) hnR.le

private theorem hilbertLog_eq_sq {A : TransferMatrix} (n : ℕ) :
    determinantNormalizedHilbertLog A n =
      (1/(2*(n : ℝ)))*Real.log (‖transferHilbert A‖^2) +
        (-1/(4*(n : ℝ)))*Real.log (‖A.det‖^2) := by
  unfold determinantNormalizedHilbertLog
  simp only [Real.log_pow,Nat.cast_ofNat]
  by_cases hn : (n : ℝ) = 0
  · simp [hn]
  · field_simp
    <;> ring

private theorem complexTransferProduct_det_ne_zero
    {C D x y s α : ℝ} {z : ℂ} {S : Set ℝ}
    (h : ∀ t : ℂ, t.im ∈ S → (undividedJacobiTransfer C D x y s α z t).det ≠ 0)
    (n : ℕ) (t : ℂ) (ht : t.im ∈ S) :
    (complexTransferProduct C D x y s α z n t).det ≠ 0 := by
  induction n with
  | zero => simp [complexTransferProduct]
  | succ n ih =>
    rw [complexTransferProduct, Matrix.det_mul]
    exact mul_ne_zero (h _ (by simpa using ht)) ih

theorem undivided_noncut_of_imaginary {C : ℝ} (hC : 0 < C) (D x y s : ℝ) :
    ∃ δ > 0, ∀ (α : ℝ) (z t : ℂ), 0 < |t.im| → |t.im| < δ →
      (undividedJacobiTransfer C D x y s α z t).det ≠ 0 := by
  obtain ⟨δ,hδ,h⟩ := transfer_det_ne_zero_punctured_strip_uniform hC D x y s
  refine ⟨δ,hδ,?_⟩
  intro α z t ha hb
  have ht : ((t.re : ℝ) : ℂ)+((t.im : ℝ) : ℂ)*Complex.I = t := by
    apply Complex.ext <;> simp
  rw [← ht]
  exact h α z t.re t.im ha hb

private theorem complexTransferProduct_norm_det_bounds
    {C D x y s α K : ℝ} {z : ℂ} {S : Set ℝ} (hK : 1 ≤ K)
    (hA : ∀ t : ℂ, t.im ∈ S →
      ‖undividedJacobiTransfer C D x y s α z t‖ ≤ K ∧
        K⁻¹ ≤ ‖(undividedJacobiTransfer C D x y s α z t).det‖)
    (n : ℕ) (t : ℂ) (ht : t.im ∈ S) :
    ‖complexTransferProduct C D x y s α z n t‖ ≤ K^n ∧
      (K⁻¹)^n ≤ ‖(complexTransferProduct C D x y s α z n t).det‖ := by
  induction n with
  | zero => simp [complexTransferProduct]
  | succ n ih =>
    obtain ⟨h₁,h₂⟩ := hA (t + ((2*Real.pi*α*(n : ℝ) : ℝ) : ℂ)) (by simpa using ht)
    rw [complexTransferProduct, Matrix.det_mul]
    constructor
    · rw [pow_succ']
      exact (norm_mul_le _ _).trans (mul_le_mul h₁ ih.1 (norm_nonneg _) (zero_le_one.trans hK))
    · rw [norm_mul,pow_succ']
      exact mul_le_mul h₂ ih.2 (pow_nonneg (inv_nonneg.mpr (zero_le_one.trans hK)) _) (norm_nonneg _)

private theorem determinantNormalizedHilbert_bound {A : TransferMatrix} {K : ℝ}
    (hK : 1 ≤ K) {n : ℕ} (hn : 0 < n)
    (h₁ : ‖A‖ ≤ K^n) (h₂ : (K⁻¹)^n ≤ ‖A.det‖) :
    |determinantNormalizedHilbertLog A n| ≤ 2*Real.log K+Real.log 4+Real.log 2 := by
  have hKp : 0 < K := zero_lt_one.trans_le hK
  have hKl : 0 ≤ Real.log K := Real.log_nonneg hK
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 < ‖A.det‖ := (pow_pos (inv_pos.mpr hKp) _).trans_le h₂
  have hA : A ≠ 0 := fun h => by simp [h] at hd
  have hu : 0 < ‖A‖ := norm_pos_iff.mpr hA
  have hH : 0 < ‖transferHilbert A‖ := norm_pos_iff.mpr (fun hz =>
    hA (transferHilbert_injective (by simpa only [map_zero] using hz : transferHilbert A = transferHilbert 0)))
  have hlog₁ := Real.log_le_log hu h₁
  have hlog₂ := Real.log_le_log (pow_pos (inv_pos.mpr hKp) n) h₂
  rw [Real.log_pow] at hlog₁
  rw [Real.log_pow,Real.log_inv] at hlog₂
  have hdet := matrix_two_log_det_le A (norm_pos_iff.mp hd)
  have hnorm := abs_le.mp (transferHilbert_log_norm_error hA)
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  let M := 2*Real.log K+Real.log 4+Real.log 2
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hnM := mul_le_mul_of_nonneg_right hn1 hM
  have ht : 0 ≤ ((n : ℝ) - 1)*Real.log K := mul_nonneg (sub_nonneg.mpr hn1) hKl
  have h₄ : 0 ≤ ((n : ℝ) - 1)*Real.log 4 := mul_nonneg (sub_nonneg.mpr hn1) h4
  have h₂' : 0 ≤ ((n : ℝ) - 1)*Real.log 2 := mul_nonneg (sub_nonneg.mpr hn1) h2
  change |determinantNormalizedHilbertLog A n| ≤ M
  rw [abs_le,determinantNormalizedHilbertLog,le_div_iff₀ hn',div_le_iff₀ hn']
  dsimp only [M]
  constructor <;> nlinarith only [hlog₁,hlog₂,hdet,hnorm.1,hnorm.2,h4,h2,hKl,ht,h₄,h₂']

#print axioms determinantNormalizedHilbert_error

theorem uniform_single_transfer_bounds
    (C D x y s : ℝ) {K : Set (ℝ × ℂ)} (hK : IsCompact K) {J : Set ℝ} (hJ : IsCompact J)
    (hn : ∀ p ∈ K, ∀ t : ℂ, t.im ∈ J → (undividedJacobiTransfer C D x y s p.1 p.2 t).det ≠ 0) :
    ∃ B ≥ 1, ∀ p ∈ K, ∀ t : ℂ, t.im ∈ J →
      ‖undividedJacobiTransfer C D x y s p.1 p.2 t‖ ≤ B ∧
        B⁻¹ ≤ ‖(undividedJacobiTransfer C D x y s p.1 p.2 t).det‖ := by
  let T := PhasePeriod
  let W := K ×ˢ (Icc (0 : ℝ) T ×ˢ J)
  let mk (t : ℝ × ℝ) : ℂ := (t.1 : ℂ)+(t.2 : ℂ)*Complex.I
  let A (p : (ℝ × ℂ) × ℝ × ℝ) := undividedJacobiTransfer C D x y s p.1.1 p.1.2 (mk p.2)
  have hW : IsCompact W := hK.prod (isCompact_Icc.prod hJ)
  have hmk : Continuous mk := by unfold mk; fun_prop
  have hA : Continuous A := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact (continuous_undividedTransfer_entry C D x y s i j).comp
      (continuous_fst.prodMk (hmk.comp continuous_snd))
  have he (i j : Fin 2) : Continuous (fun p => A p i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp hA)
  have hdet : Continuous (fun p => ‖(A p).det‖) := by
    simp only [Matrix.det_fin_two]
    exact (((he 0 0).mul (he 1 1)).sub ((he 0 1).mul (he 1 0))).norm
  have him (t : ℝ × ℝ) : (mk t).im = t.2 := by simp [mk,Complex.mul_im]
  have hni (p : (ℝ × ℂ) × ℝ × ℝ) (hp : p ∈ W) : ‖(A p).det‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (hn p.1 hp.1 (mk p.2) (by rw [him]; exact hp.2.2))
  have hmax : ContinuousOn (fun v => max ‖A v‖ ‖(A v).det‖⁻¹) W :=
    (hA.norm.continuousOn.sup (hdet.continuousOn.inv₀ hni))
  obtain ⟨b,hb⟩ := hW.bddAbove_image hmax
  let B := max 1 b
  have hB : 1 ≤ B := le_max_left _ _
  refine ⟨B,hB,?_⟩
  intro p hp t ht
  let F (u : ℝ) := undividedJacobiTransfer C D x y s p.1 p.2 ((u : ℂ)+(t.im : ℂ)*Complex.I)
  have hpF : Function.Periodic F T := undividedShift_periodic C D x y s p.1 t.im p.2
  obtain ⟨u,hu,hfun⟩ := hpF.exists_mem_Ico₀ phasePeriod_pos.out t.re
  have hmkt : mk (t.re,t.im) = t := by
    apply Complex.ext <;> simp [mk]
  have hrepr : A (p,u,t.im) = undividedJacobiTransfer C D x y s p.1 p.2 t := by
    have he : F t.re = undividedJacobiTransfer C D x y s p.1 p.2 t := by
      change undividedJacobiTransfer C D x y s p.1 p.2 (mk (t.re,t.im)) = _
      rw [hmkt]
    exact hfun.symm.trans he
  have hWmem : (p,u,t.im) ∈ W := ⟨hp, Ico_subset_Icc_self hu,ht⟩
  have hbound := (hb (mem_image_of_mem (fun v => max ‖A v‖ ‖(A v).det‖⁻¹) hWmem)).trans
    (le_max_right 1 b)
  rw [hrepr] at hbound
  have hd : 0 < ‖(undividedJacobiTransfer C D x y s p.1 p.2 t).det‖ :=
    norm_pos_iff.mpr (hn p hp t ht)
  exact ⟨(le_max_left _ _).trans hbound, inv_le_of_inv_le₀ hd ((le_max_right _ _).trans hbound)⟩

/-- The Fourier bound holds uniformly for all positive product lengths
and for flux and energy in any fixed compact set. -/
theorem shifted_transfer_hilbert_fourier_bound {C : ℝ} (hC : 0 < C) (D x y s : ℝ) :
    ∃ δ > 0, ∀ γ : ℝ, 0 < |γ| → |γ| < δ → ∀ {K : Set (ℝ × ℂ)}, IsCompact K →
      ∃ R > 0, ∀ p ∈ K, ∀ N : ℕ, 0 < N → ∀ m : ℤ, m ≠ 0 →
        ‖fourierCoeffOn Real.two_pi_pos (fun t =>
          (determinantNormalizedHilbertLog (complexTransferProduct C D x y s p.1 p.2 N
            ((t : ℂ)+(γ : ℂ)*Complex.I)) N : ℂ)) m‖ ≤ R/(m.natAbs : ℝ) := by
  obtain ⟨δ,hδ,hcut⟩ := undivided_noncut_of_imaginary hC D x y s
  refine ⟨δ,hδ,?_⟩
  intro γ hγ hγδ K hK
  let d := min |γ| (δ-|γ|) / 4
  have hd : 0 < d := div_pos (lt_min hγ (sub_pos.mpr hγδ)) (by norm_num)
  let S := Ioo (-3*d) (3*d)
  let J := Icc (γ-2*d) (γ+2*d)
  have hS : IsOpen S := isOpen_Ioo
  have hsub : Icc (-2*d) (2*d) ⊆ S := fun t ht =>
    ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have h4a : 4*d ≤ |γ| := by dsimp [d]; linarith [min_le_left |γ| (δ-|γ|)]
  have h4b : 4*d ≤ δ-|γ| := by dsimp [d]; linarith [min_le_right |γ| (δ-|γ|)]
  have hcut' (p : ℝ × ℂ) (t : ℂ) (ht : t.im-γ ∈ S) :
      (undividedJacobiTransfer C D x y s p.1 p.2 t).det ≠ 0 := by
    have hh : -(3*d) < t.im-γ ∧ t.im-γ < 3*d := by
      exact ⟨by linarith [ht.1],ht.2⟩
    have hab : |t.im-γ| < 3*d := abs_lt.mpr hh
    have hup := abs_sub_abs_le_abs_sub t.im γ
    have hlo := abs_sub_abs_le_abs_sub γ t.im
    rw [abs_sub_comm γ t.im] at hlo
    exact hcut p.1 p.2 t (by linarith) (by linarith)
  have hJ' (t : ℝ) (ht : t ∈ J) : t-γ ∈ Icc (-2*d) (2*d) :=
    ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hJ'' (t : ℝ) (ht : t-γ ∈ Icc (-2*d) (2*d)) : t ∈ J :=
    ⟨by linarith [ht.1],by linarith [ht.2]⟩
  obtain ⟨B,hB,hb⟩ := uniform_single_transfer_bounds C D x y s hK (isCompact_Icc (a := γ-2*d) (b := γ+2*d))
    (fun p _ t ht => hcut' p t (hsub (hJ' t.im ht)))
  let M := 2*Real.log B+Real.log 4+Real.log 2
  have hM : 0 < M := by
    dsimp [M]
    linarith [Real.log_nonneg hB,Real.log_pos (by norm_num : (1 : ℝ) < 4),
      Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  refine ⟨6*M/d,div_pos (by positivity) hd,?_⟩
  intro p hp N hN m hm
  let A := complexTransferProduct C D x y s p.1 p.2 N
  let F (t : ℂ) := transferHilbert (A t)
  let G (t : ℂ) := (A t).det
  have hA : AnalyticOnNhd ℂ A univ := complexTransferProduct_entire C D x y s p.1 p.2 N
  have hF : AnalyticOnNhd ℂ F univ := fun t ht => (transferHilbert.analyticAt _).comp (hA t ht)
  have hG : AnalyticOnNhd ℂ G univ := by
    have he (i j : Fin 2) (t : ℂ) (ht : t ∈ (univ : Set ℂ)) : AnalyticAt ℂ (fun w => A w i j) t := by
      let l : TransferMatrix →ₗ[ℂ] ℂ := {
        toFun := fun B => B i j
        map_add' := by intros; rfl
        map_smul' := by intros; rfl
      }
      let L : TransferMatrix →L[ℂ] ℂ := ⟨l,l.continuous_of_finiteDimensional⟩
      exact (L.analyticAt _).comp (hA t ht)
    intro t ht
    have heq : G = ((fun w => A w 0 0) * (fun w => A w 1 1)) -
        ((fun w => A w 0 1) * (fun w => A w 1 0)) := by
      funext w
      simp only [G,Matrix.det_fin_two,Pi.mul_apply,Pi.sub_apply]
    rw [heq]
    exact ((he 0 0 t ht).mul (he 1 1 t ht)).sub ((he 0 1 t ht).mul (he 1 0 t ht))
  have hAp := complexTransferProduct_periodic C D x y s p.1 p.2 N
  have hFp (t : ℂ) : F (t+((2*Real.pi : ℝ) : ℂ)) = F t := congrArg transferHilbert (hAp t)
  have hGp (t : ℂ) : G (t+((2*Real.pi : ℝ) : ℂ)) = G t := congrArg Matrix.det (hAp t)
  have hGn (t : ℂ) (ht : t.im-γ ∈ S) : G t ≠ 0 :=
    complexTransferProduct_det_ne_zero (S := {r | r-γ ∈ S}) (fun t ht => hcut' p t ht) N t ht
  have hFn (t : ℂ) (ht : t.im-γ ∈ S) : F t ≠ 0 := by
    intro hz
    apply hGn t ht
    have hAz : A t = 0 := transferHilbert_injective (by simpa only [map_zero] using hz : F t = transferHilbert 0)
    simp [G,hAz]
  have hFnB (t : ℂ) (ht : t.im-γ ∈ Icc (-2*d) (2*d)) :
      |determinantNormalizedHilbertLog (A t) N| ≤ M := by
    obtain ⟨h₁,h₂⟩ := complexTransferProduct_norm_det_bounds hB (hb p hp) N t (hJ'' t.im ht)
    exact determinantNormalizedHilbert_bound hB hN h₁ h₂
  have hh := entire_normalized_log_energy_fourier (γ := γ) (α := 1/(2*(N : ℝ)))
    (β := -1/(4*(N : ℝ))) hd (by positivity) hS hsub hF hG hFp hGp hFn hGn
    (fun t ht => by
      change |(1/(2*(N : ℝ)))*Real.log (‖transferHilbert (A t)‖^2) +
        (-1/(4*(N : ℝ)))*Real.log (‖(A t).det‖^2)| ≤ M
      rw [← hilbertLog_eq_sq]
      exact hFnB t ht) m hm
  have he : (6*M/d)/(m.natAbs : ℝ) = 6*M/((m.natAbs : ℝ)*d) := by ring
  rw [he]
  simpa only [F,G,← hilbertLog_eq_sq,A] using hh

#print axioms shifted_transfer_hilbert_fourier_bound
end ExtendedHarper
