import ExtendedHarper.TrialForce
import ExtendedHarper.ResponseWaveBasis

/-! The bilateral shift estimate in the trial-energy lemma (Lemma 3.2). The norm is the
Hilbert norm on consecutive-site states. -/

noncomputable section
namespace ExtendedHarper
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate
set_option maxHeartbeats 1200000

local notation "V₂" => EuclideanSpace ℂ (Fin 2)
local notation "S₂" => lp (fun _ : ℤ => V₂) 2
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℂ

private theorem trialTwo : (2 : ENNReal).toReal = 2 := by norm_num

private theorem trial_mem_iff {F : Type*} [NormedAddCommGroup F] (f : ℤ → F) :
    Memℓp f 2 ↔ Summable (fun j => ‖f j‖^2) := by
  simpa only [trialTwo,Real.rpow_two] using
    (memℓp_gen_iff (f := f) (by rw [trialTwo]; norm_num : 0 < (2 : ENNReal).toReal))

private theorem trial_norm_sq {F : Type*} [NormedAddCommGroup F]
    (f : lp (fun _ : ℤ => F) 2) :
    ‖f‖^2 = ∑' j, ‖f j‖^2 := by
  simpa only [trialTwo,Real.rpow_two] using
    lp.norm_rpow_eq_tsum (by rw [trialTwo]; norm_num : 0 < (2 : ENNReal).toReal) f

private theorem trial_mem_dom {F G : Type*} [NormedAddCommGroup F] [NormedAddCommGroup G]
    (x : lp (fun _ : ℤ => F) 2) (y : ℤ → G) (K : ℝ) (hK : 0 ≤ K)
    (hy : ∀ j, ‖y j‖ ≤ K*‖x j‖) : Memℓp y 2 := by
  apply (trial_mem_iff y).mpr
  have hx := (trial_mem_iff (⇑x)).mp (lp.memℓp x)
  apply Summable.of_nonneg_of_le (fun _ => by positivity) ?_ (hx.mul_left (K^2))
  intro j
  simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg (y j)) (hy j) 2

private theorem trial_norm_dom {F G : Type*} [NormedAddCommGroup F] [NormedAddCommGroup G]
    [NormedSpace ℂ F] (x : lp (fun _ : ℤ => F) 2) (y : lp (fun _ : ℤ => G) 2)
    (K : ℝ) (hK : 0 ≤ K) (hy : ∀ j, ‖y j‖ ≤ K*‖x j‖) : ‖y‖ ≤ K*‖x‖ := by
  have h : ‖y‖ ≤ ‖(K : ℂ) • x‖ := by
    apply lp.norm_mono (by norm_num : (2 : ENNReal) ≠ 0)
    intro j
    simpa only [lp.coeFn_smul,Pi.smul_apply,norm_smul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg hK] using hy j
  simpa only [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hK] using h

private def trialVector (x y : ℂ) : V₂ := WithLp.toLp 2 ![x,y]

@[simp] private theorem trialVector_zero (x y : ℂ) : trialVector x y 0 = x := rfl
@[simp] private theorem trialVector_one (x y : ℂ) : trialVector x y 1 = y := rfl

private theorem trialVector_norm_sq (x y : ℂ) : ‖trialVector x y‖^2 = ‖x‖^2+‖y‖^2 := by
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,trialVector_zero,trialVector_one]

private def trialPair (x y : Row) : S₂ :=
  ⟨fun j => trialVector (x j) (y j), by
    apply (trial_mem_iff _).mpr
    simp_rw [trialVector_norm_sq]
    exact ((trial_mem_iff (⇑x)).mp (lp.memℓp x)).add ((trial_mem_iff (⇑y)).mp (lp.memℓp y))⟩

private def trialCoord (x : S₂) (i : Fin 2) : Row :=
  ⟨fun j => x j i,
    trial_mem_dom x _ 1 zero_le_one (by intro j; simpa using PiLp.norm_apply_le (x j) i)⟩

private theorem trialPair_norm_sq (x y : Row) : ‖trialPair x y‖^2 = ‖x‖^2+‖y‖^2 := by
  rw [trial_norm_sq,trial_norm_sq x,trial_norm_sq y]
  change (∑' j, ‖trialVector (x j) (y j)‖^2) = _
  simp_rw [trialVector_norm_sq]
  exact ((trial_mem_iff (⇑x)).mp (lp.memℓp x)).tsum_add ((trial_mem_iff (⇑y)).mp (lp.memℓp y))

private theorem trialCoord_eta (x : S₂) : trialPair (trialCoord x 0) (trialCoord x 1) = x := by
  apply lp.ext
  funext j
  apply PiLp.ext
  intro i
  fin_cases i <;> rfl

private def trialShift (x : Row) (k : ℤ) : Row :=
  ⟨fun j => x (j+k), (trial_mem_iff _).mpr <|
    (Equiv.addRight k).summable_iff.mpr ((trial_mem_iff (⇑x)).mp (lp.memℓp x))⟩

private theorem trialShift_norm (x : Row) (k : ℤ) : ‖trialShift x k‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [trial_norm_sq,trial_norm_sq x]
  exact (Equiv.addRight k).tsum_eq (fun j => ‖x j‖^2)

private theorem trialScalar_lower (lam : ℂ) (x : Row) :
    |1-‖lam‖| *‖x‖ ≤ ‖trialShift x 1 - lam • x‖ := by
  have h := abs_norm_sub_norm_le (trialShift x 1) (lam • x)
  rw [trialShift_norm,norm_smul,show ‖x‖ - ‖lam‖*‖x‖ = (1-‖lam‖)*‖x‖ by ring,
    abs_mul,abs_of_nonneg (norm_nonneg x)] at h
  exact h

private def trialDiagError (lam κ : ℂ) (x : S₂) : S₂ :=
  trialPair (trialShift (trialCoord x 0) 1 - lam • trialCoord x 0)
    (trialShift (trialCoord x 1) 1 - κ • trialCoord x 1)

private theorem trialDiag_lower (lam κ : ℂ) (a : ℝ) (ha : 0 ≤ a)
    (hlam : a ≤ |1-‖lam‖|) (hκ : a ≤ |1-‖κ‖|) (x : S₂) :
    a*‖x‖ ≤ ‖trialDiagError lam κ x‖ := by
  have hx : ‖x‖^2 = ‖trialCoord x 0‖^2+‖trialCoord x 1‖^2 := by
    rw [← trialPair_norm_sq,trialCoord_eta]
  have h₀ := (mul_le_mul_of_nonneg_right hlam (norm_nonneg (trialCoord x 0))).trans
    (trialScalar_lower lam (trialCoord x 0))
  have h₁ := (mul_le_mul_of_nonneg_right hκ (norm_nonneg (trialCoord x 1))).trans
    (trialScalar_lower κ (trialCoord x 1))
  apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
  rw [trialDiagError,trialPair_norm_sq,mul_pow,hx,mul_add,← mul_pow,← mul_pow]
  exact add_le_add (pow_le_pow_left₀ (by positivity) h₀ 2) (pow_le_pow_left₀ (by positivity) h₁ 2)

private def trialMat (B : ℤ → M₂) (K : ℝ) (hK : 0 ≤ K) (hB : ∀ j, ‖B j‖ ≤ K)
    (x : S₂) : S₂ :=
  ⟨fun j => (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) (B j) (x j),
    trial_mem_dom x _ K hK (fun j =>
      (((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) (B j)).le_opNorm (x j)).trans
        (mul_le_mul_of_nonneg_right (hB j) (norm_nonneg _)))⟩

private theorem trialMat_norm (B : ℤ → M₂) (K : ℝ) (hK : 0 ≤ K) (hB : ∀ j, ‖B j‖ ≤ K)
    (x : S₂) : ‖trialMat B K hK hB x‖ ≤ K*‖x‖ :=
  trial_norm_dom x _ K hK (fun j =>
    (((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) (B j)).le_opNorm (x j)).trans
      (mul_le_mul_of_nonneg_right (hB j) (norm_nonneg _)))

/-- Shift lower bound translated through a bounded changing basis.
The two diagonal multipliers are allowed to have arbitrary phases. -/
theorem rowTransferTrial_spectral_margin (J : RowOperator) (hJ : IsSelfAdjoint J)
    (β : ℤ → ℂ) (V : ℤ → ℝ) (E b M M' a η : ℝ) (lam κ : ℂ)
    (P Q R : ℤ → M₂)
    (hb : 0 < b) (hM : 0 < M) (hM' : 0 < M') (hη : 0 ≤ η) (ha : η < a)
    (hlam : a ≤ |1-‖lam‖|) (hκ : a ≤ |1-‖κ‖|)
    (hβ : ∀ j, b ≤ ‖β j‖)
    (hrow : ∀ (f : Row) j, J f j = conj (β (j-1))*f (j-1) + (V j : ℂ)*f j + β j*f (j+1))
    (hP : ∀ j, ‖P j‖ ≤ M) (hQ : ∀ j, ‖Q j‖ ≤ M')
    (hPQ : ∀ j, P j * Q j = 1)
    (hQP : ∀ j, Q j * P j = 1)
    (hR : ∀ j, ‖R j‖ ≤ η)
    (hstep : ∀ j, dividedJacobiStep (β j) (β (j-1)) (V j) (E : ℂ) * P j =
      P (j+1) * (!![lam,0;0,κ]+R j)) :
    ∀ e ∈ spectrum ℝ J, (a-η)*b/(M*M') ≤ |E-e| := by
  apply rowDistance_of_force_lower_bound J hJ E
  intro f
  let F := (algebraMap ℂ RowOperator (E : ℂ)-J) f
  let x := trialPair f (trialShift f (-1))
  let u := trialMat Q M' hM'.le hQ x
  let w := weightedRowShift 0 (fun j => (β j)⁻¹) b⁻¹ (inv_nonneg.mpr hb.le)
    (fun j => by rw [norm_inv]; exact inv_anti₀ hb (hβ j)) F
  let g := trialPair w 0
  have hw : ‖w‖ ≤ b⁻¹*‖F‖ := by
    unfold w
    apply trial_norm_dom F _ _ (by positivity)
    intro j
    rw [weightedRowShift_apply,add_zero,norm_mul,norm_inv]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hb (hβ j)) (norm_nonneg _)
  have hg : ‖g‖ = ‖w‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [trialPair_norm_sq,norm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0),add_zero]
  have hxf : ‖f‖ ≤ ‖x‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [trialPair_norm_sq]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hPu (j : ℤ) : (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) (P j) (u j) = x j := by
    change (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) (P j) ((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) (Q j) (x j)) = x j
    rw [← mul_apply_eq_comp,← map_mul,hPQ,map_one,one_apply_eq_self]
  have hxu : ‖x‖ ≤ M*‖u‖ := by
    apply trial_norm_dom u x M hM.le
    intro j
    rw [← hPu j]
    exact (((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) (P j)).le_opNorm (u j)).trans
      (mul_le_mul_of_nonneg_right (hP j) (norm_nonneg _))
  let D : M₂ := !![lam,0;0,κ]
  have hraw (j : ℤ) : x (j+1) =
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) (dividedJacobiStep (β j) (β (j-1)) (V j) (E : ℂ)) (x j) - g j := by
    have hβj : β j ≠ 0 := norm_pos_iff.mp (hb.trans_le (hβ j))
    change trialVector (f (j+1)) (f (j+1+ -1)) =
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) (dividedJacobiStep (β j) (β (j-1)) (V j) (E : ℂ))
        (trialVector (f j) (f (j+ -1))) - trialVector (w j) 0
    unfold trialVector
    rw [Matrix.toEuclideanCLM_toLp]
    apply PiLp.ext
    intro i
    fin_cases i
    · have hcoef : (((E : ℝ) • (1 : RowOperator)) f) j = (E : ℂ)*f j := by
        rw [smul_apply,one_apply_eq_self]
        rfl
      simp [dividedJacobiStep,w,F,Algebra.algebraMap_eq_smul_one,hrow,
        sub_eq_add_neg,hcoef]
      field_simp [hβj]
      linear_combination (norm := ring_nf <;> simp) hcoef <;> exact sub_eq_zero.mpr hcoef
    · simp [dividedJacobiStep,Matrix.mulVec,dotProduct,Fin.sum_univ_two,hβj]
  let er := trialMat R η hη hR u
  let eg := trialMat (fun j => Q (j+1)) M' hM'.le (fun j => hQ (j+1)) g
  have hdiff : trialDiagError lam κ u = er-eg := by
    apply lp.ext
    funext j
    let O := (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ))
    have hstep' : O (dividedJacobiStep (β j) (β (j-1)) (V j) E) (O (P j) (u j)) =
        O (P (j+1)) (O (D+R j) (u j)) := by
      rw [← mul_apply_eq_comp,← mul_apply_eq_comp,← map_mul,← map_mul,hstep]
    have hu : u (j+1) = O (D+R j) (u j) - O (Q (j+1)) (g j) := by
      change O (Q (j+1)) (x (j+1)) = _
      rw [hraw,map_sub,← hPu j]
      change O (Q (j+1)) (O (dividedJacobiStep (β j) (β (j-1)) (V j) E)
        (O (P j) (u j))) - _ = _
      rw [hstep',← mul_apply_eq_comp,← map_mul,hQP,map_one,one_apply_eq_self]
    have hh : (trialDiagError lam κ u) j = u (j+1)-O D (u j) := by
      change trialVector (u (j+1) 0-lam*u j 0) (u (j+1) 1-κ*u j 1) = _
      apply PiLp.ext
      intro i
      fin_cases i <;> simp [O,D,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
    change (trialDiagError lam κ u) j = O (R j) (u j) - O (Q (j+1)) (g j)
    rw [hh,hu,map_add,add_apply]
    abel
  have hbelow := trialDiag_lower lam κ a (hη.trans ha.le) hlam hκ u
  rw [hdiff] at hbelow
  have htop : ‖er-eg‖ ≤ η*‖u‖+M'*(b⁻¹*‖F‖) := by
    apply (norm_sub_le _ _).trans
    exact add_le_add (trialMat_norm R η hη hR u)
      ((trialMat_norm (fun j => Q (j+1)) M' hM'.le (fun j => hQ (j+1)) g).trans
        (mul_le_mul_of_nonneg_left (hg ▸ hw) hM'.le))
  have hU : (a-η)*‖u‖ ≤ M'*(b⁻¹*‖F‖) := by
    rw [sub_mul]
    linarith [hbelow.trans htop]
  have hF : (a-η)*‖f‖ ≤ M*(M'*(b⁻¹*‖F‖)) := by
    calc
      _ ≤ (a-η)*(M*‖u‖) := mul_le_mul_of_nonneg_left (hxf.trans hxu) (sub_nonneg.mpr ha.le)
      _ = M*((a-η)*‖u‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hU hM.le
  change ((a-η)*b/(M*M'))*‖f‖ ≤ ‖F‖
  rw [div_mul_eq_mul_div,div_le_iff₀ (mul_pos hM hM')]
  have h := mul_le_mul_of_nonneg_right hF hb.le
  convert h using 1
  · ring
  · field_simp [hb.ne'] <;> ring

end ExtendedHarper
