import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import ExtendedHarper.ResponseComplexSchur

/-! Joint finite-block regularity in real hopping and complex energy/offset.
The parameter norm is the max norm of the three coordinates. -/

noncomputable section
namespace ExtendedHarper
open Filter Topology Set
open scoped Matrix Matrix.Norms.Operator BigOperators ComplexConjugate NNReal

abbrev ComplexResponseParameters := ℝ × (ℂ × ℂ)

section Joint

local notation "Params" => ComplexResponseParameters

private theorem response_params_hopping (p : Params) :
    AnalyticAt ℝ (fun q : Params => (q.1 : ℂ)) p :=
  (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ (ℂ × ℂ))).analyticAt p

private theorem response_params_energy (p : Params) :
    AnalyticAt ℝ (fun q : Params => q.2.1) p :=
  ((ContinuousLinearMap.fst ℝ ℂ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ (ℂ × ℂ))).analyticAt p

private theorem response_params_offset (p : Params) :
    AnalyticAt ℝ (fun q : Params => q.2.2) p :=
  ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ (ℂ × ℂ))).analyticAt p

private theorem response_params_exp (p : Params) (q₀ : ℝ) :
    AnalyticAt ℝ (fun q : Params => Complex.exp ((q.2.2+(q₀ : ℂ))*Complex.I)) p :=
  ((analyticAt_cexp (z := (p.2.2+(q₀ : ℂ))*Complex.I)).restrictScalars (𝕜 := ℝ)).comp
    (f := fun q : Params => (q.2.2+(q₀ : ℂ))*Complex.I)
    ((response_params_offset p).add analyticAt_const |>.mul analyticAt_const)

theorem responseDispersion_joint_analytic (w C : ℝ) (R j : ℤ) (h : ℕ) (u v : ℂ)
    (p : Params) :
    AnalyticAt ℝ (fun q : Params => responseDispersion w C q.1 R h u v q.2.2 j) p := by
  have hc : AnalyticAt ℝ (fun q : Params => reflectedConstant C q.1 u v) p := by
    unfold reflectedConstant
    exact analyticAt_const.add
      ((((response_params_hopping p).pow 2).mul analyticAt_const).mul
        analyticAt_const).div_const
  have hcc := (Complex.conjCLE.toContinuousLinearMap.analyticAt _).comp hc
  have hk := response_params_exp p (harmonicMomentum w R h j)
  exact (hc.mul hk).add (hcc.mul (hk.inv (Complex.exp_ne_zero _)))

theorem responseBand_joint_analytic (w y : ℝ) (R : ℤ) (h : ℕ) (u v : ℂ)
    (i j : ℤ) (p : Params) :
    AnalyticAt ℝ (fun q : Params => complexGuardBand w y R h u v q.2.2 i j) p := by
  exact ((responseBand_analytic (analyticAt_id (𝕜 := ℂ) (z := p.2.2))
    w y R h u v i j).restrictScalars (𝕜 := ℝ)).comp
    (f := fun q : Params => q.2.2) (response_params_offset p)

private theorem response_joint_det {I : Type*} [Fintype I] [DecidableEq I]
    (A : Params → Matrix I I ℂ) (p : Params)
    (hA : ∀ i j, AnalyticAt ℝ (fun q => A q i j) p) :
    AnalyticAt ℝ (fun q => (A q).det) p := by
  simp only [Matrix.det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul
    (Finset.analyticAt_fun_prod _ fun i _ => hA (σ i) i)

private theorem response_joint_inverse {I : Type*} [Fintype I] [DecidableEq I]
    (A : Params → Matrix I I ℂ) (p : Params) (hu : IsUnit (A p))
    (hA : ∀ i j, AnalyticAt ℝ (fun q => A q i j) p) (i j : I) :
    AnalyticAt ℝ (fun q => (A q)⁻¹ i j) p := by
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv, Matrix.adjugate_apply]
  apply ((response_joint_det A p hA).inv
    (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hu))).mul
  apply response_joint_det
  intro a b
  by_cases he : a = j
  · subst a
    simp only [Matrix.updateRow_self]
    exact analyticAt_const
  · simp only [Matrix.updateRow_ne he]
    exact hA a b

private theorem response_joint_mul {I J K : Type*} [Fintype J]
    {A : Params → Matrix I J ℂ} {B : Params → Matrix J K ℂ} {p : Params}
    (hA : ∀ i j, AnalyticAt ℝ (fun q => A q i j) p)
    (hB : ∀ i j, AnalyticAt ℝ (fun q => B q i j) p) (i : I) (j : K) :
    AnalyticAt ℝ (fun q => (A q * B q) i j) p := by
  simp only [Matrix.mul_apply]
  exact Finset.analyticAt_fun_sum _ fun k _ => (hA i k).mul (hB k j)

private theorem response_joint_pow {I : Type*} [Fintype I] [DecidableEq I]
    {A : Params → Matrix I I ℂ} {p : Params}
    (hA : ∀ i j, AnalyticAt ℝ (fun q => A q i j) p) (n : ℕ) :
    ∀ i j, AnalyticAt ℝ (fun q => (A q ^ n) i j) p := by
  induction n with
  | zero => intro i j; simpa only [pow_zero] using
      (analyticAt_const : AnalyticAt ℝ (fun _ : Params => (1 : Matrix I I ℂ) i j) p)
  | succ n ih =>
      intro i j
      simpa only [pow_succ] using response_joint_mul ih hA i j

theorem complexSchurDetuning_joint_inverse (w C y : ℝ) (R : ℤ) (h : ℕ) (u v : ℂ)
    (p : Params) (hu : IsUnit (complexSchurDetuning w C y p.1 R h u v p.2.2 p.2.1))
    (i j : HarmonicInterior h) :
    AnalyticAt ℝ (fun q : Params =>
      (complexSchurDetuning w C y q.1 R h u v q.2.2 q.2.1)⁻¹ i j) p := by
  apply response_joint_inverse (fun q => complexSchurDetuning w C y q.1 R h u v q.2.2 q.2.1) p hu
  intro a b
  have hBand := (response_params_hopping p).mul
    (responseBand_joint_analytic w y R h u v a.val b.val p)
  simp only [complexSchurDetuning, Matrix.sub_apply, Matrix.of_apply,
    Matrix.scalar_apply, responseLaurentEntry]
  by_cases he : a = b
  · subst b
    simp only [Matrix.diagonal_apply_eq, ite_true]
    exact (response_params_energy p).sub
      ((responseDispersion_joint_analytic w C R a.val h u v p).add hBand)
  · have hz : a.val ≠ b.val := fun he' => he (Subtype.ext he')
    simp only [Matrix.diagonal_apply_ne _ he, ite_eq_right hz, zero_add]
    exact analyticAt_const.sub hBand

def responseDiagonalFactor (w C y s : ℝ) (R : ℤ) (h : ℕ) (u v t E : ℂ)
    (i : Fin 2) : ℂ :=
  (responseSchurOut w y R h u v t *
      (complexSchurDetuning w C y s R h u v t E)⁻¹ *
      responseSchurIn w y R h u v t) i i

theorem responseDiagonalFactor_joint_analytic (w C y : ℝ) (R : ℤ) (h : ℕ) (u v : ℂ)
    (p : Params) (hu : IsUnit (complexSchurDetuning w C y p.1 R h u v p.2.2 p.2.1))
    (i : Fin 2) :
    AnalyticAt ℝ (fun q : Params => responseDiagonalFactor w C y q.1 R h u v q.2.2 q.2.1 i) p := by
  have hOut (i : Fin 2) (j : HarmonicInterior h) : AnalyticAt ℝ
      (fun q : Params => responseSchurOut w y R h u v q.2.2 i j) p :=
    responseBand_joint_analytic w y R h u v _ _ p
  have hIn (i : HarmonicInterior h) (j : Fin 2) : AnalyticAt ℝ
      (fun q : Params => responseSchurIn w y R h u v q.2.2 i j) p :=
    responseBand_joint_analytic w y R h u v _ _ p
  exact response_joint_mul
    (response_joint_mul hOut (complexSchurDetuning_joint_inverse w C y R h u v p hu))
    hIn i i

theorem responseJoiningFactor_joint_analytic (w C y : ℝ) (R : ℤ) (n : ℕ) (u v : ℂ)
    (p : Params)
    (hn : ∀ i : HarmonicInterior (n+2),
      complexGuardFreeInverse w C p.1 R (n+2) u v p.2.2 p.2.1 i.val ≠ 0)
    (hsmall : ‖complexGuardQ w C p.1 y R (n+2) u v p.2.2 p.2.1‖ < 1)
    (i j : Fin 2) :
    AnalyticAt ℝ (fun q : Params => responseJoiningFactor w C y q.1 R n u v q.2.2 q.2.1 i j) p := by
  let h := n+2
  have hg (i : HarmonicInterior h) :
      AnalyticAt ℝ (fun q : Params =>
        complexGuardFreeInverse w C q.1 R h u v q.2.2 q.2.1 i.val) p := by
    have hn' := hn i
    change (p.2.1-responseDispersion w C p.1 R h u v p.2.2 i.val)⁻¹ ≠ 0 at hn'
    have hz : p.2.1-responseDispersion w C p.1 R h u v p.2.2 i.val ≠ 0 :=
      fun he => hn' (inv_eq_zero.mpr he)
    exact ((response_params_energy p).sub
      (responseDispersion_joint_analytic w C R i.val h u v p)).inv hz
  have hb (i j : ℤ) := responseBand_joint_analytic w y R h u v i j p
  have hQ (i j : HarmonicInterior h) : AnalyticAt ℝ
      (fun q : Params => complexGuardQ₀ w C q.1 y R h u v q.2.2 q.2.1 i j) p :=
    (hg i).mul (hb _ _)
  have hF (i : HarmonicInterior h) (j : Fin 2) : AnalyticAt ℝ
      (fun q : Params => complexGuardF₀ w C q.1 y R h u v q.2.2 q.2.1 i j) p :=
    (hg i).mul (hb _ _)
  have hOut (i : Fin 2) (j : HarmonicInterior h) : AnalyticAt ℝ
      (fun q : Params => responseSchurOut w y R h u v q.2.2 i j) p := hb _ _
  let A (q : Params) := 1-complexGuardQ w C q.1 y R h u v q.2.2 q.2.1
  have hAu : IsUnit (A p) := ⟨Units.oneSub _ hsmall, rfl⟩
  have hA (i j : HarmonicInterior h) : AnalyticAt ℝ (fun q : Params => A q i j) p := by
    simp only [A, Matrix.sub_apply, complexGuardQ]
    exact analyticAt_const.sub (((hg i).mul (response_params_hopping p)).mul (hb _ _))
  have hAi (i j : HarmonicInterior h) :
      AnalyticAt ℝ (fun q : Params => Ring.inverse (A q) i j) p := by
    simpa only [Matrix.nonsing_inv_eq_ringInverse] using response_joint_inverse A p hAu hA i j
  exact response_joint_mul hOut
    (response_joint_mul (response_joint_pow hQ n)
      (response_joint_mul hAi hF)) i j

/-- The interior reconstruction, divided by its exit-bond factor. -/
def guardLiftFactor (w C s y : ℝ) (R : ℤ) (h : ℕ) (u v t E : ℂ)
    (r : Fin 2 → ℂ) : HarmonicInterior h → ℂ :=
  ((Ring.inverse (1-complexGuardQ w C s y R h u v t E) *
    complexGuardF₀ w C s y R h u v t E) *ᵥ r)

theorem guard_lift_eq_factor (w C s y : ℝ) (R : ℤ) (h : ℕ) (u v t E : ℂ)
    (r : Fin 2 → ℂ) (i : HarmonicInterior h) :
    complexGuardLift w C s y R h u v t E r i =
      (s : ℂ)*guardLiftFactor w C s y R h u v t E r i := by
  have hF : complexGuardF w C s y R h u v t E =
      (s : ℂ) • complexGuardF₀ w C s y R h u v t E := by
    ext i j
    simp [complexGuardF,complexGuardF₀]
    ring
  simp only [complexGuardLift,guardLiftFactor,hF,Matrix.mul_smul,Matrix.smul_mulVec,
    Pi.smul_apply,smul_eq_mul]

/-- Analyticity of the guard reconstruction after factoring out the exit bond. -/
theorem guard_lift_factor_joint_analytic (w C y : ℝ) (R : ℤ) (h : ℕ) (u v : ℂ)
    (p : Params)
    (hn : ∀ i : HarmonicInterior h,
      complexGuardFreeInverse w C p.1 R h u v p.2.2 p.2.1 i.val ≠ 0)
    (hsmall : ‖complexGuardQ w C p.1 y R h u v p.2.2 p.2.1‖ < 1)
    (r : Fin 2 → ℂ) (i : HarmonicInterior h) :
    AnalyticAt ℝ (fun q : Params => guardLiftFactor w C q.1 y R h u v q.2.2 q.2.1 r i) p := by
  have hg (i : HarmonicInterior h) :
      AnalyticAt ℝ (fun q : Params =>
        complexGuardFreeInverse w C q.1 R h u v q.2.2 q.2.1 i.val) p := by
    have hn' := hn i
    change (p.2.1-responseDispersion w C p.1 R h u v p.2.2 i.val)⁻¹ ≠ 0 at hn'
    have hz : p.2.1-responseDispersion w C p.1 R h u v p.2.2 i.val ≠ 0 :=
      fun he => hn' (inv_eq_zero.mpr he)
    exact ((response_params_energy p).sub
      (responseDispersion_joint_analytic w C R i.val h u v p)).inv hz
  have hb (i j : ℤ) := responseBand_joint_analytic w y R h u v i j p
  let A (q : Params) := 1-complexGuardQ w C q.1 y R h u v q.2.2 q.2.1
  have hAu : IsUnit (A p) := ⟨Units.oneSub _ hsmall, rfl⟩
  have hA (i j : HarmonicInterior h) : AnalyticAt ℝ (fun q : Params => A q i j) p := by
    simp only [A, Matrix.sub_apply, complexGuardQ]
    exact analyticAt_const.sub (((hg i).mul (response_params_hopping p)).mul (hb _ _))
  have hAi (i j : HarmonicInterior h) :
      AnalyticAt ℝ (fun q : Params => Ring.inverse (A q) i j) p := by
    simpa only [Matrix.nonsing_inv_eq_ringInverse] using response_joint_inverse A p hAu hA i j
  have hF (i : HarmonicInterior h) (j : Fin 2) : AnalyticAt ℝ
      (fun q : Params => complexGuardF₀ w C q.1 y R h u v q.2.2 q.2.1 i j) p := by
    exact (hg i).mul (hb _ _)
  simp only [guardLiftFactor,Matrix.mulVec, dotProduct]
  exact Finset.analyticAt_fun_sum _ fun j _ =>
    (response_joint_mul hAi hF i j).mul analyticAt_const

end Joint

/-- Exact constant-bond dispersion at complex offset. -/
def complexCosineDispersion (c : ℂ) (k : ℝ) (z : ℂ) : ℂ :=
  c*Complex.exp (((k : ℂ)+z)*Complex.I) +
    conj c*Complex.exp (-(((k : ℂ)+z)*Complex.I))

/-- Complex Taylor estimate uniform about the real tuned offset.
It keeps the loss `|t₀| *‖ξ‖`, rather than the much larger `|t₀|²`
that would result from subtracting two separate estimates at zero. -/
theorem complexCosineDispersion_taylor (c : ℂ) (C k t₀ : ℝ) (ξ : ℂ)
    (hξ : ‖ξ‖ ≤ 1) :
    ‖complexCosineDispersion c k ((t₀ : ℂ)+ξ) -
      complexCosineDispersion c k (t₀ : ℂ) -
      (-(2*C*Real.sin k) : ℝ)*ξ‖ ≤
      2*‖c‖*‖ξ‖^2 + 2*(‖c-(C : ℂ)‖+|C| *|t₀|)*‖ξ‖ := by
  let p := Reflection.phase (k+t₀)
  let p₀ := Reflection.phase k
  let a := c*p
  let b := conj a
  let a₀ := (C : ℂ)*p₀
  let b₀ := conj a₀
  have hp₂ : conj p = p⁻¹ := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, show ‖p‖ = 1 from phase_norm _]
    simp
  have hp₀₂ : conj p₀ = p₀⁻¹ := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, show ‖p₀‖ = 1 from phase_norm _]
    simp
  have hphase : ‖p - p₀‖ ≤ |t₀| := by
    unfold p p₀
    rw [Reflection.phase_add]
    have hh : ‖Reflection.phase t₀-1‖ ≤ |t₀| := by
      simpa [Reflection.phase, mul_comm, Complex.norm_real, Real.norm_eq_abs] using
        (Real.norm_exp_I_mul_ofReal_sub_one_le (x := t₀))
    rw [show Reflection.phase k*Reflection.phase t₀-Reflection.phase k =
      Reflection.phase k*(Reflection.phase t₀-1) by ring, norm_mul, phase_norm, one_mul]
    exact hh
  have haa : ‖a-a₀‖ ≤ ‖c-(C : ℂ)‖+|C| *|t₀| := by
    rw [show a-a₀ = (c-(C : ℂ))*p + (C : ℂ)*(p-p₀) by dsimp [a,a₀]; ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, show ‖p‖ = 1 from phase_norm _, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hphase (abs_nonneg _)) _
  have hbb : ‖b-b₀‖ ≤ ‖c-(C : ℂ)‖+|C| *|t₀| := by
    simpa only [b, b₀, ← map_sub, Complex.norm_conj] using haa
  have hvelocity : (a₀-b₀)*Complex.I = ((-(2*C*Real.sin k) : ℝ) : ℂ) := by
    dsimp [a₀,b₀]
    rw [map_mul, Complex.conj_ofReal, hp₀₂, ← mul_sub,
      show p₀ - p₀⁻¹ = (2*(Real.sin k : ℂ))*Complex.I from Reflection.phase_sub_inverse _,
      mul_assoc, mul_assoc, ← pow_two Complex.I, Complex.I_sq]
    push_cast
    ring
  have hchange :
      complexCosineDispersion c k ((t₀ : ℂ)+ξ) -
        complexCosineDispersion c k (t₀ : ℂ) =
        a*(Complex.exp (ξ*Complex.I)-1)+b*(Complex.exp (-(ξ*Complex.I))-1) := by
    have harg : ((k : ℂ)+((t₀ : ℂ)+ξ))*Complex.I = ((k : ℂ)+(t₀ : ℂ))*Complex.I+ξ*Complex.I := by ring
    have hp' : Complex.exp (((k : ℂ)+(t₀ : ℂ))*Complex.I) = p := by
      unfold p Reflection.phase
      push_cast
      rfl
    unfold complexCosineDispersion
    rw [harg, neg_add, Complex.exp_add, Complex.exp_add, hp', Complex.exp_neg,
      hp', ← hp₂]
    unfold a b
    rw [map_mul]
    ring
  have hu : ‖Complex.exp (ξ*Complex.I)-1-ξ*Complex.I‖ ≤ ‖ξ‖^2 := by
    simpa only [norm_mul, Complex.norm_I, mul_one] using Complex.norm_exp_sub_one_sub_id_le
      (x := ξ*Complex.I) (by simpa only [norm_mul, Complex.norm_I, mul_one] using hξ)
  have hv : ‖Complex.exp (-(ξ*Complex.I))-1+ξ*Complex.I‖ ≤ ‖ξ‖^2 := by
    simpa only [sub_eq_add_neg, neg_neg, norm_neg, norm_mul, Complex.norm_I, mul_one] using
      Complex.norm_exp_sub_one_sub_id_le (x := -(ξ*Complex.I))
        (by simpa only [norm_neg, norm_mul, Complex.norm_I, mul_one] using hξ)
  have hna : ‖a‖ = ‖c‖ := by dsimp [a]; rw [norm_mul, show ‖p‖ = 1 from phase_norm _, mul_one]
  have hnb : ‖b‖ = ‖c‖ := by simpa only [b, Complex.norm_conj] using hna
  have hlin : ‖(a-a₀)-(b-b₀)‖ ≤ 2*(‖c-(C : ℂ)‖+|C| *|t₀|) := by
    exact (norm_sub_le _ _).trans (by linarith)
  rw [hchange, ← hvelocity]
  calc
    _ = ‖(a*(Complex.exp (ξ*Complex.I)-1-ξ*Complex.I) +
          b*(Complex.exp (-(ξ*Complex.I))-1+ξ*Complex.I)) +
          (((a-a₀)-(b-b₀))*Complex.I)*ξ‖ := by congr 1; ring
    _ ≤ (‖a*(Complex.exp (ξ*Complex.I)-1-ξ*Complex.I)‖ +
          ‖b*(Complex.exp (-(ξ*Complex.I))-1+ξ*Complex.I)‖) +
        ‖(((a-a₀)-(b-b₀))*Complex.I)*ξ‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ _ := by
      rw [norm_mul a, norm_mul b, norm_mul (_*Complex.I), norm_mul _ Complex.I,
        Complex.norm_I, mul_one, hna, hnb]
      linarith [mul_le_mul_of_nonneg_left hu (norm_nonneg c),
        mul_le_mul_of_nonneg_left hv (norm_nonneg c),
        mul_le_mul_of_nonneg_right hlin (norm_nonneg ξ)]

private theorem responseDispersion_eq_cosine (w C s : ℝ) (R : ℤ)
    (h : ℕ) (u v t : ℂ) (j : ℤ) :
    responseDispersion w C s R h u v t j =
      complexCosineDispersion (reflectedConstant C s u v)
        (harmonicMomentum w R h j) t := by
  unfold responseDispersion complexCosineDispersion
  dsimp only
  rw [← Complex.exp_neg]
  simp only [add_comm t]

/-- Exact diagonal remainder at a complex displacement from the tuned
real crossing, with an explicit local Lipschitz constant for the
two-hop correction. -/
theorem responseEffectivePair_complex_diagonal_remainder (w C y s E₀ t₀ : ℝ) (R : ℤ)
    (h : ℕ) (u v E ξ : ℂ) (i : Fin 2) (hh : 0 < h) (K : ℝ)
    (hξ : ‖ξ‖ ≤ 1)
    (hsmall₀ : ‖complexGuardQ w C s y R h u v (t₀ : ℂ) (E₀ : ℂ)‖ < 1)
    (hn₀ : ∀ j : HarmonicInterior h,
      complexGuardFreeInverse w C s R h u v (t₀ : ℂ) (E₀ : ℂ) j.val ≠ 0)
    (hsmall : ‖complexGuardQ w C s y R h u v ((t₀ : ℂ)+ξ) E‖ < 1)
    (hn : ∀ j : HarmonicInterior h,
      complexGuardFreeInverse w C s R h u v ((t₀ : ℂ)+ξ) E j.val ≠ 0)
    (htune : responseEffectivePair w C s y R h u v (t₀ : ℂ) (E₀ : ℂ) i i = E₀)
    (hLip : ‖responseDiagonalFactor w C y s R h u v ((t₀ : ℂ)+ξ) E i -
        responseDiagonalFactor w C y s R h u v (t₀ : ℂ) (E₀ : ℂ) i‖ ≤
        K*max ‖E-(E₀ : ℂ)‖ ‖ξ‖) :
    let k := harmonicMomentum w R h (resonantHarmonic h i)
    let c := reflectedConstant C s u v
    ‖responseEffectivePair w C s y R h u v ((t₀ : ℂ)+ξ) E i i -
      (E₀ : ℂ) - (-(2*C*Real.sin k) : ℝ)*ξ‖ ≤
      2*‖c‖*‖ξ‖^2 + 2*(‖c-(C : ℂ)‖+|C| * |t₀|)*‖ξ‖ +
      |s|^2*K*max ‖E-(E₀ : ℂ)‖ ‖ξ‖ := by
  intro k c
  have hs₀ := responseEffectivePair_diagonal_factor w C y s R h u v
    (t₀ : ℂ) (E₀ : ℂ) hh hn₀ hsmall₀ i
  have hs := responseEffectivePair_diagonal_factor w C y s R h u v
    ((t₀ : ℂ)+ξ) E hh hn hsmall i
  rw [responseDispersion_eq_cosine] at hs₀ hs
  let U := responseDiagonalFactor w C y s R h u v ((t₀ : ℂ)+ξ) E i
  let V := responseDiagonalFactor w C y s R h u v (t₀ : ℂ) (E₀ : ℂ) i
  let X := complexCosineDispersion c k ((t₀ : ℂ)+ξ)
  let Y := complexCosineDispersion c k (t₀ : ℂ)
  let vel := ((-(2*C*Real.sin k) : ℝ) : ℂ)
  change responseEffectivePair w C s y R h u v ((t₀ : ℂ)+ξ) E i i =
    X+(s : ℂ)^2*U at hs
  change responseEffectivePair w C s y R h u v (t₀ : ℂ) (E₀ : ℂ) i i =
    Y+(s : ℂ)^2*V at hs₀
  change ‖responseEffectivePair w C s y R h u v ((t₀ : ℂ)+ξ) E i i - (E₀ : ℂ) - vel*ξ‖ ≤ _
  have ht : (E₀ : ℂ) = Y+(s : ℂ)^2*V := htune.symm.trans hs₀
  rw [hs]
  nth_rw 1 [ht]
  rw [show X+(s : ℂ)^2*U-(Y+(s : ℂ)^2*V)-vel*ξ =
      (X-Y-vel*ξ)+(s : ℂ)^2*(U-V) by ring]
  apply (norm_add_le _ _).trans
  apply add_le_add (complexCosineDispersion_taylor c C k t₀ ξ hξ)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left hLip (sq_nonneg _)

/-- The printed leading resonant forces in the `+k,-k` carrier order.
The signed variable `W` is `±v_*γ` for the two envelopes. -/
def responseLeadingMatrix (μ X W ε : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-μ*X-Complex.I*W, ε*μ; ε*μ, -μ*X+Complex.I*W]

/-- Determinant of the leading resonant matrix (not the physical two-wave
state determinant). -/
theorem response_leading_det (μ X W ε : ℂ) (hε : ε^2 = 1) :
    (responseLeadingMatrix μ X W ε).det = μ^2*X^2 + W^2 - μ^2 := by
  simp only [responseLeadingMatrix, Matrix.det_fin_two]
  change (-μ*X-Complex.I*W)*(-μ*X+Complex.I*W) - (ε*μ)*(ε*μ) = _
  calc
    _ = μ^2*X^2 - Complex.I^2*W^2 - ε^2*μ^2 := by ring
    _ = _ := by rw [Complex.I_sq, hε]; ring

/-- For nonzero splitting the leading determinant vanishes precisely on
the printed scaled energy–decay circle. -/
theorem response_leading_det_zero_iff (μ X Z ε : ℂ)
    (hμ : μ ≠ 0) (hε : ε^2 = 1) :
    (responseLeadingMatrix μ X (μ*Z) ε).det = 0 ↔ X^2+Z^2 = 1 := by
  rw [response_leading_det μ X (μ*Z) ε hε,
    show μ^2*X^2 + (μ*Z)^2 - μ^2 = μ^2*(X^2+Z^2-1) by ring,
    mul_eq_zero, or_iff_right (pow_ne_zero _ hμ), sub_eq_zero]

/-- At the tuned centre, right-decay selects precisely the nonnegative
root of the displayed determinant equation. -/
theorem response_centre_decay_rate (μ v γ ε : ℝ)
    (hμ : 0 < μ) (hv : 0 < v) (hγ : 0 ≤ γ) (hε : ε^2 = 1) :
    (responseLeadingMatrix (μ : ℂ) 0 ((v*γ : ℝ) : ℂ) (ε : ℂ)).det = 0 ↔
      γ = μ/v := by
  have hεc : (ε : ℂ)^2 = 1 := by exact_mod_cast hε
  rw [response_leading_det _ _ _ _ hεc, zero_pow (by decide : (2 : ℕ) ≠ 0),
    mul_zero, zero_add, sub_eq_zero]
  constructor
  · intro h
    have hs : (v*γ)^2 = μ^2 := by exact_mod_cast h
    have he : v*γ = μ := by
      simpa [abs_of_nonneg (mul_nonneg hv.le hγ), abs_of_pos hμ] using
        (sq_eq_sq_iff_abs_eq_abs _ _).mp hs
    exact (eq_div_iff hv.ne').mpr (by simpa [mul_comm] using he)
  · intro h
    have he : v*γ = μ := by
      simpa [mul_comm] using (eq_div_iff hv.ne').mp h
    simpa only [Complex.ofReal_pow] using
      congrArg (fun z : ℝ => (z : ℂ)) (congrArg (fun z : ℝ => z^(2 : ℕ)) he)

/-- In the leading equations, the first row fixes the signed ratio;
the vanishing determinant then cancels the second row as well. -/
theorem response_leading_kernel (μ X Z ε : ℂ) (hε : ε^2 = 1)
    (hdet : (responseLeadingMatrix μ X (μ*Z) ε).det = 0) :
    μ*(-X-Complex.I*Z)+(μ*ε)*(ε*(X+Complex.I*Z)) = 0 ∧
      μ*ε+μ*(-X+Complex.I*Z)*(ε*(X+Complex.I*Z)) = 0 := by
  by_cases hμ : μ = 0
  · simp [hμ]
  have hZ := (response_leading_det_zero_iff μ X Z ε hμ hε).mp hdet
  constructor
  · linear_combination (μ*(X+Complex.I*Z))*hε
  · linear_combination -(μ*ε)*hZ + (μ*ε*Z^2)*Complex.I_sq

/-- Matrix form of the two printed resonant equations, with the first
carrier normalized to one. -/
theorem response_leading_matrix_kernel (μ X Z ε : ℂ) (hε : ε^2 = 1)
    (hdet : (responseLeadingMatrix μ X (μ*Z) ε).det = 0) :
    responseLeadingMatrix μ X (μ*Z) ε *ᵥ ![1, ε*(X+Complex.I*Z)] = 0 := by
  have hk := response_leading_kernel μ X Z ε hε hdet
  funext i
  fin_cases i
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    change (-μ*X-Complex.I*(μ*Z))*1+(ε*μ)*(ε*(X+Complex.I*Z)) = 0
    linear_combination hk.1
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    change (ε*μ)*1+(-μ*X+Complex.I*(μ*Z))*(ε*(X+Complex.I*Z)) = 0
    linear_combination hk.2

/-- At the two printed complex offsets the leading null vectors give
the finite residual. Input errors are entrywise deviations
from the exact tuned linear diagonals and signed joining entry. -/
theorem responseEffectivePair_tpm_null_error (w C y s E₀ t₀ μ vStar : ℝ)
    (R : ℤ) (h : ℕ) (u v X Y ε : ℂ) (σ : Bool) (iPlus iMinus : Fin 2)
    (hd : iPlus ≠ iMinus) (hv : vStar ≠ 0)
    (hXY : X^2+Y^2 = 1) (hε : ε^2 = 1) (η : ℝ)
    (hEntries :
      let t := responseOffset t₀ μ vStar Y σ
      let E := (E₀ : ℂ)+(μ : ℂ)*X
      let B := responseEffectivePair w C s y R h u v t E
      let ξ := t-(t₀ : ℂ)
      ‖B iPlus iPlus-(E₀ : ℂ)+(vStar : ℂ)*ξ‖ ≤ η ∧
      ‖B iMinus iMinus-(E₀ : ℂ)-(vStar : ℂ)*ξ‖ ≤ η ∧
      ‖B iPlus iMinus-(μ : ℂ)*ε‖ ≤ η ∧ ‖B iMinus iPlus-(μ : ℂ)*ε‖ ≤ η) :
    let t := responseOffset t₀ μ vStar Y σ
    let E := (E₀ : ℂ)+(μ : ℂ)*X
    let B := responseEffectivePair w C s y R h u v t E
    let r := responseRatio X Y ε σ
    let f := responsePair iPlus r
    ∀ l, ‖(B *ᵥ f) l-E*f l‖ ≤ η*(1+‖r‖) := by
  intro t E B r f l
  let Z := if σ then Y else -Y
  have hZ : X^2+Z^2 = 1 := by cases σ <;> simpa [Z] using hXY
  have hdet : (responseLeadingMatrix (μ : ℂ) X ((μ : ℂ)*Z) ε).det = 0 := by
    by_cases hμ : (μ : ℂ) = 0
    · simp [response_leading_det _ _ _ _ hε, hμ]
    · exact (response_leading_det_zero_iff _ _ _ _ hμ hε).mpr hZ
  have hk := response_leading_matrix_kernel (μ : ℂ) X Z ε hε hdet
  have hkPlus := congrFun hk (0 : Fin 2)
  have hkMinus := congrFun hk (1 : Fin 2)
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hkPlus hkMinus
  change (-(μ : ℂ)*X-Complex.I*((μ : ℂ)*Z))*1+
    (ε*(μ : ℂ))*(ε*(X+Complex.I*Z)) = 0 at hkPlus
  change (ε*(μ : ℂ))*1+(-(μ : ℂ)*X+Complex.I*((μ : ℂ)*Z))*
    (ε*(X+Complex.I*Z)) = 0 at hkMinus
  have hr : r = ε*(X+Complex.I*Z) := by
    cases σ <;> simp [r, responseRatio, Z, sub_eq_add_neg]
  have ht : t = (t₀ : ℂ)+Complex.I*(μ : ℂ)*Z/(vStar : ℂ) := by
    cases σ <;> simp [t, responseOffset, Z, sub_eq_add_neg, neg_div]
  have hξ : (vStar : ℂ)*(t-(t₀ : ℂ)) = (μ : ℂ)*Complex.I*Z := by
    rw [ht, add_sub_cancel_left]
    field_simp [show (vStar : ℂ) ≠ 0 by exact_mod_cast hv]
  obtain ⟨hp,hm,hpm,hmp⟩ := hEntries
  change ‖B iPlus iPlus-(E₀ : ℂ)+(vStar : ℂ)*(t-(t₀ : ℂ))‖ ≤ η at hp
  change ‖B iMinus iMinus-(E₀ : ℂ)-(vStar : ℂ)*(t-(t₀ : ℂ))‖ ≤ η at hm
  rw [hξ] at hp hm
  let a := B iPlus iPlus-(E₀ : ℂ)+(μ : ℂ)*Complex.I*Z
  let d := B iMinus iMinus-(E₀ : ℂ)-(μ : ℂ)*Complex.I*Z
  let b := B iPlus iMinus-(μ : ℂ)*ε
  let c := B iMinus iPlus-(μ : ℂ)*ε
  let ratio := ε*(X+Complex.I*Z)
  have hbound (p q : ℂ) (hP : ‖p‖ ≤ η) (hQ : ‖q‖ ≤ η) :
      ‖p+q*ratio‖ ≤ η*(1+‖ratio‖) := calc
    _ ≤ ‖p‖+‖q*ratio‖ := norm_add_le _ _
    _ ≤ η+η*‖ratio‖ := by
      rw [norm_mul]
      exact add_le_add hP (mul_le_mul_of_nonneg_right hQ (norm_nonneg _))
    _ = _ := by ring
  have hp' : ‖((μ : ℂ)*(-X-Complex.I*Z)+a)+((μ : ℂ)*ε+b)*ratio‖ ≤ η*(1+‖ratio‖) := by
    rw [show ((μ : ℂ)*(-X-Complex.I*Z)+a)+((μ : ℂ)*ε+b)*ratio = a+b*ratio by
      dsimp only [ratio]; linear_combination hkPlus]
    exact hbound a b hp hpm
  have hm' : ‖((μ : ℂ)*ε+c)+((μ : ℂ)*(-X+Complex.I*Z)+d)*ratio‖ ≤ η*(1+‖ratio‖) := by
    rw [show ((μ : ℂ)*ε+c)+((μ : ℂ)*(-X+Complex.I*Z)+d)*ratio = c+d*ratio by
      dsimp only [ratio]; linear_combination hkMinus]
    exact hbound c d hmp hm
  have hs (l : Fin 2) : (B *ᵥ f) l = B l iPlus + B l iMinus*r := by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    fin_cases iPlus <;> fin_cases iMinus
    · exact False.elim (hd rfl)
    · simp [f, responsePair]
    · simp [f, responsePair, add_comm]
    · exact False.elim (hd rfl)
  have hfl : f iPlus = 1 := by simp [f, responsePair]
  have hfr : f iMinus = r := by simp [f, responsePair, Ne.symm hd]
  have hcases : l = iPlus ∨ l = iMinus := by
    fin_cases l <;> fin_cases iPlus <;> fin_cases iMinus <;>
      first | exact False.elim (hd rfl) | exact Or.inl rfl | exact Or.inr rfl
  rcases hcases with hl|hl
  · subst l
    rw [hs, hfl, mul_one, hr]
    convert hp' using 2
    dsimp only [E, a, b, ratio]
    ring
  · subst l
    rw [hs, hfr, hr]
    convert hm' using 2
    dsimp only [E, c, d, ratio]
    ring

/-- With the displayed scaled pair remainder and a uniform ratio bound,
the finite wave residual at either complex offset is of order
`h+1`, in the exact format required by the retained-defect theorem. -/
theorem responseEffectivePair_tpm_null_scaled (w C y s E₀ t₀ μ vStar : ℝ)
    (R : ℤ) (h : ℕ) (u v X Y ε : ℂ) (σ : Bool) (iPlus iMinus : Fin 2)
    (hd : iPlus ≠ iMinus) (hv : vStar ≠ 0)
    (hXY : X^2+Y^2 = 1) (hε : ε^2 = 1) (K U : ℝ) (hK : 0 ≤ K)
    (hr : ‖responseRatio X Y ε σ‖ ≤ U)
    (hEntries :
      let t := responseOffset t₀ μ vStar Y σ
      let E := (E₀ : ℂ)+(μ : ℂ)*X
      let B := responseEffectivePair w C s y R h u v t E
      let ξ := t-(t₀ : ℂ)
      let η := K*|s|^(h+1)
      ‖B iPlus iPlus-(E₀ : ℂ)+(vStar : ℂ)*ξ‖ ≤ η ∧
      ‖B iMinus iMinus-(E₀ : ℂ)-(vStar : ℂ)*ξ‖ ≤ η ∧
      ‖B iPlus iMinus-(μ : ℂ)*ε‖ ≤ η ∧ ‖B iMinus iPlus-(μ : ℂ)*ε‖ ≤ η) :
    let t := responseOffset t₀ μ vStar Y σ
    let E := (E₀ : ℂ)+(μ : ℂ)*X
    let B := responseEffectivePair w C s y R h u v t E
    let f := responsePair iPlus (responseRatio X Y ε σ)
    ∀ l, ‖(B *ᵥ f) l-E*f l‖ ≤ (K*(1+U))*|s|^(h+1) := by
  intro t E B f l
  have hres := responseEffectivePair_tpm_null_error w C y s E₀ t₀ μ vStar
    R h u v X Y ε σ iPlus iMinus hd hv hXY hε (K*|s|^(h+1)) hEntries l
  refine hres.trans ?_
  calc
    _ ≤ (K*|s|^(h+1))*(1+U) :=
      mul_le_mul_of_nonneg_left (add_le_add_right hr 1) (by positivity)
    _ = _ := by ring

end ExtendedHarper
