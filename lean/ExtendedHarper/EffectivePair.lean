import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import ExtendedHarper.FinitePath
import ExtendedHarper.CrossingImplicit

/-! The effective `2 × 2` matrix (3.3) of the finite harmonic box. The retained indices
are `0, h`, and the eliminated indices are those of the guard. -/

noncomputable section
namespace ExtendedHarper
open Filter Topology
open scoped BigOperators Matrix ComplexConjugate

def harmonicEntry (α C y s t : ℝ) (R : ℤ) (h : ℕ) (u v : ℂ) (i j : ℤ) : ℂ :=
  if i = j then pathDiagonal α C s t R h u v j
  else if j+1 = i then (s : ℂ) * pathForward α y t R h u v j
  else if i+1 = j then conj ((s : ℂ) * pathForward α y t R h u v i)
  else 0

theorem finitePath_entry (α C y s t : ℝ) (R start : ℤ) (h N : ℕ)
    (u v : ℂ) (i j : Fin N) :
    finitePath α C y s t R start h N u v i j =
      harmonicEntry α C y s t R h u v (start + (i.val : ℤ)) (start + (j.val : ℤ)) := by
  have he : (start + (i.val : ℤ) = start + (j.val : ℤ)) ↔ i = j := by
    constructor
    · intro hh
      exact Fin.ext (by omega)
    · rintro rfl
      rfl
  have hf : (start + (j.val : ℤ) + 1 = start + (i.val : ℤ)) ↔ j.val+1 = i.val := by omega
  have hb : (start + (i.val : ℤ) + 1 = start + (j.val : ℤ)) ↔ i.val+1 = j.val := by omega
  simp only [finitePath, harmonicEntry, he, hf, hb]

def guardDetuning (α C y s t : ℝ) (R : ℤ) (h : ℕ) (u v : ℂ) (E : ℝ) :
    Matrix (HarmonicInterior h) (HarmonicInterior h) ℂ :=
  Matrix.scalar _ (E : ℂ) - Matrix.of (fun (i j : HarmonicInterior h) =>
    harmonicEntry α C y s t R h u v i.val j.val)

def guardOut (α C y s t : ℝ) (R : ℤ) (h : ℕ) (u v : ℂ) :
    Matrix (Fin 2) (HarmonicInterior h) ℂ :=
  fun i j => harmonicEntry α C y s t R h u v (resonantHarmonic h i) j.val

def guardIn (α C y s t : ℝ) (R : ℤ) (h : ℕ) (u v : ℂ) :
    Matrix (HarmonicInterior h) (Fin 2) ℂ :=
  fun i j => harmonicEntry α C y s t R h u v i.val (resonantHarmonic h j)

def effectivePair (α C y s t : ℝ) (R : ℤ) (h : ℕ) (u v : ℂ) (E : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of (fun (i j : Fin 2) => harmonicEntry α C y s t R h u v
    (resonantHarmonic h i) (resonantHarmonic h j)) +
    guardOut α C y s t R h u v *
      (guardDetuning α C y s t R h u v E)⁻¹ *
      guardIn α C y s t R h u v

theorem pathDiagonal_free_offset (α C t : ℝ) (R : ℤ) (h : ℕ) (u v : ℂ) (j : ℤ) :
    pathDiagonal α C 0 t R h u v j =
      ((2*C*Real.cos (pathMomentum α R h t j) : ℝ) : ℂ) := by
  let p := pathMomentum α R h t j
  have hr : (Reflection.phase p).re = Real.cos p := by
    unfold Reflection.phase
    rw [Complex.exp_ofReal_mul_I]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
  simp only [pathDiagonal, reflectedConstant,
    Complex.ofReal_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, zero_div, add_zero]
  change (C : ℂ) * Reflection.phase p + conj ((C : ℂ) * Reflection.phase p) = _
  rw [Complex.add_conj, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hr]
  push_cast
  ring

theorem harmonicEntry_at_zero (α C y t : ℝ) (R : ℤ) (h : ℕ) (u v : ℂ) (i j : ℤ) :
    harmonicEntry α C y 0 t R h u v i j =
      if i = j then ((2*C*Real.cos (pathMomentum α R h t j) : ℝ) : ℂ) else 0 := by
  unfold harmonicEntry
  split_ifs <;> simp [pathDiagonal_free_offset]

theorem guardDetuning_unit_at_crossing (α : ℝ) (hα : Irrational α) (C y : ℝ) (hC : C ≠ 0)
    (R : ℤ) (h : ℕ) (u v : ℂ) :
    IsUnit (guardDetuning α C y 0 0 R h u v (rowFreeEnergy (Real.pi*α) R h C 0)) := by
  have hdiag : guardDetuning α C y 0 0 R h u v (rowFreeEnergy (Real.pi*α) R h C 0) =
      Matrix.diagonal (fun j : HarmonicInterior h =>
        ((rowFreeEnergy (Real.pi*α) R h C 0 - rowFreeEnergy (Real.pi*α) R h C j.val : ℝ) : ℂ)) := by
    ext i j
    by_cases he : i = j
    · subst i
      simp [guardDetuning, harmonicEntry_at_zero, pathMomentum, rowFreeEnergy,
        Matrix.scalar_apply]
    · simp [guardDetuning, harmonicEntry_at_zero, Matrix.scalar_apply, he]
  rw [hdiag, Matrix.isUnit_diagonal, Pi.isUnit_iff]
  intro j
  apply isUnit_iff_ne_zero.mpr
  have hj := (Finset.mem_filter.mp j.property).2
  exact_mod_cast sub_ne_zero.mpr (fun he =>
    ((rowFreeEnergy_eq_at_resonance_iff α hα R h C hC j.val).mp he.symm).elim hj.1 hj.2)

theorem effectivePair_diag_at_zero (α C y t E : ℝ) (R : ℤ) (h : ℕ) (u v : ℂ)
    (i : Fin 2) :
    effectivePair α C y 0 t R h u v E i i =
      ((2*C*Real.cos (pathMomentum α R h t (resonantHarmonic h i)) : ℝ) : ℂ) := by
  have hOut : guardOut α C y 0 t R h u v = 0 := by
    ext j k
    have hk := (Finset.mem_filter.mp k.property).2
    have hn : resonantHarmonic h j ≠ k.val := by
      unfold resonantHarmonic
      split_ifs
      · exact hk.1.symm
      · exact hk.2.symm
    simp [guardOut, harmonicEntry_at_zero, hn]
  simp [effectivePair, hOut, harmonicEntry_at_zero]

/-- Real analyticity of the complex phase, also with real parameters. -/
theorem phase_analytic_comp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {a : X → ℝ} {p : X} (ha : AnalyticAt ℝ a p) :
    AnalyticAt ℝ (fun q => Reflection.phase (a q)) p := by
  have hh : AnalyticAt ℝ (fun q => (a q : ℂ) * Complex.I) p :=
    ((Complex.ofRealCLM.analyticAt (a p)).comp ha).mul analyticAt_const
  have he : AnalyticAt ℝ Complex.exp ((a p : ℂ) * Complex.I) :=
    (analyticAt_cexp (z := (a p : ℂ) * Complex.I)).restrictScalars
  exact AnalyticAt.comp (f := fun q : X => (a q : ℂ) * Complex.I) he hh

abbrev CrossingVariables := ℝ × (ℝ × ℝ)

theorem harmonicEntry_analyticAt (α C y : ℝ) (R : ℤ) (h : ℕ) (u v : ℂ)
    (i j : ℤ) (p : CrossingVariables) :
    AnalyticAt ℝ (fun q : CrossingVariables =>
      harmonicEntry α C y q.1 q.2.2 R h u v i j) p := by
  let X := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let TT := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hs : AnalyticAt ℝ (fun q : CrossingVariables => (q.1 : ℂ)) p :=
    (Complex.ofRealCLM.comp X).analyticAt p
  have ht : AnalyticAt ℝ (fun q : CrossingVariables => q.2.2) p := TT.analyticAt p
  have hm (k : ℤ) : AnalyticAt ℝ
      (fun q : CrossingVariables => pathMomentum α R h q.2.2 k) p :=
    analyticAt_const.add ht
  have hc : AnalyticAt ℝ (fun q : CrossingVariables => reflectedConstant C q.1 u v) p := by
    unfold reflectedConstant
    exact analyticAt_const.add ((((hs.pow 2).mul analyticAt_const).mul analyticAt_const).div_const)
  have hd (k : ℤ) : AnalyticAt ℝ
      (fun q : CrossingVariables => pathDiagonal α C q.1 q.2.2 R h u v k) p := by
    have hq := hc.mul (phase_analytic_comp (hm k))
    exact hq.add ((Complex.conjCLE.toContinuousLinearMap.analyticAt _).comp hq)
  have hf (k : ℤ) : AnalyticAt ℝ
      (fun q : CrossingVariables => (q.1 : ℂ) * pathForward α y q.2.2 R h u v k) p := by
    have hp := phase_analytic_comp ((hm k).add (analyticAt_const :
      AnalyticAt ℝ (fun _ : CrossingVariables => Real.pi*α) p))
    unfold pathForward Reflection.markFactor
    exact hs.mul ((analyticAt_const.add (analyticAt_const.mul hp)).add
      (analyticAt_const.div hp (Reflection.phase_ne_zero _)))
  unfold harmonicEntry
  split_ifs
  · exact hd j
  · exact hf j
  · exact (Complex.conjCLE.toContinuousLinearMap.analyticAt _).comp (hf i)
  · exact analyticAt_const

theorem guardDetuning_analyticAt (α C y : ℝ) (R : ℤ) (h : ℕ) (u v : ℂ)
    (i j : HarmonicInterior h) (p : CrossingVariables) :
    AnalyticAt ℝ (fun q : CrossingVariables =>
      guardDetuning α C y q.1 q.2.2 R h u v q.2.1 i j) p := by
  have he : AnalyticAt ℝ (fun q : CrossingVariables => (q.2.1 : ℂ)) p :=
    ((Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).analyticAt p
  simp only [guardDetuning, Matrix.sub_apply, Matrix.of_apply, Matrix.scalar_apply]
  apply AnalyticAt.sub _ (harmonicEntry_analyticAt α C y R h u v i.val j.val p)
  by_cases hEq : i = j
  · simpa only [hEq, Matrix.diagonal_apply_eq] using he
  · simpa only [Matrix.diagonal_apply_ne _ hEq] using
      (analyticAt_const : AnalyticAt ℝ (fun _ : CrossingVariables => (0 : ℂ)) p)

theorem analytic_det_entries {n : Type*} [Fintype n] [DecidableEq n]
    (A : CrossingVariables → Matrix n n ℂ) (p : CrossingVariables)
    (hA : ∀ a b, AnalyticAt ℝ (fun q => A q a b) p) :
    AnalyticAt ℝ (fun q => (A q).det) p := by
  simp only [Matrix.det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul
    (Finset.analyticAt_fun_prod _ fun i _ => hA (σ i) i)

theorem analytic_inverse_entries {n : Type*} [Fintype n] [DecidableEq n]
    (A : CrossingVariables → Matrix n n ℂ) (p : CrossingVariables)
    (hU : IsUnit (A p)) (hA : ∀ a b, AnalyticAt ℝ (fun q => A q a b) p) (i j : n) :
    AnalyticAt ℝ (fun q => (A q)⁻¹ i j) p := by
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv, Matrix.adjugate_apply]
  apply ((analytic_det_entries _ _ hA).inv
    (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hU))).mul
  apply analytic_det_entries
  intro a b
  by_cases he : a = j
  · subst a
    simp only [Matrix.updateRow_self]
    exact analyticAt_const
  · simp only [Matrix.updateRow_ne he]
    exact hA a b

theorem effectivePair_entry_analyticAt_crossing (α : ℝ) (hα : Irrational α)
    (C y : ℝ) (hC : C ≠ 0) (R : ℤ) (h : ℕ) (u v : ℂ) (i j : Fin 2) :
    AnalyticAt ℝ (fun q : CrossingVariables =>
      effectivePair α C y q.1 q.2.2 R h u v q.2.1 i j)
      (0,(rowFreeEnergy (Real.pi*α) R h C 0,0)) := by
  let p : CrossingVariables := (0,(rowFreeEnergy (Real.pi*α) R h C 0,0))
  have hI (a b : HarmonicInterior h) : AnalyticAt ℝ (fun q : CrossingVariables =>
      (guardDetuning α C y q.1 q.2.2 R h u v q.2.1)⁻¹ a b) p :=
    analytic_inverse_entries _ _
      (guardDetuning_unit_at_crossing α hα C y hC R h u v)
      (fun a b => guardDetuning_analyticAt α C y R h u v a b p) a b
  simp only [effectivePair, Matrix.add_apply, Matrix.of_apply, Matrix.mul_apply,
    guardOut, guardIn]
  apply (harmonicEntry_analyticAt α C y R h u v _ _ p).add
  exact Finset.analyticAt_fun_sum _ fun k _ =>
    (Finset.analyticAt_fun_sum _ fun l _ =>
      (harmonicEntry_analyticAt α C y R h u v _ _ p).mul (hI l k)).mul
      (harmonicEntry_analyticAt α C y R h u v _ _ p)

def actualCrossingEquations (α C y : ℝ) (R : ℤ) (h : ℕ) (u v : ℂ)
    (p : CrossingVariables) : ℝ × ℝ :=
  let B := effectivePair α C y p.1 p.2.2 R h u v p.2.1
  ((B 0 0).re - p.2.1, (B 1 1).re - p.2.1)

private theorem freeCrossingComponent_derivative (C k E₀ : ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ => 2*C*Real.cos (k+q.2)-q.1)
      (-ContinuousLinearMap.fst ℝ ℝ ℝ -
        (2*C*Real.sin k) • ContinuousLinearMap.snd ℝ ℝ ℝ) (E₀,0) := by
  let X := ContinuousLinearMap.fst ℝ ℝ ℝ
  let Y := ContinuousLinearMap.snd ℝ ℝ ℝ
  have ht : HasDerivAt (fun t : ℝ => k+t) 1 0 := (hasDerivAt_id (0:ℝ)).const_add k
  have hc := (Real.hasDerivAt_cos (k+0)).comp 0 ht |>.const_mul (2*C)
  have hcin : HasFDerivAt (fun t : ℝ => 2*C*Real.cos (k+t))
      (ContinuousLinearMap.toSpanSingleton ℝ (-(2*C*Real.sin k))) 0 := by
    simpa only [Function.comp_apply, add_zero, mul_one, mul_neg] using hc.hasFDerivAt
  have hd : (ContinuousLinearMap.toSpanSingleton ℝ (-(2*C*Real.sin k))).comp Y =
      -((2*C*Real.sin k) • Y) := by
    apply ContinuousLinearMap.ext
    intro q
    simp [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm]
  have h := (hcin.comp (E₀,0) Y.hasFDerivAt).sub X.hasFDerivAt
  rw [hd] at h
  have hh : -((2*C*Real.sin k) • Y) - X = -X - (2*C*Real.sin k) • Y := by abel
  rw [hh] at h
  exact h

theorem actualCrossing_analytic (α : ℝ) (hα : Irrational α)
    (C y : ℝ) (hC : C ≠ 0) (R : ℤ) (h : ℕ) (u v : ℂ)
    (hv : 2*C*Real.sin (harmonicMomentum (Real.pi*α) R h 0) ≠ 0) :
    let E₀ := rowFreeEnergy (Real.pi*α) R h C 0
    ∃ e t : ℝ → ℝ, e 0 = E₀ ∧ t 0 = 0 ∧ AnalyticAt ℝ e 0 ∧ AnalyticAt ℝ t 0 ∧
      ∀ᶠ s in 𝓝 0,
        (effectivePair α C y s (t s) R h u v (e s) 0 0).re = e s ∧
        (effectivePair α C y s (t s) R h u v (e s) 1 1).re = e s := by
  dsimp only
  let k₀ := harmonicMomentum (Real.pi*α) R h 0
  let k₁ := harmonicMomentum (Real.pi*α) R h h
  let E₀ := rowFreeEnergy (Real.pi*α) R h C 0
  let F := actualCrossingEquations α C y R h u v
  have hcoords (q : ℝ × ℝ) :
      F (0,q) = (2*C*Real.cos (k₀+q.2)-q.1,2*C*Real.cos (k₁+q.2)-q.1) := by
    simp only [F, actualCrossingEquations, effectivePair_diag_at_zero,
      Complex.ofReal_re, pathMomentum, resonantHarmonic]
    norm_num [k₀,k₁]
  have hk : k₁ = -k₀ + (R : ℝ)*(2*Real.pi) := by
    simpa only [sub_zero] using harmonicMomentum_reflect (Real.pi*α) R h 0
  have hsin : Real.sin k₁ = -Real.sin k₀ := by
    rw [hk, Real.sin_add_int_mul_two_pi, Real.sin_neg]
  have hcos : Real.cos k₁ = Real.cos k₀ := by
    rw [hk, Real.cos_add_int_mul_two_pi, Real.cos_neg]
  have hzero : F (0,(E₀,0)) = 0 := by
    rw [hcoords]
    simp [E₀, rowFreeEnergy, k₀, hcos]
  have han : AnalyticAt ℝ F (0,(E₀,0)) := by
    have hE : AnalyticAt ℝ (fun q : CrossingVariables => q.2.1) (0,(E₀,0)) :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).analyticAt _
    have hd (i : Fin 2) := (Complex.reCLM.analyticAt _).comp
      (effectivePair_entry_analyticAt_crossing α hα C y hC R h u v i i)
    exact ((hd 0).sub hE).prod ((hd 1).sub hE)
  have hd : HasFDerivAt (fun q => F (0,q))
      (crossingJacobian (2*C*Real.sin k₀)) (E₀,0) := by
    rw [show (fun q : ℝ × ℝ => F (0,q)) = (fun q =>
        (2*C*Real.cos (k₀+q.2)-q.1,2*C*Real.cos (k₁+q.2)-q.1)) from funext hcoords]
    have hm := (freeCrossingComponent_derivative C k₀ E₀).prodMk
      (freeCrossingComponent_derivative C k₁ E₀)
    have hh : -ContinuousLinearMap.fst ℝ ℝ ℝ -
        (2*C*Real.sin k₁) • ContinuousLinearMap.snd ℝ ℝ ℝ =
        -ContinuousLinearMap.fst ℝ ℝ ℝ +
        (2*C*Real.sin k₀) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
      apply ContinuousLinearMap.ext
      intro q
      simp [hsin, smul_eq_mul]
    rwa [hh] at hm
  obtain ⟨e,t,he,ht,heA,htA,hf⟩ := crossing_analytic_implicit F E₀ _ hv han hzero hd
  refine ⟨e,t,he,ht,heA,htA,?_⟩
  filter_upwards [hf] with s hs
  exact ⟨sub_eq_zero.mp (congrArg Prod.fst hs), sub_eq_zero.mp (congrArg Prod.snd hs)⟩

theorem resonanceSin_ne_zero (α : ℝ) (hα : Irrational α) (R : ℤ)
    (h : ℕ) (hh : 0 < h) :
    Real.sin (harmonicMomentum (Real.pi*α) R h 0) ≠ 0 := by
  intro he
  obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp he
  have hi : Irrational (((h : ℤ) : ℝ) * α) :=
    irrational_intCast_mul_iff.mpr ⟨by exact_mod_cast hh.ne',hα⟩
  apply hi.ne_int (R-m)
  have hprod : Real.pi * ((h : ℝ)*α - ((R-m : ℤ) : ℝ)) = 0 := by
    unfold harmonicMomentum at hm
    push_cast at hm ⊢
    linear_combination hm
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left Real.pi_ne_zero)

theorem actualCrossing_analytic_of_irrational (α : ℝ) (hα : Irrational α)
    (C y : ℝ) (hC : C ≠ 0) (R : ℤ) (h : ℕ) (hh : 0 < h) (u v : ℂ) :
    let E₀ := rowFreeEnergy (Real.pi*α) R h C 0
    ∃ e t : ℝ → ℝ, e 0 = E₀ ∧ t 0 = 0 ∧ AnalyticAt ℝ e 0 ∧ AnalyticAt ℝ t 0 ∧
      ∀ᶠ s in 𝓝 0,
        (effectivePair α C y s (t s) R h u v (e s) 0 0).re = e s ∧
        (effectivePair α C y s (t s) R h u v (e s) 1 1).re = e s :=
  actualCrossing_analytic α hα C y hC R h u v
    (mul_ne_zero (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hC)
      (resonanceSin_ne_zero α hα R h hh))

theorem harmonicEntry_hermitian (α C y s t : ℝ) (R : ℤ) (h : ℕ) (u v : ℂ)
    (i j : ℤ) :
    conj (harmonicEntry α C y s t R h u v j i) =
      harmonicEntry α C y s t R h u v i j := by
  unfold harmonicEntry
  split_ifs <;> try omega
  all_goals first
  | rfl
  | exact Complex.conj_conj _
  | exact map_zero _
  | subst j
    simp [pathDiagonal, map_add, add_comm]

theorem effectivePair_hermitian (α C y s t : ℝ) (R : ℤ) (h : ℕ) (u v : ℂ) (E : ℝ) :
    (effectivePair α C y s t R h u v E).IsHermitian := by
  have hT : (Matrix.of (fun (i j : Fin 2) =>
      harmonicEntry α C y s t R h u v (resonantHarmonic h i) (resonantHarmonic h j))).IsHermitian :=
    Matrix.IsHermitian.ext (fun i j => harmonicEntry_hermitian α C y s t R h u v _ _)
  have hA : (Matrix.of (fun (i j : HarmonicInterior h) =>
      harmonicEntry α C y s t R h u v i.val j.val)).IsHermitian :=
    Matrix.IsHermitian.ext (fun i j => harmonicEntry_hermitian α C y s t R h u v _ _)
  have hE : (Matrix.scalar (HarmonicInterior h) (E : ℂ)).IsHermitian := by
    change (Matrix.diagonal (fun _ : HarmonicInterior h => (E : ℂ))).IsHermitian
    exact Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun _ => Complex.conj_ofReal E)
  have hD : (guardDetuning α C y s t R h u v E).IsHermitian := hE.sub hA
  have hB : (guardIn α C y s t R h u v)ᴴ = guardOut α C y s t R h u v := by
    ext i j
    exact harmonicEntry_hermitian α C y s t R h u v _ _
  rw [effectivePair, ← hB]
  exact hT.add (Matrix.isHermitian_conjTranspose_mul_mul _ hD.inv)

theorem guardDetuning_eventually_unit (α : ℝ) (hα : Irrational α)
    (C y : ℝ) (hC : C ≠ 0) (R : ℤ) (h : ℕ) (u v : ℂ) :
    ∀ᶠ q : CrossingVariables in 𝓝 (0,(rowFreeEnergy (Real.pi*α) R h C 0,0)),
      IsUnit (guardDetuning α C y q.1 q.2.2 R h u v q.2.1) := by
  let p : CrossingVariables := (0,(rowFreeEnergy (Real.pi*α) R h C 0,0))
  let A (q : CrossingVariables) := guardDetuning α C y q.1 q.2.2 R h u v q.2.1
  have hA := analytic_det_entries A p
    (fun a b => guardDetuning_analyticAt α C y R h u v a b p)
  have hU := guardDetuning_unit_at_crossing α hα C y hC R h u v
  have hne : (A p).det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hU)
  filter_upwards [hA.continuousAt.eventually_ne hne] with q hq
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hq)

theorem actualCrossing_exact (α : ℝ) (hα : Irrational α)
    (C y : ℝ) (hC : C ≠ 0) (R : ℤ) (h : ℕ) (hh : 0 < h) (u v : ℂ) :
    let E₀ := rowFreeEnergy (Real.pi*α) R h C 0
    ∃ e t : ℝ → ℝ, e 0 = E₀ ∧ t 0 = 0 ∧ AnalyticAt ℝ e 0 ∧ AnalyticAt ℝ t 0 ∧
      ∀ᶠ s in 𝓝 0,
        let B := effectivePair α C y s (t s) R h u v (e s)
        B 0 0 = (e s : ℂ) ∧ B 1 1 = (e s : ℂ) := by
  obtain ⟨e,t,he,ht,heA,htA,hpair⟩ :=
    actualCrossing_analytic_of_irrational α hα C y hC R h hh u v
  refine ⟨e,t,he,ht,heA,htA,?_⟩
  filter_upwards [hpair] with s hs
  have hB := effectivePair_hermitian α C y s (t s) R h u v (e s)
  have hzero (i : Fin 2) : (effectivePair α C y s (t s) R h u v (e s) i i).im = 0 := by
    have hb := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A i i) hB
    change conj (effectivePair α C y s (t s) R h u v (e s) i i) = _ at hb
    have hi := congrArg Complex.im hb
    rw [Complex.conj_im] at hi
    linarith
  exact ⟨Complex.ext hs.1 (by simp [hzero]), Complex.ext hs.2 (by simp [hzero])⟩

end ExtendedHarper
