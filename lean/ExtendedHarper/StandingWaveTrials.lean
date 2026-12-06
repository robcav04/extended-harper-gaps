import ExtendedHarper.StandingWaveResidual

/-! The actual normalized even and odd trial waves (3.7). -/

noncomputable section

namespace ExtendedHarper

open Filter Topology Asymptotics
open scoped Matrix

def evenWavePair : Fin 2 → ℂ := ((1:ℂ)/2) • ![(1:ℂ),1]

def oddWavePair : Fin 2 → ℂ := (-(Complex.I)/2) • ![(1:ℂ),-1]

def trialWavePair (even : Bool) : Fin 2 → ℂ :=
  if even then evenWavePair else oddWavePair

def trialParity (even : Bool) : ℝ := if even then 1 else -1

def freeStandingWave (even : Bool) (k : ℝ) (j : ℤ) : ℂ :=
  if even then (Real.cos (k*(j : ℝ)) : ℂ) else -(Real.sin (k*(j : ℝ)) : ℂ)

/-- Both unperturbed standing waves have pointwise norm at most one. -/
theorem norm_freeStandingWave_le_one (even : Bool) (k : ℝ) (j : ℤ) :
    ‖freeStandingWave even k j‖ ≤ 1 := by
  cases even
  · simpa only [freeStandingWave, Bool.false_eq_true, ite_false, norm_neg,
      Complex.norm_real, Real.norm_eq_abs] using Real.abs_sin_le_one (k*(j : ℝ))
  · simpa only [freeStandingWave, ite_true, Complex.norm_real, Real.norm_eq_abs]
      using Real.abs_cos_le_one (k*(j : ℝ))

/-- A pointwise perturbation estimate gives a pointwise norm estimate. -/
theorem norm_le_one_add_of_freeStandingWave_close {even : Bool} {k δ : ℝ} {j : ℤ}
    {z : ℂ} (hz : ‖z-freeStandingWave even k j‖ ≤ δ) : ‖z‖ ≤ 1+δ := by
  simpa only [sub_add_cancel, add_comm δ] using
    (norm_add_le (z-freeStandingWave even k j) (freeStandingWave even k j)).trans
      (add_le_add hz (norm_freeStandingWave_le_one even k j))

theorem trialWavePair_reflect (even : Bool) :
    trialWavePair even ∘ Fin.revPerm = (trialParity even : ℂ) • trialWavePair even := by
  ext i
  cases even <;> fin_cases i <;>
    simp [trialWavePair,trialParity,evenWavePair,oddWavePair,Fin.revPerm,Fin.rev]

theorem pairWave_trialWavePair (w : ℝ) (R : ℤ) (h : ℕ) (even : Bool) (j : ℤ) :
    pairWave w R h (trialWavePair even) j =
      freeStandingWave even (harmonicMomentum w R h h) j := by
  let k := harmonicMomentum w R h h
  have hu : wave (harmonicMomentum w R h 0) j = wave k (-j) := by
    simpa only [sub_self,k] using harmonicWave_reflect w R h h j
  unfold pairWave
  rw [Fin.sum_univ_two]
  simp only [resonantHarmonic,ite_true]
  rw [hu]
  change _ * wave k (-j) + _ * wave k j = _
  have hw : wave k (-j) = Reflection.phase (-(k*(j : ℝ))) := by
    unfold wave
    congr 1
    push_cast
    ring
  rw [hw]
  change _ * Reflection.phase (-(k*(j : ℝ))) + _ * Reflection.phase (k*(j : ℝ)) =
    freeStandingWave even k j
  have hp (t : ℝ) : Reflection.phase t = (Real.cos t : ℂ) + (Real.sin t : ℂ)*Complex.I :=
    Complex.exp_ofReal_mul_I t
  rw [hp,hp,Real.cos_neg,Real.sin_neg,Complex.ofReal_neg]
  cases even
  · simp only [trialWavePair,Bool.false_eq_true,ite_false,oddWavePair,Pi.smul_apply,smul_eq_mul,
      Matrix.cons_val_zero,Matrix.cons_val_one,freeStandingWave,mul_one,mul_neg]
    ring_nf
    simp [Complex.I_sq]
  · simp only [trialWavePair,ite_true,evenWavePair,Pi.smul_apply,smul_eq_mul,
      Matrix.cons_val_zero,Matrix.cons_val_one,freeStandingWave,mul_one]
    ring

private theorem trialWavePair_eigen (w : ℝ) (R : ℤ) (h : ℕ)
    (C D x y E s : ℝ) (even : Bool)
    (he : standingWaveEquation w R h C D x y (trialParity even) (s,E) = 0) :
    effectiveResonantBlock w R h C D x y E s *ᵥ trialWavePair even =
      (E : ℂ) • trialWavePair even := by
  have ha := effectiveResonantBlock_even_odd w R h C D x y E s
  cases even
  · have hE : E = pairDiagonal w R h C D x y E s - pairCrossing w R h C D x y E s := by
      simp only [standingWaveEquation,trialParity,Bool.false_eq_true,ite_false,neg_one_mul] at he
      linarith only [he]
    simp only [trialWavePair,Bool.false_eq_true,ite_false,oddWavePair,Matrix.mulVec_smul]
    rw [ha.2,← hE,smul_comm]
  · have hE : E = pairDiagonal w R h C D x y E s + pairCrossing w R h C D x y E s := by
      simp only [standingWaveEquation,trialParity,ite_true,one_mul] at he
      linarith only [he]
    simp only [trialWavePair,ite_true,evenWavePair,Matrix.mulVec_smul]
    rw [ha.1,← hE,smul_comm]

/-- Along the actual tuned energy the normalized wave has exact parity
and the pointwise uniform proximity and residual bounds in (3.7). -/
theorem normalized_standing_wave_trial (α : ℝ) (hα : Irrational α) (R : ℤ)
    (h : ℕ) (hh : 0 < h) (C D x y : ℝ) (hC : C ≠ 0) (even : Bool)
    (e : ℝ → ℝ) (he₀ : e 0 = rowFreeEnergy (Real.pi*α) R h C 0) (hc : ContinuousAt e 0)
    (he : ∀ᶠ s in 𝓝 (0:ℝ),
      standingWaveEquation (Real.pi*α) R h C D x y (trialParity even) (s,e s) = 0) :
    let w := Real.pi*α
    let k := harmonicMomentum w R h h
    let f (s : ℝ) := guardedStandingWave w R h C D x y (e s) s (trialWavePair even)
    (∀ s j, f s (-j) = (trialParity even : ℂ)*f s j) ∧
      ∃ K L : ℝ, 0 ≤ K ∧ 0 ≤ L ∧ ∀ᶠ s in 𝓝 (0:ℝ), ∀ j : ℤ,
        ‖f s j - freeStandingWave even k j‖ ≤ K*|s| ∧
        ‖diagonalRowAction α (restoringHops C D x y s) 0 (f s) j - (e s : ℂ)*f s j‖ ≤
          L*|s|^(h+2) := by
  dsimp only
  let w := Real.pi*α
  let E₀ := rowFreeEnergy w R h C 0
  let f (s : ℝ) := guardedStandingWave w R h C D x y (e s) s (trialWavePair even)
  refine ⟨fun s j => guardedStandingWave_reflect w R h C D x y (e s) s _ _
    (trialWavePair_reflect even) j,?_⟩
  obtain ⟨K,hK,hk⟩ := guardedStandingWave_near_pair α hα R h C D x y hC (trialWavePair even)
  obtain ⟨L,hL,hl⟩ := guardedStandingWave_uniform_residual α hα R h hh C D x y hC (trialWavePair even)
  have hcomp : Tendsto (fun s : ℝ => (e s,s)) (𝓝 0) (𝓝 (E₀,(0:ℝ))) := by
    rw [← show e 0 = E₀ from he₀]
    exact hc.prodMk continuousAt_id
  refine ⟨K,L,hK,hL,?_⟩
  filter_upwards [he,hcomp.eventually hk,hcomp.eventually hl] with s hs hp hr
  intro j
  exact ⟨by simpa only [pairWave_trialWavePair] using hp j,
    hr (trialWavePair_eigen w R h C D x y (e s) s even hs) j⟩

#print axioms normalized_standing_wave_trial

def labelledPositiveMomentum (α : ℝ) (n m : ℤ) : ℝ :=
  Real.pi * (1 - ((n : ℝ)+(m : ℝ)*α))

/-- The terminal harmonic carries +k if m is negative, and -k
modulo the integer-site reciprocal period if m is positive. -/
theorem labelled_terminalMomentum_wave (α : ℝ) (n m j : ℤ) :
    let R : ℤ := 1-n
    let h := m.natAbs
    let k := labelledPositiveMomentum α n m
    wave (harmonicMomentum (Real.pi*α) R h h) j =
      wave (if m ≤ 0 then k else -k) j := by
  dsimp only
  let k := labelledPositiveMomentum α n m
  let κ := harmonicMomentum (Real.pi*α) (1-n) m.natAbs m.natAbs
  change wave κ j = wave (if m ≤ 0 then k else -k) j
  by_cases hm : m ≤ 0
  · rw [ite_eq_left hm]
    congr 1
    have ha : (m.natAbs : ℤ) = -m := by omega
    have hr : (m.natAbs : ℝ) = -(m : ℝ) := by simpa only [Int.cast_natCast,Int.cast_neg] using congrArg (fun z : ℤ => (z : ℝ)) ha
    unfold κ k harmonicMomentum labelledPositiveMomentum
    simp only [Int.cast_sub,Int.cast_one,Int.cast_natCast,hr]
    ring
  · rw [ite_eq_right hm]
    have ha : (m.natAbs : ℤ) = m := by omega
    have hr : (m.natAbs : ℝ) = (m : ℝ) := by simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z : ℝ)) ha
    have hκ : κ = -k + ((1-n : ℤ) : ℝ)*(2*Real.pi) := by
      unfold κ k harmonicMomentum labelledPositiveMomentum
      simp only [Int.cast_sub,Int.cast_one,Int.cast_natCast,hr]
      ring
    rw [wave,wave,hκ,show (-k + ((1-n : ℤ) : ℝ)*(2*Real.pi))*(j : ℝ) =
      (-k)*(j : ℝ)+(((1-n)*j : ℤ) : ℝ)*(2*Real.pi) by push_cast; ring]
    rw [Reflection.phase_add,Reflection.phase_int_twopi,mul_one]

#print axioms labelled_terminalMomentum_wave

def labelledTrialScale (even : Bool) (m : ℤ) : ℂ :=
  if even = true ∨ m ≤ 0 then 1 else -1

theorem labelledTrialScale_norm (even : Bool) (m : ℤ) : ‖labelledTrialScale even m‖ = 1 := by
  unfold labelledTrialScale
  split_ifs <;> simp

theorem freeStandingWave_at_label (α : ℝ) (n m j : ℤ) (even : Bool) :
    let κ := harmonicMomentum (Real.pi*α) (1-n) m.natAbs m.natAbs
    labelledTrialScale even m * freeStandingWave even κ j =
      freeStandingWave even (labelledPositiveMomentum α n m) j := by
  dsimp only
  let κ := harmonicMomentum (Real.pi*α) (1-n) m.natAbs m.natAbs
  let k := labelledPositiveMomentum α n m
  have hWave : wave κ j = wave (if m ≤ 0 then k else -k) j :=
    labelled_terminalMomentum_wave α n m j
  have hw (t : ℝ) : wave t j = (Real.cos (t*(j : ℝ)) : ℂ) + (Real.sin (t*(j : ℝ)) : ℂ)*Complex.I :=
    Complex.exp_ofReal_mul_I _
  by_cases hm : m ≤ 0
  · rw [ite_eq_left hm,hw,hw] at hWave
    have hre := congrArg Complex.re hWave
    have him := congrArg Complex.im hWave
    simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,add_zero] at hre
    simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,mul_one,mul_zero,zero_add,add_zero] at him
    change labelledTrialScale even m * freeStandingWave even κ j = freeStandingWave even k j
    cases even <;> simp only [labelledTrialScale,hm,freeStandingWave,ite_true,ite_false,
      Bool.false_eq_true,false_or,true_or,one_mul,← hre,← him]
  · rw [ite_eq_right hm,hw,hw,neg_mul,Real.cos_neg,Real.sin_neg] at hWave
    have hre := congrArg Complex.re hWave
    have him := congrArg Complex.im hWave
    simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,add_zero] at hre
    simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,mul_one,mul_zero,zero_add,add_zero] at him
    change labelledTrialScale even m * freeStandingWave even κ j = freeStandingWave even k j
    cases even <;> simp only [labelledTrialScale,hm,freeStandingWave,ite_true,ite_false,
      Bool.false_eq_true,false_or,true_or,one_mul,neg_one_mul,neg_neg,Complex.ofReal_neg,hre,him]

private theorem diagonalRowAction_const_mul (α : ℝ) (t : Hoppings)
    (q : ℂ) (f : ℤ → ℂ) (j : ℤ) :
    diagonalRowAction α t 0 (fun i => q*f i) j = q*diagonalRowAction α t 0 f j := by
  unfold diagonalRowAction
  ring

/-- The normalized trial waves in the label convention of the paper:
the odd carrier is -sin(k j) with k=π(1-N), for either sign of m. -/
theorem labelled_standing_wave_trial (α : ℝ) (hα : Irrational α) (n m : ℤ)
    (hh : 0 < m.natAbs) (C D x y : ℝ) (hC : C ≠ 0) (even : Bool)
    (e : ℝ → ℝ)
    (he₀ : e 0 = rowFreeEnergy (Real.pi*α) (1-n) m.natAbs C 0) (hc : ContinuousAt e 0)
    (he : ∀ᶠ s in 𝓝 (0:ℝ), standingWaveEquation (Real.pi*α) (1-n) m.natAbs C D x y
      (trialParity even) (s,e s) = 0) :
    let w := Real.pi*α
    let k := labelledPositiveMomentum α n m
    let f (s : ℝ) (j : ℤ) := labelledTrialScale even m *
      guardedStandingWave w (1-n) m.natAbs C D x y (e s) s (trialWavePair even) j
    (∀ s j, f s (-j) = (trialParity even : ℂ)*f s j) ∧
      ∃ K L : ℝ, 0 ≤ K ∧ 0 ≤ L ∧ ∀ᶠ s in 𝓝 (0:ℝ), ∀ j : ℤ,
        ‖f s j - freeStandingWave even k j‖ ≤ K*|s| ∧
        ‖diagonalRowAction α (restoringHops C D x y s) 0 (f s) j - (e s : ℂ)*f s j‖ ≤
          L*|s|^(m.natAbs+2) := by
  dsimp only
  let w := Real.pi*α
  let h := m.natAbs
  let R := 1-n
  let k := labelledPositiveMomentum α n m
  let κ := harmonicMomentum w R h h
  let q := labelledTrialScale even m
  let f (s : ℝ) := guardedStandingWave w R h C D x y (e s) s (trialWavePair even)
  obtain ⟨hp,K,L,hK,hL,hb⟩ := normalized_standing_wave_trial α hα R h hh C D x y hC even e he₀ hc he
  refine ⟨?_,K,L,hK,hL,?_⟩
  · intro s j
    change q*f s (-j) = (trialParity even : ℂ)*(q*f s j)
    rw [show f s (-j) = (trialParity even : ℂ)*f s j from hp s j]
    ring
  filter_upwards [hb] with s hs
  intro j
  have hf : q*freeStandingWave even κ j = freeStandingWave even k j :=
    freeStandingWave_at_label α n m j even
  change ‖q*f s j - freeStandingWave even k j‖ ≤ _ ∧
    ‖diagonalRowAction α (restoringHops C D x y s) 0 (fun i => q*f s i) j -
      (e s : ℂ)*(q*f s j)‖ ≤ _
  rw [← hf,← mul_sub,diagonalRowAction_const_mul,mul_left_comm (e s : ℂ),← mul_sub]
  simp only [norm_mul,show ‖q‖ = 1 from labelledTrialScale_norm even m,one_mul]
  exact hs j

#print axioms labelled_standing_wave_trial

end ExtendedHarper
