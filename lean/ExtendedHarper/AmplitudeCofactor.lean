import ExtendedHarper.LeadingCoefficient
import ExtendedHarper.IntervalSchur

/-! The forward entry of the effective matrix (3.3) at the free crossing (Lemma 3.1,
Step 2). Its numerator is the product of the forward crossings at the midpoint angles,
and its denominator is the determinant of the intermediate segment `{1, …, h-1}` of the
free harmonic matrix, not that of the whole guard. -/

noncomputable section
namespace ExtendedHarper
open Finset Filter
open scoped BigOperators Matrix Topology

/-- The exact quotient after extracting the forward power of the perturbation. -/
def forwardQuotient (α C y s t : ℝ) (R : ℤ) (h : ℕ) (u v : ℂ) (E : ℝ) : ℂ :=
  (∏ j : Fin h, pathForward α y t R h u v (j.val : ℤ)) /
    (interiorDetMatrix α C y s t R 1 h (h-1) u v (E : ℂ)).det

theorem effectivePair_forward_eq_power_mul_quotient (α C y s t : ℝ) (R : ℤ)
    (h : ℕ) (hh : 0 < h) (u v : ℂ) (E : ℝ)
    (hu : IsUnit (guardDetuning α C y s t R h u v E)) :
    effectivePair α C y s t R h u v E 1 0 =
      (s : ℂ)^h * forwardQuotient α C y s t R h u v E := by
  let I := openingInterval h
  have hU : IsUnit (intervalDetuning α C y s t R h u v E I) := hu
  rw [← intervalEffectivePair_openingInterval α C y s t R h u v E,
    intervalEffectivePair_forward_quotient α C y s t R h hh u v E I hU,
    forwardQuotient, mul_div_assoc]

theorem forwardQuotient_free_denominator (α C y : ℝ) (R : ℤ) (h : ℕ)
    (u v : ℂ) :
    let E₀ := rowFreeEnergy (Real.pi*α) R h C 0
    (interiorDetMatrix α C y 0 0 R 1 h (h-1) u v (E₀ : ℂ)).det =
      ((∏ j ∈ range (h-1),
         (E₀ - rowFreeEnergy (Real.pi*α) R h C ((j : ℤ)+1))) : ℝ) := by
  dsimp only
  rw [interiorDetMatrix_at_zero, Matrix.det_diagonal,
    Fin.prod_univ_eq_prod_range (fun j =>
      (rowFreeEnergy (Real.pi*α) R h C 0 : ℂ) -
        (rowFreeEnergy (Real.pi*α) R h C (1+(j : ℤ)) : ℂ)) (h-1)]
  push_cast
  simp [add_comm]

theorem forwardQuotient_free_denominator_ne_zero (α : ℝ) (hα : Irrational α)
    (C y : ℝ) (hC : C ≠ 0) (R : ℤ) (h : ℕ) (u v : ℂ) :
    (interiorDetMatrix α C y 0 0 R 1 h (h-1) u v
      (rowFreeEnergy (Real.pi*α) R h C 0 : ℂ)).det ≠ 0 := by
  apply isUnit_iff_ne_zero.mp
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply interiorDetMatrix_free_isUnit α hα C y hC
  intro j
  have hj := j.isLt
  omega

private theorem pathForward_at_free_midpoint (α y : ℝ) (R : ℤ) (h j : ℕ)
    (u v : ℂ) :
    pathForward α y 0 R h u v (j : ℤ) =
      Reflection.markFactor u v y (Reflection.midpointAngle (Real.pi*α) R h j) := by
  unfold pathForward pathMomentum harmonicMomentum Reflection.midpointAngle
  push_cast
  congr 1
  ring

/-- Lemma 3.1, Step 2, at the free crossing: the normalised forward entry of the
effective matrix (3.3) is the coefficient `A` of (3.2), for either ordering of the
roots. -/
theorem forwardQuotient_free_eq_leadingAmplitude (α : ℝ)
    (n m : ℤ) (C D x y : ℝ)
    (u v : ℂ) (hs : u+v = (x : ℂ)) (hp : u*v = ((C*D : ℝ) : ℂ)) :
    let h := m.natAbs
    let R := 1-n
    let E₀ := rowFreeEnergy (Real.pi*α) R h C 0
    forwardQuotient α C y 0 0 R h u v E₀ =
      (leadingAmplitude α n m C D x y : ℂ) := by
  dsimp only [forwardQuotient]
  rw [forwardQuotient_free_denominator,
    leadingAmplitude_eq_product α n m C D x y u v hs hp]
  simp_rw [pathForward_at_free_midpoint]
  unfold leadingNumerator leadingDenominator
  rw [Fin.prod_univ_eq_prod_range (fun j : ℕ => Reflection.markFactor u v y
    (Reflection.midpointAngle (Real.pi*α) (1-n) m.natAbs j)) m.natAbs]

private theorem forwardQuotient_continuousAt_free (α : ℝ) (hα : Irrational α)
    (C y : ℝ) (hC : C ≠ 0) (R : ℤ) (h : ℕ) (u v : ℂ) :
    let E₀ := rowFreeEnergy (Real.pi*α) R h C 0
    ContinuousAt (fun q : CrossingVariables =>
      forwardQuotient α C y q.1 q.2.2 R h u v q.2.1) (0,(E₀,0)) := by
  let p : CrossingVariables := (0,(rowFreeEnergy (Real.pi*α) R h C 0,0))
  let N (q : CrossingVariables) :=
    ∏ j : Fin h, pathForward α y q.2.2 R h u v (j.val : ℤ)
  let A (q : CrossingVariables) :=
    interiorDetMatrix α C y q.1 q.2.2 R 1 h (h-1) u v (q.2.1 : ℂ)
  have hN : ContinuousAt N p := by
    apply AnalyticAt.continuousAt (𝕜 := ℝ)
    refine Finset.analyticAt_fun_prod _ fun j _ => ?_
    have hθ : AnalyticAt ℝ (fun q : CrossingVariables =>
        pathMomentum α R h q.2.2 j.val + Real.pi*α) p := by
      unfold pathMomentum
      exact (analyticAt_const.add
        (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).analyticAt p)).add analyticAt_const
    have hphase : AnalyticAt ℝ (fun q : CrossingVariables =>
        Reflection.phase (pathMomentum α R h q.2.2 j.val + Real.pi*α)) p := by
      unfold Reflection.phase
      have he : AnalyticAt ℝ Complex.exp
          ((pathMomentum α R h p.2.2 j.val + Real.pi*α : ℝ) * Complex.I) :=
        (analyticAt_cexp).restrictScalars
      exact AnalyticAt.comp (f := fun q : CrossingVariables =>
        ((pathMomentum α R h q.2.2 j.val + Real.pi*α : ℝ) : ℂ) * Complex.I) he
        (((Complex.ofRealCLM.analyticAt _).comp hθ).mul analyticAt_const)
    unfold pathForward Reflection.markFactor
    exact (analyticAt_const.add (analyticAt_const.mul hphase)).add
      (analyticAt_const.div hphase (Reflection.phase_ne_zero _))
  have hA (i j : Fin (h-1)) : AnalyticAt ℝ (fun q => A q i j) p := by
    let a := guardMiddle h i
    let b := guardMiddle h j
    have he : (fun q => A q i j) = fun q : CrossingVariables =>
        guardDetuning α C y q.1 q.2.2 R h u v q.2.1 a b := by
      funext q
      dsimp only [A]
      rw [← guardMiddle_detuning]
      rfl
    rw [he]
    have hcoe : AnalyticAt ℝ (fun q : CrossingVariables => (q.2.1 : ℂ)) p :=
      ((Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).analyticAt p
    simp only [guardDetuning, Matrix.sub_apply, Matrix.of_apply, Matrix.scalar_apply]
    apply AnalyticAt.sub _ (harmonicEntry_analyticAt α C y R h u v a.val b.val p)
    by_cases hab : a = b
    · simpa only [hab, Matrix.diagonal_apply_eq] using hcoe
    · simpa only [Matrix.diagonal_apply_ne _ hab] using
        (analyticAt_const : AnalyticAt ℝ (fun _ : CrossingVariables => (0 : ℂ)) p)
  have hd : ContinuousAt (fun q => (A q).det) p := by
    apply AnalyticAt.continuousAt (𝕜 := ℝ)
    simp only [Matrix.det_apply']
    exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul
      (Finset.analyticAt_fun_prod _ fun i _ => hA (σ i) i)
  exact hN.div hd (forwardQuotient_free_denominator_ne_zero α hα C y hC R h u v)

/-- The normalized physical Schur entry tends to the signed amplitude
along every approach to the free crossing with nonzero perturbation. -/
theorem effectivePair_forward_normalized_tendsto (α : ℝ) (hα : Irrational α)
    (n m : ℤ) (hh : 0 < m.natAbs) (C D x y : ℝ) (hC : C ≠ 0)
    (u v : ℂ) (hs : u+v = (x : ℂ)) (hp : u*v = ((C*D : ℝ) : ℂ)) :
    let h := m.natAbs
    let R := 1-n
    let E₀ := rowFreeEnergy (Real.pi*α) R h C 0
    Tendsto (fun q : CrossingVariables =>
      effectivePair α C y q.1 q.2.2 R h u v q.2.1 1 0 / (q.1 : ℂ)^h)
      (𝓝[{q : CrossingVariables | q.1 ≠ 0}] (0,(E₀,0)))
      (𝓝 (leadingAmplitude α n m C D x y : ℂ)) := by
  dsimp only
  have hc := forwardQuotient_continuousAt_free α hα C y hC (1-n) m.natAbs u v
  dsimp only at hc
  have ht := tendsto_nhdsWithin_of_tendsto_nhds hc.tendsto
      (s := {q : CrossingVariables | q.1 ≠ 0})
  rw [forwardQuotient_free_eq_leadingAmplitude α n m C D x y u v hs hp] at ht
  apply ht.congr'
  have hu := (guardDetuning_eventually_unit α hα C y hC (1-n) m.natAbs u v)
    |>.filter_mono (nhdsWithin_le_nhds (s := {q : CrossingVariables | q.1 ≠ 0}))
  filter_upwards [hu, self_mem_nhdsWithin] with q hq hn
  rw [effectivePair_forward_eq_power_mul_quotient _ _ _ _ _ _ _ hh _ _ _ hq,
    mul_comm ((q.1 : ℂ)^m.natAbs), mul_div_cancel_right₀]
  exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hn)

end ExtendedHarper
