import ExtendedHarper.AnalyticJointLyapunovContinuity
import ExtendedHarper.TransferParameterContinuity

/-! Applying the general fixed-strip Jitomirskaya–Marx theorem to the
actual undivided Harper transfer in the manuscript's rational limit. -/

noncomputable section
namespace ExtendedHarper
open Filter Topology Set
open scoped Matrix Matrix.Norms.L2Operator
set_option maxHeartbeats 1100000

theorem undividedTransfer_entire_matrix (C D x y s α : ℝ) (E : ℂ) :
    AnalyticOnNhd ℂ (undividedJacobiTransfer C D x y s α E) univ := by
  let l : (Fin 2 → Fin 2 → ℂ) →ₗ[ℂ] TransferMatrix := LinearMap.id
  let L : (Fin 2 → Fin 2 → ℂ) →L[ℂ] TransferMatrix := ⟨l,l.continuous_of_finiteDimensional⟩
  intro t ht
  have hf : AnalyticAt ℂ (fun w : ℂ => fun i j : Fin 2 =>
      undividedJacobiTransfer C D x y s α E w i j) t :=
    analyticAt_pi_iff.mpr (fun i => analyticAt_pi_iff.mpr (fun j =>
      undividedJacobiTransfer_entire C D x y s α E i j t ht))
  exact (L.analyticAt _).comp hf

theorem physical_jm_continuousAt {C : ℝ} (hC : 0 < C) (D x y s : ℝ)
    (p : ℝ × ℂ) (hirr : Irrational p.1) :
    ContinuousAt (fun q : ℝ × ℂ => undividedLyapunov hC D x y s q.1 q.2) p := by
  let F (q : ℝ × ℂ) := undividedJacobiTransfer C D x y s q.1 q.2
  let l : ℝ := -1
  let r : ℝ := 1
  have hl : l < 0 := by norm_num [l]
  have hr : 0 < r := by norm_num [r]
  have hc : Continuous (Function.uncurry F) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact continuous_undividedTransfer_entry C D x y s i j
  have hF (q : ℝ × ℂ) : AnalyticOnNhd ℂ (F q) (analyticDetStrip l r) :=
    (undividedTransfer_entire_matrix C D x y s q.1 q.2).mono (subset_univ _)
  have hper (q : ℝ × ℂ) (z : ℂ) (_ : z ∈ analyticDetStrip l r) :
      F q (z+(PhasePeriod : ℂ)) = F q z :=
    undividedJacobiTransfer_add_period C D x y s q.1 q.2 z
  obtain ⟨φ,hφ⟩ := (undividedCircleTransfer_det_ae_ne_zero hC D x y s p.1 p.2).exists
  obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective φ
  have hnon : ∃ z ∈ analyticDetStrip l r, (F p z).det ≠ 0 := by
    refine ⟨(t : ℂ),by simpa [analyticDetStrip] using And.intro hl hr,?_⟩
    simpa only [undividedCircleTransfer_repr] using hφ
  have hjm := jm_theorem_2_19_fixedStrip hl hr F Prod.fst hc.continuousOn
    continuous_fst hirr hF hper hnon
  have heq (q : ℝ × ℂ) :
      analyticShiftLyapunov (F q) (PhasePeriod*q.1) 0 (hper q) =
        undividedLyapunov hC D x y s q.1 q.2 := by
    have h0 : (0 : ℝ) ∈ Ioo l r := ⟨hl,hr⟩
    unfold analyticShiftLyapunov
    rw [dite_eq_left h0]
    have hA : analyticShiftCircleTransfer (F q) 0 h0 (hper q) =
        undividedCircleTransfer C D x y s q.1 q.2 := by
      funext ψ
      obtain ⟨v,rfl⟩ := QuotientAddGroup.mk_surjective ψ
      rw [analyticShiftCircleTransfer_repr,undividedCircleTransfer_repr]
      simp [F]
    have hω : ((PhasePeriod*q.1 : ℝ) : AddCircle PhasePeriod) = longitudinalRotation q.1 1 := by
      simp [longitudinalRotation, PhasePeriod]
    rw [hA,hω]
    exact (tendsto_undividedLyapunov hC D x y s q.1 q.2).limUnder_eq
  simpa only [heq] using hjm

#print axioms physical_jm_continuousAt
end ExtendedHarper
