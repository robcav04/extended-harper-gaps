import ExtendedHarper.PositiveLyapunovContinuity
import ExtendedHarper.PhysicalAnalyticCover
import ExtendedHarper.CocycleNormalizedExponent
import ExtendedHarper.PhysicalJMJointContinuity

/-! Apply the checked positive continuity criterion to the manuscript
transfer on nonzero shifts, and undo determinant normalization. -/

noncomputable section
namespace ExtendedHarper
open MeasureTheory Filter Topology Set
open scoped Matrix Matrix.Norms.L2Operator
local notation "𝕋" => AddCircle PhasePeriod
local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)
set_option maxHeartbeats 1400000

theorem shiftedLyapunov_nonzeroShift_continuousAt_of_pos {C : ℝ} (hC : 0 < C) (D x y s : ℝ) :
    ∃ δ > 0, ∀ γ : ℝ, 0 < |γ| → |γ| < δ → ∀ p : ℝ × ℂ, Irrational p.1 →
      cocycleDetLogMean (shiftedCircleTransfer C D x y s p.1 γ p.2)/2 <
        shiftedLyapunov C D x y s p.1 p.2 γ →
      ContinuousAt (fun q : ℝ × ℂ => shiftedLyapunov C D x y s q.1 q.2 γ) p := by
  obtain ⟨δ₁,hδ₁,hldt⟩ := shifted_normalized_large_deviation hC D x y s
  obtain ⟨δ₂,hδ₂,hD⟩ := transfer_det_ne_zero_punctured_strip_uniform hC D x y s
  obtain ⟨δ₃,hδ₃,hcover⟩ := physicalAnalyticCover_near_nonzero_shift hC D x y s
  refine ⟨min δ₁ (min δ₂ δ₃),lt_min hδ₁ (lt_min hδ₂ hδ₃),?_⟩
  intro γ hγ hγδ p hirr hp
  let Q := Metric.closedBall p 1
  have hQ : Q ∈ 𝓝 p := Metric.closedBall_mem_nhds _ zero_lt_one
  have hQc : IsCompact Q := isCompact_closedBall .. 
  have hγ₁ := hγδ.trans_le (min_le_left _ _)
  have hγ₂ := (hγδ.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
  have hγ₃ := (hγδ.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
  obtain ⟨K,hK,H,hH,c,hc,hdata⟩ := hldt γ hγ hγ₁ hQc
  let A (q : ℝ × ℂ) := shiftedCircleTransfer C D x y s q.1 γ q.2
  let ω (q : ℝ × ℂ) := longitudinalRotation q.1 1
  let F (q : ℝ × ℂ) := cocycleLyapunov (avalancheNormalize ∘ A q) (ω q)
  have hA : Continuous (Function.uncurry A) := continuous_shiftedCircleTransfer_joint C D x y s γ
  have hn (q : ℝ × ℂ) (φ : 𝕋) : (A q φ).det ≠ 0 := by
    obtain ⟨r,rfl⟩ := QuotientAddGroup.mk_surjective φ
    simpa only [A,shiftedCircleTransfer_repr] using hD q.1 q.2 r γ hγ hγ₂
  have hB : Continuous (Function.uncurry (fun q => avalancheNormalize ∘ A q)) :=
    continuous_avalancheNormalize_family hA (fun w => hn w.1 w.2)
  have hcor (q : ℝ × ℂ) :
      F q = shiftedLyapunov C D x y s q.1 q.2 γ - cocycleDetLogMean (A q)/2 :=
    cocycleLyapunov_avalancheNormalize _ _ (hA.comp (continuous_const.prodMk continuous_id)) (hn q)
  have hFp : 0 < F p := by rw [hcor]; exact sub_pos.mpr hp
  have hFc : ContinuousAt F p := positive_normalized_continuousAt A hQ hirr hK hH hc hA hn
    (fun z => shiftedCircleTransfer_polynomial C D x y s z.1 γ z.2) hB
    (fun z hz => (hdata z hz).2.2.1) (fun z hz => (hdata z hz).2.2.2) hFp
  -- For JM (2.12) the normalized exponent lives on the analytic doubled cover.
  -- The available LDT gives continuity of the equal finite-norm representation F.
  have hcover' (q : ℝ × ℂ) :
      ∃ B : AddCircle (PhasePeriod+PhasePeriod) → TransferMatrix,
        analyticDetCoverLyapunov B (analyticDetCoverRotation q.1) = F q := by
    obtain ⟨l,r,hγlr,H,hHa,hHdet,B,hBA,hEq⟩ := hcover γ hγ hγ₃ q.1 q.2
    exact ⟨B,hEq⟩
  choose B hEq using hcover'
  let G (q : ℝ × ℂ) := analyticDetCoverLyapunov (B q) (analyticDetCoverRotation q.1)
  have hGF : G = F := funext hEq
  have hGc : ContinuousAt G p := hGF.symm ▸ hFc
  have hd := (continuous_cocycleDetLogMean A hA hn).continuousAt (x := p)
  have he : (fun q : ℝ × ℂ => shiftedLyapunov C D x y s q.1 q.2 γ) =
      (fun q => G q+cocycleDetLogMean (A q)/2) := by
    rw [hGF]
    funext q
    rw [hcor,sub_add_cancel]
  rw [he]
  exact hGc.add (hd.div_const 2)

theorem continuousAt_undividedLyapunov_irrational {C : ℝ} (hC : 0 < C)
    (D x y s : ℝ) (p : ℝ × ℂ) (hirr : Irrational p.1) :
    ContinuousAt (fun q : ℝ × ℂ => undividedLyapunov hC D x y s q.1 q.2) p := by
  exact physical_jm_continuousAt hC D x y s p hirr

#print axioms continuousAt_undividedLyapunov_irrational
end ExtendedHarper
