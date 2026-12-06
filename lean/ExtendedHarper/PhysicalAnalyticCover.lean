import ExtendedHarper.AnalyticDetDoubleCover
import ExtendedHarper.PhysicalAnalyticNormalization
import ExtendedHarper.ShiftedAvalancheStep

/-! The physical shifted transfer with its holomorphic determinant-one
normalization, descended to the actual doubled phase circle. -/

noncomputable section
namespace ExtendedHarper
open Set
open scoped Matrix Matrix.Norms.L2Operator
local notation "𝕋" => AddCircle PhasePeriod
local notation "𝕋₂" => AddCircle (PhasePeriod+PhasePeriod)

/-- The lifted translation advances by the same distance (it is not doubled). -/
def analyticDetCoverRotation (α : ℝ) : 𝕋₂ :=
  ((PhasePeriod * α : ℝ) : 𝕋₂)

@[simp] theorem analyticDetDoubleCover_rotation (α : ℝ) :
    analyticDetDoubleCover PhasePeriod (analyticDetCoverRotation α) = longitudinalRotation α 1 := by
  simp [analyticDetCoverRotation, longitudinalRotation,PhasePeriod]

theorem physicalAnalyticCover_near_nonzero_shift {C : ℝ} (hC : 0 < C) (D x y s : ℝ) :
    ∃ δ > 0, ∀ γ : ℝ, 0 < |γ| → |γ| < δ → ∀ (α : ℝ) (E : ℂ),
      let A := shiftedCircleTransfer C D x y s α γ E
      ∃ l r : ℝ, γ ∈ Ioo l r ∧ ∃ H : ℂ → TransferMatrix,
        (∀ i j, AnalyticOnNhd ℂ (fun z => H z i j) (analyticDetStrip l r)) ∧
        (∀ z ∈ analyticDetStrip l r, (H z).det = 1) ∧
        ∃ B : 𝕋₂ → TransferMatrix,
          (∀ v : ℝ, B (v : 𝕋₂) = H ((v : ℂ)+(γ : ℂ)*Complex.I)) ∧
          analyticDetCoverLyapunov B (analyticDetCoverRotation α) =
            cocycleLyapunov (avalancheNormalize ∘ A) (longitudinalRotation α 1) := by
  obtain ⟨δ,hδ,hnorm⟩ := physicalAnalyticNormalization_near_nonzero_shift hC D x y s
  refine ⟨δ,hδ,?_⟩
  intro γ hγ hγδ α E
  let T := undividedJacobiTransfer C D x y s α E
  let A := shiftedCircleTransfer C D x y s α γ E
  obtain ⟨l,r,hγlr,g,_,hgs,hHa,hHdet,hHper,hprod⟩ := hnorm γ hγ hγδ α E
  let z (t : ℝ) : ℂ := (t : ℂ)+(γ : ℂ)*Complex.I
  have hz (t : ℝ) : z t ∈ analyticDetStrip l r := by
    simpa [z,analyticDetStrip,Complex.add_im,Complex.mul_im] using hγlr
  let H (w : ℂ) : TransferMatrix := (g w)⁻¹ • T w
  have hperiod : Function.Periodic (H ∘ z) (PhasePeriod+PhasePeriod) := by
    intro t
    have he : z (t+(PhasePeriod+PhasePeriod)) =
        z t+(PhasePeriod : ℂ)+(PhasePeriod : ℂ) := by simp [z]; ring
    simpa [Function.comp_def,he,H,T,PhasePeriod] using hHper (z t) (hz t)
  let B := hperiod.lift
  have hB (t : ℝ) : B (t : 𝕋₂) = H (z t) := Function.Periodic.lift_coe _ _
  refine ⟨l,r,hγlr,H,hHa,hHdet,B,hB,?_⟩
  rw [← analyticDetDoubleCover_rotation α]
  apply analyticDetCoverLyapunov_eq
  · have hD (φ : 𝕋) : (A φ).det ≠ 0 := by
      obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective φ
      have hv := hHdet (z t) (hz t)
      dsimp only [A]
      rw [shiftedCircleTransfer_repr]
      intro he
      change (T (z t)).det = 0 at he
      rw [Matrix.det_smul,he,mul_zero] at hv
      exact zero_ne_one hv
    exact continuous_avalancheNormalize_comp (continuous_shiftedCircleTransfer ..) hD
  · intro φ n
    obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective φ
    let w (j : ℕ) : ℝ := t + j • (PhasePeriod * α)
    let ω := analyticDetCoverRotation α
    have hω (j : ℕ) : ((t : 𝕋₂) + j • ω) = (w j : 𝕋₂) := by
      simp [w,ω,analyticDetCoverRotation]
    have hω' (j : ℕ) : analyticDetDoubleCover PhasePeriod (t : 𝕋₂) +
        j • analyticDetDoubleCover PhasePeriod ω = (w j : 𝕋) := by
      simpa only [map_add,map_nsmul,analyticDetDoubleCover_coe] using
        congrArg (analyticDetDoubleCover PhasePeriod) (hω j)
    rw [jacobiCocycleProduct_eq_analyticDetOrbitProduct]
    have hleft (m : ℕ) :
        analyticDetOrbitProduct B (fun j : ℕ => (t : 𝕋₂) + j • ω) m =
          analyticDetOrbitProduct H (z ∘ w) m := by
      induction m with
      | zero => rfl
      | succ m ih =>
        simp only [analyticDetOrbitProduct,ih,Function.comp_apply]
        rw [hω,hB]
    have hright (m : ℕ) :
        analyticDetOrbitProduct (avalancheNormalize ∘ A)
          (fun j : ℕ => analyticDetDoubleCover PhasePeriod (t : 𝕋₂) +
            j • analyticDetDoubleCover PhasePeriod ω) m =
          analyticDetOrbitProduct (avalancheNormalize ∘ T) (z ∘ w) m := by
      induction m with
      | zero => rfl
      | succ m ih =>
        simp only [analyticDetOrbitProduct]
        rw [ih]
        simp only [Function.comp_apply,hω',A,
          shiftedCircleTransfer_repr,z,T]
    change ‖analyticDetOrbitProduct B (fun j : ℕ => (t : 𝕋₂) + j • ω) n‖ =
      ‖analyticDetOrbitProduct (avalancheNormalize ∘ A)
        (fun j : ℕ => analyticDetDoubleCover PhasePeriod (t : 𝕋₂) +
          j • analyticDetDoubleCover PhasePeriod ω) n‖
    rw [hleft,hright]
    exact hprod (z ∘ w) (fun j => hz (w j)) n

#print axioms physicalAnalyticCover_near_nonzero_shift
end ExtendedHarper
