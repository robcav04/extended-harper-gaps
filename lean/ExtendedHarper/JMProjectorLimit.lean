import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import ExtendedHarper.JMRegularProjectors
import ExtendedHarper.AnalyticDetSquareRoot

/-! The real-circle limit of the bounded analytic periodic projectors. The uniform strip
bound is a hypothesis. -/

noncomputable section
namespace ExtendedHarper

open Filter Set Metric
open scoped BoundedContinuousFunction Topology Matrix Matrix.Norms.L2Operator
local notation "𝕋" => AddCircle PhasePeriod

private theorem projector_real_circle_equicontinuous
    (P : ℕ → 𝕋 → TransferMatrix) (Pₐ : ℕ → ℂ → TransferMatrix)
    (r M : ℝ) (hr : 0 < r) (hM : 0 ≤ M)
    (hol : ∀ n, DifferentiableOn ℂ (Pₐ n) (analyticDetStrip (-r) r))
    (hb : ∀ n z, z ∈ analyticDetStrip (-r) r → ‖Pₐ n z‖ ≤ M)
    (hreal : ∀ n (x : ℝ), Pₐ n (x : ℂ) = P n (x : 𝕋)) :
    Equicontinuous P := by
  intro p
  rw [Metric.equicontinuousAt_iff]
  intro ε hε
  let L := 2*M/r
  have hL : 0 ≤ L := by dsimp [L]; positivity
  refine ⟨min r (ε/(L+1)),lt_min hr (div_pos hε (by linarith)),?_⟩
  intro q hq n
  let θ : Real.Angle := q-p
  let d := θ.toReal
  let p' : Real.Angle := p
  let x := p'.toReal
  have hd₀ : (d : 𝕋) = q-p := Real.Angle.coe_toReal θ
  have hx₀ : (x : 𝕋) = p := Real.Angle.coe_toReal p'
  have hda : |d| = dist q p := by
    have hπ : |d| ≤ Real.pi := Real.Angle.abs_toReal_le_pi θ
    have hn : ‖(d : 𝕋)‖ = |d| := by
      apply (AddCircle.norm_coe_eq_abs_iff (p := PhasePeriod) (by dsimp [PhasePeriod]; positivity)).mpr
      simpa only [PhasePeriod, abs_of_pos (show 0 < 2 * Real.pi by positivity),
        mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using hπ
    rw [hd₀,← dist_eq_norm] at hn
    exact hn.symm
  have hy₀ : ((x+d : ℝ) : 𝕋) = q := by rw [AddCircle.coe_add,hx₀,hd₀]; abel 
  have hball : ball (x : ℂ) r ⊆ analyticDetStrip (-r) r := by
    intro z hz
    have hi : |z.im| ≤ ‖z-(x : ℂ)‖ := by
      simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using Complex.abs_im_le_norm (z-(x : ℂ))
    have hzr : ‖z-(x : ℂ)‖ < r := by rwa [mem_ball,dist_eq_norm] at hz
    exact abs_lt.mp (hi.trans_lt hzr)
  have hP₀ : ‖Pₐ n (x : ℂ)‖ ≤ M := hb n _ (by simp [analyticDetStrip,hr])
  have hmaps : MapsTo (Pₐ n) (ball (x : ℂ) r) (closedBall (Pₐ n (x : ℂ)) (2*M)) := by
    intro z hz
    rw [mem_closedBall,dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith [hb n z (hball hz)])
  have hz₁ : dist (((x+d : ℝ) : ℂ)) (x : ℂ) = |d| := by
    rw [dist_eq_norm,← Complex.ofReal_sub,add_sub_cancel_left,Complex.norm_real,Real.norm_eq_abs]
  have hy : (((x+d : ℝ) : ℂ)) ∈ ball (x : ℂ) r := by
    rw [mem_ball,hz₁,hda]
    exact hq.trans_le (min_le_left _ _)
  have hloc := Complex.dist_le_div_mul_dist_of_mapsTo_ball (hol n |>.mono hball) hmaps hy
  rw [hreal n (x+d),hreal n x,hy₀,hx₀,hz₁,hda] at hloc
  rw [dist_comm (P n p) (P n q)]
  have hq' : dist q p < ε/(L+1) := hq.trans_le (min_le_right _ _)
  have hh := (lt_div_iff₀ (by linarith : 0 < L+1)).mp hq'
  exact hloc.trans_lt (by
    change L * dist q p < ε
    linarith [dist_nonneg (x := q) (y := p)])

private theorem projector_uniform_subseq (P : ℕ → 𝕋 → TransferMatrix)
    (M : ℝ) (hM : ∀ n p, ‖P n p‖ ≤ M) (heq : Equicontinuous P) :
    ∃ (G : C(𝕋, TransferMatrix)) (σ : ℕ → ℕ), StrictMono σ ∧
      TendstoUniformly (fun n => P (σ n)) G atTop := by
  let : Fact (0 < PhasePeriod) := phasePeriod_pos
  let : ProperSpace TransferMatrix := FiniteDimensional.proper ℂ TransferMatrix
  let Pc (n : ℕ) : 𝕋 →ᵇ TransferMatrix :=
    BoundedContinuousFunction.mkOfCompact ⟨P n,heq.continuous n⟩
  let X : Set (𝕋 →ᵇ TransferMatrix) := range Pc
  have hX : IsCompact (closure X) := by
    apply BoundedContinuousFunction.arzela_ascoli (closedBall 0 M) (isCompact_closedBall _ _)
    · rintro f p ⟨n,rfl⟩
      rw [mem_closedBall,dist_zero_right]
      change ‖P n p‖ ≤ M
      exact hM n p
    · intro p
      rw [Metric.equicontinuousAt_iff]
      intro ε hε
      obtain ⟨δ,hδ,hmod⟩ := (Metric.equicontinuousAt_iff.mp (heq p)) ε hε
      refine ⟨δ,hδ,?_⟩
      rintro q hq ⟨f,⟨n,rfl⟩⟩
      exact hmod q hq n
  obtain ⟨G,_,σ,hσ,hG⟩ := hX.tendsto_subseq (fun n => subset_closure (mem_range_self n))
  exact ⟨G.toContinuousMap,σ,hσ,BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hG⟩

/-- In dimension two an idempotent of trace one and its complement both
have rank one. Use the rank–nullity statement, not eigenvector choices. -/
theorem jmProjector_rank_one (P : TransferMatrix) (hi : P*P=P) (ht : P.trace=1) :
    P.rank = 1 ∧ (1-P).rank = 1 := by
  have core (A : TransferMatrix) (ha : A*A=A) (ht : A.trace=1) : A.rank = 1 := by
    have ha₀ : A ≠ 0 := by
      intro he
      rw [he,Matrix.trace_zero] at ht
      norm_num at ht
    have ha₁ : A ≠ 1 := by
      intro he
      rw [he] at ht
      norm_num [Matrix.trace_one] at ht
    let Aₗ := A.mulVecLin
    have hinj : Function.Injective (fun M : TransferMatrix => M.mulVecLin) := Matrix.toLin'.injective
    have hAId : Aₗ.comp Aₗ = Aₗ := by rw [← Matrix.mulVecLin_mul,ha]
    have hker : LinearMap.ker Aₗ ≠ ⊥ := by
      intro he
      have hij := LinearMap.ker_eq_bot.mp he
      apply ha₁
      apply hinj
      change Aₗ = (1 : TransferMatrix).mulVecLin
      rw [Matrix.mulVecLin_one]
      apply LinearMap.ext
      intro v
      have he' := congrArg (fun L : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) => L v) hAId
      exact hij he'
    have hran : LinearMap.range Aₗ ≠ ⊥ := by
      intro he
      apply ha₀
      apply hinj
      change Aₗ = (0 : TransferMatrix).mulVecLin
      rw [Matrix.mulVecLin_zero]
      exact LinearMap.range_eq_bot.mp he
    have hr := Aₗ.finrank_range_add_finrank_ker
    rw [Module.finrank_pi, Fintype.card_fin] at hr
    have hk₀ : Module.finrank ℂ (LinearMap.ker Aₗ) ≠ 0 := fun he => hker (Submodule.finrank_eq_zero.mp he)
    have hr₀ : Module.finrank ℂ (LinearMap.range Aₗ) ≠ 0 := fun he => hran (Submodule.finrank_eq_zero.mp he)
    change Module.finrank ℂ (LinearMap.range Aₗ) = 1
    omega
  refine ⟨core P hi ht,core (1-P) ?_ ?_⟩
  · calc
      _ = 1-P-P+P*P := by noncomm_ring
      _ = _ := by rw [hi,sub_add_cancel]
  · rw [Matrix.trace_sub,ht]
    norm_num [Matrix.trace_one]

/-- Bounded analytically continued rational projections converge along
a subsequence on the real phase circle. The limit and its complement
remain invariant rank-one projections at the limiting rotation. -/
theorem jm_projector_limit
    (P : ℕ → 𝕋 → TransferMatrix) (Pₐ : ℕ → ℂ → TransferMatrix)
    (A : ℕ → 𝕋 → TransferMatrix) (A_lim : 𝕋 → TransferMatrix)
    (ω : ℕ → 𝕋) (ω_lim : 𝕋)
    (r M : ℝ) (hr : 0 < r) (hM : 0 ≤ M)
    (hol : ∀ n, DifferentiableOn ℂ (Pₐ n) (analyticDetStrip (-r) r))
    (hb : ∀ n z, z ∈ analyticDetStrip (-r) r → ‖Pₐ n z‖ ≤ M)
    (hreal : ∀ n (x : ℝ), Pₐ n (x : ℂ) = P n (x : 𝕋))
    (hA : ∀ p, Tendsto (fun n => A n p) atTop (𝓝 (A_lim p)))
    (hω : Tendsto ω atTop (𝓝 ω_lim))
    (hproj : ∀ n p, P n p * P n p = P n p)
    (htr : ∀ n p, (P n p).trace = 1)
    (hinv : ∀ n p, A n p * P n p = P n (p+ω n) * A n p) :
    ∃ (G : C(𝕋, TransferMatrix)) (σ : ℕ → ℕ), StrictMono σ ∧
      TendstoUniformly (fun n => P (σ n)) G atTop ∧
      ∀ p, ‖G p‖ ≤ M ∧ G p * G p = G p ∧
        (1-G p)*(1-G p) = 1-G p ∧ (G p).rank = 1 ∧ (1-G p).rank = 1 ∧
        A_lim p * G p = G (p+ω_lim) * A_lim p ∧
        A_lim p * (1-G p) = (1-G (p+ω_lim)) * A_lim p := by
  have hb₀ (n : ℕ) (p : 𝕋) : ‖P n p‖ ≤ M := by
    let p' : Real.Angle := p
    have hp : (p'.toReal : 𝕋) = p := Real.Angle.coe_toReal p'
    rw [← hp,← hreal]
    exact hb n _ (by simp [analyticDetStrip,hr])
  obtain ⟨G,σ,hσ,hG⟩ := projector_uniform_subseq P M hb₀
    (projector_real_circle_equicontinuous P Pₐ r M hr hM hol hb hreal)
  refine ⟨G,σ,hσ,hG,?_⟩
  intro p
  have hGp := hG.tendsto_at p
  have hpBound := le_of_tendsto hGp.norm (Eventually.of_forall fun n => hb₀ (σ n) p)
  have hi : G p * G p = G p := by
    have he : (fun n => P (σ n) p * P (σ n) p) = fun n => P (σ n) p :=
      funext (fun n => hproj _ _)
    have hpProd := hGp.mul hGp
    rw [he] at hpProd
    exact tendsto_nhds_unique hpProd hGp
  have hTrace : Continuous (Matrix.trace : TransferMatrix → ℂ) := by
    unfold Matrix.trace Matrix.diag
    exact continuous_finsetSum _ (fun i _ => (continuous_apply i).comp (continuous_apply i))
  have htrG : (G p).trace = 1 := by
    have ht := hTrace.continuousAt.tendsto.comp hGp
    change Tendsto (fun n => (P (σ n) p).trace) atTop (𝓝 (G p).trace) at ht
    simp_rw [htr] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  have hAσ := (hA p).comp hσ.tendsto_atTop
  have hωσ := hω.comp hσ.tendsto_atTop
  have hplus : Tendsto (fun n => p+ω (σ n)) atTop (𝓝 (p+ω_lim)) :=
    tendsto_const_nhds.add hωσ
  have hGplus := hG.tendsto_comp G.continuous.continuousAt hplus
  have hleft := hAσ.mul hGp
  have hright := hGplus.mul hAσ
  have he : (fun n => A (σ n) p * P (σ n) p) =
      fun n => P (σ n) (p+ω (σ n)) * A (σ n) p := funext (fun n => hinv (σ n) p)
  change Tendsto (fun n => A (σ n) p * P (σ n) p) atTop _ at hleft
  rw [he] at hleft
  have hInv : A_lim p * G p = G (p+ω_lim) * A_lim p := tendsto_nhds_unique hleft hright
  obtain ⟨hR,hRc⟩ := jmProjector_rank_one (G p) hi htrG
  refine ⟨hpBound,hi,?_,hR,hRc,hInv,?_⟩
  · calc
      _ = 1-G p-G p+G p*G p := by noncomm_ring
      _ = _ := by rw [hi,sub_add_cancel]
  · rw [mul_sub,sub_mul,mul_one,one_mul,hInv]

/-- Rational-period specialization. The one-step invariance comes
from the cyclic trace projector construction, and the rank survives the
irrational limit without selecting any eigenvector gauges. -/
theorem jm_periodProjector_limit
    (A : ℕ → JacobiCocycle) (A_lim : JacobiCocycle)
    (ω : ℕ → 𝕋) (ω_lim : 𝕋) (q : ℕ → ℕ)
    (hper : ∀ n, q n • ω n = 0)
    (hdet : ∀ n p, (A n p).det = 1)
    (htr : ∀ n p, 2 < ‖(jacobiCocycleProduct (A n) (ω n) (q n) p).trace‖)
    (Pₐ : ℕ → ℂ → TransferMatrix) (r M : ℝ) (hr : 0 < r) (hM : 0 ≤ M)
    (hol : ∀ n, DifferentiableOn ℂ (Pₐ n) (analyticDetStrip (-r) r))
    (hb : ∀ n z, z ∈ analyticDetStrip (-r) r → ‖Pₐ n z‖ ≤ M)
    (hreal : ∀ n (x : ℝ),
      Pₐ n (x : ℂ) = jmPeriodExpandingProjector (A n) (ω n) (q n) (x : 𝕋))
    (hA : ∀ p, Tendsto (fun n => A n p) atTop (𝓝 (A_lim p)))
    (hω : Tendsto ω atTop (𝓝 ω_lim)) :
    ∃ (G : C(𝕋, TransferMatrix)) (σ : ℕ → ℕ), StrictMono σ ∧
      TendstoUniformly (fun n => jmPeriodExpandingProjector (A (σ n)) (ω (σ n)) (q (σ n))) G atTop ∧
      ∀ p, ‖G p‖ ≤ M ∧ G p * G p = G p ∧
        (1-G p)*(1-G p) = 1-G p ∧ (G p).rank = 1 ∧ (1-G p).rank = 1 ∧
        A_lim p * G p = G (p+ω_lim) * A_lim p ∧
        A_lim p * (1-G p) = (1-G (p+ω_lim)) * A_lim p := by
  let P (n : ℕ) := jmPeriodExpandingProjector (A n) (ω n) (q n)
  have hdata (n : ℕ) (p : 𝕋) : (P n p).trace = 1 ∧ P n p * P n p = P n p := by
    let B := jacobiCocycleProduct (A n) (ω n) (q n) p
    have hd : B.det = 1 := by rw [jacobiCocycleProduct_det]; simp [hdet]
    obtain ⟨hℓ,ht⟩ := jmTraceExpandingRoot_spec (htr n p)
    obtain ⟨ht',_,hi⟩ := jmExpandingProjector_spec B hd ht hℓ
    exact ⟨ht',hi⟩
  apply jm_projector_limit P Pₐ A A_lim ω ω_lim r M hr hM hol hb hreal hA hω
    (fun n p => (hdata n p).2) (fun n p => (hdata n p).1)
  intro n p
  have hi := jmPeriodExpandingProjector_intertwines (A n) (ω n) (q n) (hper n) 1 p
  simpa only [jacobiCocycleProduct, zero_nsmul, add_zero, mul_one, one_nsmul] using hi

end ExtendedHarper
