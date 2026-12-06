import ExtendedHarper.ShiftedLyapunovConvexity
import ExtendedHarper.TransferParameterContinuity
import Mathlib.Topology.Semicontinuity.Defs

/-! The zero normalized exponent case of non-singular joint continuity
(Jitomirskaya–Marx, Remark 2.14). This does not use an avalanche or a
Diophantine hypothesis. -/

noncomputable section
namespace ExtendedHarper
open MeasureTheory Filter Set Topology
open scoped Matrix Matrix.Norms.L2Operator
local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)
set_option maxHeartbeats 1000000

section ContinuousFamily

variable {P : Type*} [TopologicalSpace P] [FirstCountableTopology P] [LocallyCompactSpace P]

def cocycleLyapunov (A : JacobiCocycle) (ω : AddCircle PhasePeriod) : ℝ :=
  limUnder atTop (fun n : ℕ => jacobiCocycleLogMean A ω n / n)

def cocycleDetLogMean (A : JacobiCocycle) : ℝ :=
  ∫ φ, Real.log ‖(A φ).det‖ ∂μ₀

private theorem continuous_logDet {P : Type*} [TopologicalSpace P]
    (B : P → TransferMatrix) (hB : Continuous B) (hD : ∀ p, (B p).det ≠ 0) :
    Continuous (fun p => Real.log ‖(B p).det‖) := by
  have he (i j : Fin 2) : Continuous (fun p => B p i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp hB)
  have hd : Continuous (fun p => (B p).det) := by
    simp only [Matrix.det_fin_two]
    exact ((he 0 0).mul (he 1 1)).sub ((he 0 1).mul (he 1 0))
  exact hd.norm.log (fun p => norm_ne_zero_iff.mpr (hD p))

variable (A : P → JacobiCocycle) (ω : P → AddCircle PhasePeriod)
variable (hA : Continuous (Function.uncurry A)) (hω : Continuous ω)
variable (hD : ∀ p φ, (A p φ).det ≠ 0)

omit [FirstCountableTopology P] [LocallyCompactSpace P] in
include hA hω in
private theorem continuous_family_product (n : ℕ) :
    Continuous (fun w : P × AddCircle PhasePeriod => jacobiCocycleProduct (A w.1) (ω w.1) n w.2) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    exact (hA.comp (continuous_fst.prodMk (continuous_snd.add
      ((hω.comp continuous_fst).const_smul n)))).mul ih

omit [TopologicalSpace P] [FirstCountableTopology P] [LocallyCompactSpace P] in
include hD in
private theorem family_product_det_ne_zero (p : P) (n : ℕ) (φ : AddCircle PhasePeriod) :
    (jacobiCocycleProduct (A p) (ω p) n φ).det ≠ 0 := by
  rw [jacobiCocycleProduct_det]
  exact Finset.prod_ne_zero_iff.mpr (fun _ _ => hD _ _)

private theorem continuous_phase_mean
    (f : P → AddCircle PhasePeriod → ℝ) (hf : Continuous (Function.uncurry f)) :
    Continuous (fun p => ∫ φ, f p φ ∂μ₀) := by
  simpa only [Measure.restrict_univ] using
    (continuous_parametric_integral_of_continuous (μ := μ₀) hf
      (isCompact_univ (X := AddCircle PhasePeriod)))

include hA hD in
theorem continuous_cocycleDetLogMean :
    Continuous (fun p => cocycleDetLogMean (A p)) :=
  continuous_phase_mean _ (continuous_logDet _ hA (fun w => hD w.1 w.2))

omit [FirstCountableTopology P] [LocallyCompactSpace P] in
include hA hD in
private theorem family_phase_integrable (p : P) :
    Integrable (fun φ => Real.log ‖(A p φ).det‖) μ₀ :=
  (continuous_logDet (A p) (hA.comp (continuous_const.prodMk continuous_id)) (hD p)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

include hA hD hω in
theorem upperSemicontinuous_nonsingular_cocycleLyapunov :
    UpperSemicontinuous (fun p => cocycleLyapunov (A p) (ω p)) := by
  have hcont (p : P) : Continuous (A p) := hA.comp (continuous_const.prodMk continuous_id)
  have hs (p : P) : Subadditive (jacobiCocycleLogMean (A p) (ω p)) := by
    refine jacobiCocycleLogMean_subadditive _ _ (jacobiCocycleProduct_log_norm_integrable _ _
      (hcont p) (Eventually.of_forall (hD p)) (family_phase_integrable A hA hD p)) ?_
    intro n
    exact Eventually.of_forall (fun φ hz => family_product_det_ne_zero A ω hD p n φ
      (by rw [hz,Matrix.det_zero]))
  have hb (p : P) := jacobiCocycleLogMean_div_bddBelow (A p) (ω p) (hcont p)
    (Eventually.of_forall (hD p)) (family_phase_integrable A hA hD p)
  have hlim (p : P) : cocycleLyapunov (A p) (ω p) = (hs p).lim :=
    ((hs p).tendsto_lim (hb p)).limUnder_eq
  have hcontinuous (n : ℕ) :
      Continuous (fun p => jacobiCocycleLogMean (A p) (ω p) n / (n : ℝ)) := by
    apply Continuous.div_const
    apply continuous_phase_mean
    apply (continuous_family_product A ω hA hω n).norm.log
    intro w hn
    exact family_product_det_ne_zero A ω hD w.1 n w.2
      (by rw [norm_eq_zero.mp hn,Matrix.det_zero])
  rw [upperSemicontinuous_iff]
  intro p
  rw [upperSemicontinuousAt_iff]
  intro b hpb
  obtain ⟨n, hn, hn'⟩ := ((eventually_ge_atTop (1 : ℕ)).and
    ((tendsto_order.mp ((hs p).tendsto_lim (hb p))).2 b (by rwa [hlim p] at hpb))).exists
  filter_upwards [(hcontinuous n).continuousAt.tendsto.eventually (gt_mem_nhds hn')] with q hq
  rw [hlim q]
  exact ((hs q).lim_le_div (hb q) (Nat.one_le_iff_ne_zero.mp hn)).trans_lt hq

theorem cocycleDetLogMean_half_le {A : JacobiCocycle} {ω : AddCircle PhasePeriod}
    (hc : Continuous A) (ha : ∀ᵐ φ ∂μ₀, (A φ).det ≠ 0)
    (hi : Integrable (fun φ => Real.log ‖(A φ).det‖) μ₀) :
    cocycleDetLogMean A / 2 ≤ cocycleLyapunov A ω := by
  let d := cocycleDetLogMean A
  let f (n : ℕ) := jacobiCocycleLogMean A ω n / n
  have hscale (n : ℕ) (hn : 0 < n) : d ≤ Real.log 2 / (n : ℝ) + 2 * f n := by
    have ⟨hd,hm⟩ := jacobiCocycleProduct_log_det_mean A ω ha hi n
    have hInt := jacobiCocycleProduct_log_norm_integrable A ω hc ha hi n
    have hI : Integrable (fun φ => Real.log 2+2*Real.log ‖jacobiCocycleProduct A ω n φ‖) μ₀ :=
      (integrable_const _).add (hInt.const_mul 2)
    have hh := integral_mono_ae hd hI
      ((jacobiCocycleProduct_det_ae_ne_zero A ω ha n).mono fun φ hφ => matrix_two_log_det_le _ hφ)
    rw [hm,integral_add (integrable_const _) (hInt.const_mul 2),integral_const_mul] at hh
    simp only [integral_const,probReal_univ,one_smul] at hh
    have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
    change (n : ℝ)*d ≤ Real.log 2+2*jacobiCocycleLogMean A ω n at hh
    dsimp only [f]
    rw [← mul_div_assoc,← add_div,le_div_iff₀ hnR]
    linarith
  have ht : Tendsto f atTop (𝓝 (cocycleLyapunov A ω)) := by
    exact tendsto_nhds_limUnder (shiftedCocycle_growth_limit A ω hc ha hi)
  have hvanish : Tendsto (fun n : ℕ => Real.log 2 / (n : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (Real.log 2)
  have hh := le_of_tendsto_of_tendsto tendsto_const_nhds (hvanish.add (ht.const_mul 2))
    ((eventually_gt_atTop (0 : ℕ)).mono (fun _ hn => hscale _ hn))
  change d / 2 ≤ cocycleLyapunov A ω
  linarith

include hA hD hω in
theorem continuousAt_nonsingular_cocycleLyapunov_of_eq_detHalf (p : P)
    (hp : cocycleLyapunov (A p) (ω p) = cocycleDetLogMean (A p) / 2) :
    ContinuousAt (fun q => cocycleLyapunov (A q) (ω q)) p := by
  rw [ContinuousAt,tendsto_order]
  constructor
  · intro a ha
    have hlim := ((continuous_cocycleDetLogMean A hA hD).div_const 2).continuousAt (x := p)
    have hh := (tendsto_order.mp hlim).1 a (by rwa [hp] at ha)
    filter_upwards [hh] with q hq
    exact hq.trans_le (cocycleDetLogMean_half_le
      (hA.comp (continuous_const.prodMk continuous_id)) (Eventually.of_forall (hD q))
      (family_phase_integrable A hA hD q))
  · exact upperSemicontinuous_iff.mp (upperSemicontinuous_nonsingular_cocycleLyapunov A ω hA hω hD) p

end ContinuousFamily

#print axioms continuousAt_nonsingular_cocycleLyapunov_of_eq_detHalf

theorem continuous_shiftedCircleTransfer_joint (C D x y s ε : ℝ) :
    Continuous (fun w : (ℝ × ℂ) × AddCircle PhasePeriod =>
      shiftedCircleTransfer C D x y s w.1.1 ε w.1.2 w.2) := by
  have hq : IsOpenQuotientMap ((↑) : ℝ → AddCircle PhasePeriod) :=
    QuotientAddGroup.isOpenQuotientMap_mk
  rw [← (IsOpenQuotientMap.id.prodMap hq).continuous_comp_iff]
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  have h := (continuous_undividedTransfer_entry C D x y s i j).comp
    (continuous_fst.prodMk ((Complex.continuous_ofReal.comp (continuous_snd :
      Continuous (Prod.snd : (ℝ × ℂ) × ℝ → ℝ))).add
        (continuous_const (y := (ε : ℂ)*Complex.I))))
  simpa only [Function.comp_def,Pi.add_apply,Prod.map_fst,Prod.map_snd,id_eq,shiftedCircleTransfer_repr] using h

theorem shiftedLyapunov_nonzeroShift_continuousAt_of_eq_detHalf
    {C : ℝ} (hC : 0 < C) (D x y s : ℝ) :
    ∃ δ > 0, ∀ (ε : ℝ), 0 < |ε| → |ε| < δ → ∀ p : ℝ × ℂ,
      shiftedLyapunov C D x y s p.1 p.2 ε =
        cocycleDetLogMean (shiftedCircleTransfer C D x y s p.1 ε p.2) / 2 →
      ContinuousAt (fun q : ℝ × ℂ => shiftedLyapunov C D x y s q.1 q.2 ε) p := by
  obtain ⟨δ,hδ,hd⟩ := transfer_det_ne_zero_punctured_strip_uniform hC D x y s
  refine ⟨δ,hδ,?_⟩
  intro ε hε he p hp
  let A (q : ℝ × ℂ) := shiftedCircleTransfer C D x y s q.1 ε q.2
  let ω (q : ℝ × ℂ) := longitudinalRotation q.1 1
  have hω : Continuous ω := by
    unfold ω longitudinalRotation
    exact (AddCircle.continuous_mk' PhasePeriod).comp (by fun_prop)
  have hA : Continuous (Function.uncurry A) := continuous_shiftedCircleTransfer_joint C D x y s ε
  have hnz (q : ℝ × ℂ) (φ : AddCircle PhasePeriod) : (A q φ).det ≠ 0 := by
    obtain ⟨r,rfl⟩ := QuotientAddGroup.mk_surjective φ
    simpa only [A,shiftedCircleTransfer_repr] using hd q.1 q.2 r ε hε he
  exact continuousAt_nonsingular_cocycleLyapunov_of_eq_detHalf A ω hA hω hnz p hp

#print axioms shiftedLyapunov_nonzeroShift_continuousAt_of_eq_detHalf

/-- To complete continuity at a real frequency-energy point it suffices
to handle positive normalized exponent on the nonsingular nearby circles. -/
theorem continuousAt_undividedLyapunov_of_positive_shifted {C : ℝ} (hC : 0 < C)
    (D x y s : ℝ) (p : ℝ × ℂ)
    (hpos : ∃ ρ > 0, ∀ ε : ℝ, 0 < |ε| → |ε| < ρ →
      cocycleDetLogMean (shiftedCircleTransfer C D x y s p.1 ε p.2) / 2 <
        shiftedLyapunov C D x y s p.1 p.2 ε →
      ContinuousAt (fun w : ℝ × ℂ => shiftedLyapunov C D x y s w.1 w.2 ε) p) :
    ContinuousAt (fun w : ℝ × ℂ => undividedLyapunov hC D x y s w.1 w.2) p := by
  obtain ⟨ρ,hρ,hpos⟩ := hpos
  obtain ⟨δ,hδ,hz⟩ := shiftedLyapunov_nonzeroShift_continuousAt_of_eq_detHalf hC D x y s
  obtain ⟨δ',hδ',hd⟩ := shiftedCircle_log_det_hypotheses hC D x y s
  apply continuousAt_undividedLyapunov_of_shifted hC D x y s p
  refine ⟨min ρ (min δ δ'),lt_min hρ (lt_min hδ hδ'),?_⟩
  intro ε hε he
  have heρ := he.trans_le (min_le_left ρ (min δ δ'))
  have heδ := he.trans_le ((min_le_right ρ (min δ δ')).trans (min_le_left δ δ'))
  have heδ' := he.trans_le ((min_le_right ρ (min δ δ')).trans (min_le_right δ δ'))
  obtain ⟨ha,hi⟩ := hd p.1 p.2 ε heδ'
  have hle : cocycleDetLogMean (shiftedCircleTransfer C D x y s p.1 ε p.2) / 2 ≤
      shiftedLyapunov C D x y s p.1 p.2 ε :=
    cocycleDetLogMean_half_le (ω := longitudinalRotation p.1 1)
      (continuous_shiftedCircleTransfer C D x y s p.1 ε p.2) ha hi
  rcases hle.lt_or_eq with hlt | heq
  · exact hpos ε hε heρ hlt
  · exact hz ε hε heδ p heq.symm

#print axioms continuousAt_undividedLyapunov_of_positive_shifted
end ExtendedHarper
