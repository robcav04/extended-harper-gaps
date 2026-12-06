import ExtendedHarper.JacobiPhase
import Mathlib.Dynamics.Ergodic.AddCircleAdd
import Mathlib.Dynamics.Ergodic.Conservative

/-! The ergodic alternative needed for DFZ Case 2. For an arbitrary
measurable cut set of positive phase measure, almost every trajectory
has arbitrarily distant cuts in both directions. -/

noncomputable section
namespace ExtendedHarper
open Filter Function MeasureTheory Set
local notation "𝕋" => AddCircle PhasePeriod
local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)

private theorem ae_frequently_hit_of_ergodic {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → X} (hf : Ergodic f μ)
    {s : Set X} (hs : MeasurableSet s) (hpos : μ s ≠ 0) :
    ∀ᵐ x ∂μ, ∃ᶠ n in atTop, f^[n] x ∈ s := by
  let S : Set X := {x | ∃ᶠ n in atTop, f^[n] x ∈ s}
  have hS : S = ⋂ N : ℕ, ⋃ n : ℕ, ⋃ _ : N ≤ n, (f^[n]) ⁻¹' s := by
    ext x
    simp only [S,mem_ofPred_eq,frequently_atTop,mem_iInter,mem_iUnion,mem_preimage,exists_prop]
  have hSm : MeasurableSet S := by
    rw [hS]
    exact MeasurableSet.iInter (fun N => MeasurableSet.iUnion (fun n =>
      MeasurableSet.iUnion (fun _ : N ≤ n => hs.preimage (hf.measurable.iterate n))))
  have hpre : f ⁻¹' S ⊆ S := by
    intro x hx
    change (∃ᶠ n in atTop, f^[n] (f x) ∈ s) at hx
    change ∃ᶠ n in atTop, f^[n] x ∈ s
    rw [frequently_atTop] at hx ⊢
    intro N
    obtain ⟨n,hn,hns⟩ := hx N
    exact ⟨n+1,hn.trans (Nat.le_succ _),by rwa [Function.iterate_succ_apply]⟩
  rcases hf.ae_empty_or_univ_of_preimage_ae_le hSm.nullMeasurableSet hpre.eventuallyLE with h | h
  · have hSempty : μ (s ∩ S) = 0 := by
      exact measure_mono_null inter_subset_right (by simpa using measure_congr h)
    exact False.elim (hpos (by
      rw [← hf.toMeasurePreserving.conservative.measure_inter_frequently_image_mem_eq hs.nullMeasurableSet]
      exact hSempty))
  · filter_upwards [h] with x hx
    exact hx.mpr (mem_univ _)

theorem irrationalPhaseCircle_ergodic (α : ℝ) (hα : Irrational α) :
    Ergodic (fun φ : 𝕋 => φ+longitudinalRotation α 1) μ₀ := by
  have h : Irrational ((2*Real.pi*α)/PhasePeriod) := by
    convert hα using 1
    change (2*Real.pi*α)/(2*Real.pi) = α
    have hp : 2*Real.pi ≠ 0 := by positivity
    field_simp
  have hd : DenseRange (fun j : ℤ => j • longitudinalRotation α 1) := by
    have hh := AddCircle.denseRange_zsmul_coe_iff.mpr h
    simpa [longitudinalRotation] using hh
  have hv : Ergodic (fun φ : 𝕋 => φ+longitudinalRotation α 1) :=
    AddCircle.ergodic_add_right.mpr (AddCircle.denseRange_zsmul_iff.mp hd)
  have he : (ENNReal.ofReal PhasePeriod)⁻¹ • (volume : Measure 𝕋) = μ₀ := by
    rw [AddCircle.volume_eq_smul_haarAddCircle,smul_smul,ENNReal.inv_mul_cancel
      (by exact ENNReal.ofReal_ne_zero_iff.mpr phasePeriod_pos.out) ENNReal.ofReal_ne_top, one_smul]
  rw [← he]
  exact hv.smul_measure ((ENNReal.ofReal PhasePeriod)⁻¹)

private theorem irrationalPhaseCircle_iterate (α : ℝ) (n : ℕ) (φ : 𝕋) :
    (fun ψ : 𝕋 => ψ+longitudinalRotation α 1)^[n] φ = φ+longitudinalRotation α (n : ℤ) := by
  induction n with
  | zero => simp [longitudinalRotation]
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,Nat.cast_succ,longitudinalRotation_add,add_assoc]

theorem irrationalPhaseCircle_ae_recurrent (α : ℝ) (hα : Irrational α)
    {s : Set 𝕋} (hs : MeasurableSet s) (hpos : μ₀ s ≠ 0) :
    ∀ᵐ φ ∂μ₀, (∀ N : ℕ, ∃ j ≥ N, φ+longitudinalRotation α (j : ℤ) ∈ s) ∧
      (∀ N : ℕ, ∃ j ≥ N, φ+longitudinalRotation α (-(j : ℤ)) ∈ s) := by
  have hf := ae_frequently_hit_of_ergodic (irrationalPhaseCircle_ergodic α hα) hs hpos
  have hb := ae_frequently_hit_of_ergodic (irrationalPhaseCircle_ergodic (-α) hα.neg) hs hpos
  filter_upwards [hf,hb] with φ hf hb
  simp only [frequently_atTop,irrationalPhaseCircle_iterate] at hf hb
  refine ⟨hf, fun N => ?_⟩
  obtain ⟨j,hj,hj'⟩ := hb N
  refine ⟨j,hj,?_⟩
  have he : longitudinalRotation (-α) (j : ℤ) = longitudinalRotation α (-(j : ℤ)) := by
    unfold longitudinalRotation
    congr 1
    push_cast
    ring
  rwa [← he]

theorem phaseCircle_ae_orbit_avoids_null (α : ℝ) {s : Set 𝕋} (hzero : μ₀ s = 0) :
    ∀ᵐ φ ∂μ₀, ∀ j : ℤ, φ+longitudinalRotation α j ∉ s := by
  refine ae_all_iff.mpr (fun j => ?_)
  have hm : MeasurePreserving (fun φ : 𝕋 => φ+longitudinalRotation α j) μ₀ μ₀ :=
    measurePreserving_add_right μ₀ _
  have hh : μ₀ ((fun φ : 𝕋 => φ+longitudinalRotation α j) ⁻¹' s) = 0 :=
    (hm.measure_preimage (NullMeasurableSet.of_null hzero)).trans hzero
  change ∀ᵐ φ ∂μ₀, φ ∉ (fun φ : 𝕋 => φ+longitudinalRotation α j) ⁻¹' s
  exact measure_eq_zero_iff_ae_notMem.mp hh

#print axioms irrationalPhaseCircle_ae_recurrent
end ExtendedHarper
