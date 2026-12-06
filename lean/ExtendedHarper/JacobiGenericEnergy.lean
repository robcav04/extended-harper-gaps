import ExtendedHarper.FiniteJacobiMoments
import ExtendedHarper.JacobiSuspensionPhase
import Mathlib.MeasureTheory.Measure.Prod

/-! At almost every energy, almost every phase has no vanishing
leading minors of any finite Dirichlet restriction. Thus the generic
Sturm count suffices for every open gap. -/

noncomputable section
open MeasureTheory Matrix Set Filter Topology
namespace ExtendedHarper
set_option maxHeartbeats 1400000

local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)

theorem eastwardLeadingMinor_continuous (α : ℝ) (t : Hoppings) (N : ℕ) :
    Continuous (fun z : AddCircle PhasePeriod × ℝ =>
      jacobiLeadingMinor (eastwardFiniteBond α t z.1) (eastwardFiniteSite α t z.1) z.2 N) := by
  simp_rw [jacobiLeadingMinor_eq_tridiagonal]
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  simp only [Reflection.tilingMatrix,Matrix.of_apply,zero_add]
  split_ifs
  · exact continuous_snd.sub ((eastwardSite_continuous_phase α t i.val).comp continuous_fst)
  · exact ((eastwardBond_continuous_phase α t i.val).norm.comp continuous_fst).neg
  · exact ((eastwardBond_continuous_phase α t j.val).norm.comp continuous_fst).neg
  · exact continuous_const

theorem ae_eastwardLeadingMinors_nonzero (α : ℝ) (t : Hoppings) :
    ∀ᵐ E ∂(volume : Measure ℝ), ∀ᵐ φ ∂μ₀, ∀ N,
      jacobiLeadingMinor (eastwardFiniteBond α t φ) (eastwardFiniteSite α t φ) E N ≠ 0 := by
  have hn (N : ℕ) : ∀ᵐ E ∂(volume : Measure ℝ), ∀ᵐ φ ∂μ₀,
      jacobiLeadingMinor (eastwardFiniteBond α t φ) (eastwardFiniteSite α t φ) E N ≠ 0 := by
    apply (Measure.ae_ae_comm (μ := μ₀) (ν := (volume : Measure ℝ))
      (p := fun φ E => jacobiLeadingMinor (eastwardFiniteBond α t φ) (eastwardFiniteSite α t φ) E N ≠ 0) ?_).mp
    · exact Eventually.of_forall (fun φ => by
        rw [ae_iff]
        simpa only [not_not] using
          (jacobiLeadingMinor_finite_roots (eastwardFiniteBond α t φ) (eastwardFiniteSite α t φ) N).countable.measure_zero
            (volume : Measure ℝ))
    · exact ((eastwardLeadingMinor_continuous α t N).isOpen_preimage _ isOpen_ne).measurableSet
  have hh := ae_all_iff.mpr hn
  filter_upwards [hh] with E hE
  exact ae_all_iff.mpr hE

theorem exists_generic_eastwardEnergy (α : ℝ) (t : Hoppings) {l r : ℝ} (hlr : l < r) :
    ∃ E ∈ Ioo l r, ∀ᵐ φ ∂μ₀, ∀ N,
      jacobiLeadingMinor (eastwardFiniteBond α t φ) (eastwardFiniteSite α t φ) E N ≠ 0 := by
  have hh : ∃ᵐ E ∂(volume : Measure ℝ), E ∈ Ioo l r := by
    apply frequently_ae_iff.mpr
    change volume (Ioo l r) ≠ 0
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr hlr)
  exact (hh.and_eventually (ae_eastwardLeadingMinors_nonzero α t)).exists

#print axioms exists_generic_eastwardEnergy
end ExtendedHarper
