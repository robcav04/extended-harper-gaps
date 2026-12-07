import ExtendedHarper.CancellationGeometry
import ExtendedHarper.GapEdges
import ExtendedHarper.MirrorSignTransport
import ExtendedHarper.JacobiSiteMeasure

/-! Exhaustion (Theorem 1.1, proof, Step 2): the eastward-row averaging identifies the
density in the cited one-frequency Jacobi gap-labelling theorem with the integrated
density of states. -/

noncomputable section
open MeasureTheory Filter Set Topology ProbabilityTheory
namespace ExtendedHarper
set_option maxHeartbeats 1250000

/-- The IDS of the eastward circle family, in the conventions of the cited
Jacobi gap-labeling theorem: average the origin spectral measures against
normalized Haar measure, and count the closed half-line. -/
def eastwardJacobiIDS (α : ℝ) (t : Hoppings) (E : ℝ) : ℝ :=
  ∫ φ, (eastwardRowMeasure α t φ).real (Iic E) ∂(@AddCircle.haarAddCircle PhasePeriod _)

/-- The complete conclusion of DFZ Corollary 1.3 for the Harper circle family,
at every real energy outside the common row spectrum. The exceptional cuts
are not excluded by the statement. This is not the unrestricted DFZ theorem
for arbitrary continuous sampling functions. -/
def EastwardJacobiLabels : Prop :=
  ∀ (α : ℝ), Irrational α → ∀ (t : Hoppings) (φ : AddCircle PhasePeriod) (E : ℝ),
    (E : ℂ) ∉ spectrum ℂ (eastwardJacobiOperator α t φ) →
    ∃ n m : ℤ, eastwardJacobiIDS α t E = (n : ℝ)+(m : ℝ)*α

/-- Two different bounded gaps cannot have the same integrated density of states: the
right edge of the lower gap lies strictly between the two interior energies. This is the
full-support step of §6.3. -/
theorem integratedCount_lt_for_distinct_boundedGaps (α : ℝ) (t : Hoppings)
    {l₁ r₁ l₂ r₂ E₁ E₂ : ℝ}
    (hg₁ : BoundedGap (hamiltonian α t) l₁ r₁)
    (hg₂ : BoundedGap (hamiltonian α t) l₂ r₂)
    (h₁ : E₁ ∈ Ioo l₁ r₁) (h₂ : E₂ ∈ Ioo l₂ r₂)
    (hne : (l₁,r₁) ≠ (l₂,r₂)) (hE : E₁ ≤ E₂) :
    integratedCount (hamiltonian α t) E₁ < integratedCount (hamiltonian α t) E₂ := by
  have hr : r₁ < E₂ := by
    by_contra! hle
    have he : E₂ < r₁ := lt_of_le_of_ne hle (fun e => (hg₂.2.2.2 E₂ h₂.1 h₂.2) (e.symm ▸ hg₁.2.2.1))
    have hl : l₁ < E₂ := h₁.1.trans_le hE
    apply hne
    apply Prod.ext
    · exact le_antisymm
        (le_of_not_gt fun h => hg₂.2.2.2 l₁ h (hl.trans h₂.2) hg₁.2.1)
        (le_of_not_gt fun h => hg₁.2.2.2 l₂ h (h₂.1.trans he) hg₂.2.1)
    · exact le_antisymm
        (le_of_not_gt fun h => hg₁.2.2.2 r₂ (hl.trans h₂.2) h hg₂.2.2.1)
        (le_of_not_gt fun h => hg₂.2.2.2 r₁ (h₂.1.trans he) h hg₁.2.2.1)
  exact integratedCount_lt_of_spectral_between α t h₁.2 hr hg₁.2.2.1

/-- Exhaustion (§6.3): every bounded gap is the gap of exactly one label, from the gap
labelling of the eastward Jacobi operators and full support. It does not use the opening
and closing statements. -/
theorem gapLaw_exhaustion_of_eastwardJacobiLabels (hlabel : EastwardJacobiLabels) :
    ∀ (α : ℝ), Irrational α → ∀ (t : Hoppings) (l r : ℝ),
      BoundedGap (hamiltonian α t) l r →
      ∃! label : ℤ × ℤ, 0 < filling α label ∧ filling α label < 1 ∧
        l = leftEdge (hamiltonian α t) (filling α label) ∧
        r = rightEdge (hamiltonian α t) (filling α label) := by
  intro α hα t l r hg
  let H := hamiltonian α t
  let E := (l+r)/2
  have hl : l < E := by dsimp [E]; linarith [hg.1]
  have hr : E < r := by dsimp [E]; linarith [hg.1]
  have hrow : (E : ℂ) ∉ spectrum ℂ (eastwardJacobiOperator α t 0) := by
    rw [eastwardJacobi_spectrum_eq_plane α hα]
    exact hg.2.2.2 E hl hr
  obtain ⟨n,m,hN⟩ := hlabel α hα t 0 E hrow
  have hfill : integratedCount H E = filling α (n,m) :=
    (integratedCount_eq_phase_mean_rowCDF α t E).trans hN
  have hledge := boundedGap_eq_edges α t hg hl hr
  change 0 < integratedCount H E ∧ integratedCount H E < 1 ∧
    l = leftEdge H (integratedCount H E) ∧ r = rightEdge H (integratedCount H E) at hledge
  rw [hfill] at hledge
  refine ⟨(n,m),hledge,fun label hf => ?_⟩
  apply filling_injective α hα
  have he := integratedCount_eq_inside_edges H (hamiltonian_selfAdjoint α t) hf.1 hf.2.1
    (hf.2.2.1 ▸ hl) (hf.2.2.2 ▸ hr)
  exact he.symm.trans hfill

end ExtendedHarper
