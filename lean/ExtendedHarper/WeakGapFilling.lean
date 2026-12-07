import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Topology.LocallyConstant.Basic
import ExtendedHarper.HarmonicSchur
import ExtendedHarper.JacobiOperator
import ExtendedHarper.ReflectedOperator
import ExtendedHarper.FinitePath
import ExtendedHarper.FiniteMinMax
import ExtendedHarper.EffectivePair
import ExtendedHarper.WeakEdgesLocal
import ExtendedHarper.GuardLeakage
import ExtendedHarper.RestoringLiteralInterfaces
import ExtendedHarper.DiagonalSpectrum
import ExtendedHarper.FreeChainMomentum
import ExtendedHarper.FiniteSquareLimit

/-! The filling of the weak gap, by continuation over a connected interval of positive
strengths and the free count at `s = 0` (Proposition 3.3, Step 5). -/

noncomputable section
namespace ExtendedHarper
open Set Filter Topology

/-- The integrated density of states at the centre of the weak gap equals the label `N`.
The only spectral hypothesis for positive strength is that the moving centre stays in
the resolvent set of the plane; the trace of the occupied projection is constant on the
interval of positive strengths, and its limit is the free count. -/
theorem weakGap_count_at_label
    (α C D x y : ℝ) (n m : ℤ) (hC : 0 < C)
    (hN₀ : 0 < (n : ℝ)+(m : ℝ)*α) (hN₁ : (n : ℝ)+(m : ℝ)*α < 1)
    (e : ℝ → ℝ) (he₀ : e 0 = rowFreeEnergy (Real.pi*α) (1-n) m.natAbs C 0)
    (he : AnalyticAt ℝ e 0)
    (hgap : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      e s ∉ realSpectrum (hamiltonian α (restoringHops C D x y s))) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ),
      integratedCount (hamiltonian α (restoringHops C D x y s)) (e s) =
        (n : ℝ)+(m : ℝ)*α := by
  obtain ⟨hlabel,hcont⟩ := restoring_zero_count_at_label α C D x y n m hC hN₀ hN₁
  have hcont' : ContinuousAt (integratedCount (hamiltonian α (restoringHops C D x y 0))) (e 0) :=
    he₀.symm ▸ hcont
  have hgap' : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < s →
      e s ∉ spectrum ℝ (hamiltonian α (restoringHops C D x y s)) := by
    rw [eventually_nhdsWithin_iff] at hgap
    filter_upwards [hgap] with s hs hs₀
    rw [← realSpectrum_eq_real_algebraSpectrum _ (hamiltonian_selfAdjoint α _)]
    exact hs hs₀
  have hc := restoring_count_eq_free_count α C D x y e he.continuousAt
    he.eventually_continuousAt hgap' hcont'
  rw [eventually_nhdsWithin_iff]
  filter_upwards [hc] with s hs hs₀
  exact (hs hs₀).trans (he₀.symm ▸ hlabel)

end ExtendedHarper
