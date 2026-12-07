import ExtendedHarper.MainTheorem
import ExtendedHarper.WeakRowHolomorphicCore

/-! The error in the physical row Green formula is holomorphic in the
same fixed scaled complex neighborhood as the response estimate. -/

noncomputable section
namespace ExtendedHarper
open Set Filter Topology

/-- The row response theorem includes a genuine holomorphic extension of
the error, not just estimates at complex values. -/
theorem weakRow_error_holomorphic
    (α C D x y : ℝ) (n m : ℤ) (e : ℝ → ℝ)
    (hv : 0 < responseVelocity α C n m)
    (hresponse : WeakResponseAt α C D x y n m e)
    (δ : ℝ) (hδ : δ ∈ Ioo (0 : ℝ) 1) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ φ : ℝ,
      let A := leadingAmplitude α n m C D x y
      let v := responseVelocity α C n m
      let μ := |A| *s^m.natAbs
      let J := diagonalJacobiOperator α (restoringHops C D x y s) (φ : AddCircle PhasePeriod)
      AnalyticOnNhd ℂ
        (fun X : ℂ => resolvent J ((e s : ℂ)+(μ : ℂ)*X) rowOrigin 0 -
          (-(X+((A/|A| : ℝ) : ℂ)*(Real.cos ((m.natAbs : ℝ)*φ) : ℂ)) /
            ((v : ℂ)*responseBranch X)))
        {X : ℂ | |X.re| < 1-δ ∧ |X.im| < 1/4} := by
  obtain ⟨K,hK,hR⟩ := hresponse δ hδ
  filter_upwards [hR] with s hR
  intro φ A v μ J
  exact rowGreen_profile_analytic J (e s) μ (A/|A|) v
    ((m.natAbs : ℝ)*φ) δ hv hδ (fun X hX hXi => (hR.1 X hX hXi φ).1)

end ExtendedHarper
