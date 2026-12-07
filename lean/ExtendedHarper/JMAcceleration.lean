import ExtendedHarper.AnalyticShiftContinuity
import ExtendedHarper.RationalFluxApproximation
import ExtendedHarper.JMFiniteSlopes

/-! Integer acceleration from the rational affine envelopes. The trace
estimate is kept explicit in this limit theorem so it can be used on
one common strip without varying the analytic cocycle. -/

noncomputable section
namespace ExtendedHarper

open Filter Set Topology
open scoped Matrix Matrix.Norms.L2Operator

/-- Fixed finite integral-slope envelopes approximating the rational
Lyapunov exponents give integer right acceleration on the thinner strip. -/
theorem jm_integer_acceleration_of_rational_envelopes {ι : Type*} [Fintype ι]
    {l r : ℝ} {S : Set ℝ} (hStrip : S ⊆ Ioo l r) (A : ℂ → TransferMatrix)
    (hA : AnalyticOnNhd ℂ A (analyticDetStrip l r))
    (hper : ∀ z ∈ analyticDetStrip l r, A (z+(PhasePeriod : ℂ)) = A z)
    (hd : ∀ z ∈ analyticDetStrip l r, (A z).det = 1)
    {β : ℝ} (hβ : Irrational β) (I : Finset ι) (hI : I.Nonempty)
    (k : ι → ℤ) (c : ℤ → ℕ → ι → ℝ) (err : ℕ → ℝ)
    (herr : Tendsto err atTop (𝓝 0))
    (happrox : ∀ (p : ℤ) (q : ℕ), 0 < q → Int.gcd (q : ℤ) p = 1 →
      ∀ y ∈ S, |analyticShiftLyapunov A (PhasePeriod*rationalFlux p q) y hper -
        I.sup' hI (fun i => c p q i + (k i : ℝ)*y)| ≤ err q)
    {x : ℝ} (hx : S ∈ 𝓝 x) :
    ∃ j : ℤ, derivWithin (fun y => analyticShiftLyapunov A (PhasePeriod*β) y hper)
      (Ioi x) x = (j : ℝ) := by
  obtain ⟨p,q,hqp,hreduce,hqinf,hflux⟩ := irrational_has_reduced_rationalFlux_sequence β hβ
  let E (n : ℕ) (y : ℝ) := I.sup' hI (fun i => c (p n) (q n) i + (k i : ℝ)*y)
  let L (γ y : ℝ) := analyticShiftLyapunov A (PhasePeriod*γ) y hper
  have hlim (y : ℝ) (hy : y ∈ S) :
      Tendsto (fun n => E n y) atTop (𝓝 (L β y)) := by
    have hC : ContinuousOn (Function.uncurry (fun _ : ℝ => A))
        (univ ×ˢ analyticDetStrip l r) :=
      hA.continuousOn.comp continuous_snd.continuousOn (fun _ hj => hj.2)
    have hd' (t : ℝ) : (A ((t : ℂ)+(y : ℂ)*Complex.I)).det ≠ 0 := by
      rw [hd]
      · exact one_ne_zero
      · simpa [analyticDetStrip, Complex.mul_im] using hStrip hy
    have hcont : ContinuousAt (fun γ => L γ y) β :=
      analyticShiftLyapunov_continuousAt_nonsingular (fun _ : ℝ => A) id β hβ
        hC continuous_id (fun _ => hA) (fun _ => hper) (hStrip hy) hd'
    have hrat := hcont.tendsto.comp hflux
    have hdist (n : ℕ) : dist (E n y) (L (rationalFlux (p n) (q n)) y) ≤ err (q n) := by
      rw [Real.dist_eq, abs_sub_comm]
      exact happrox (p n) (q n) (hqp n) (hreduce n) y hy
    apply hrat.congr_dist
    exact squeeze_zero (fun _ => dist_nonneg)
      (fun n => (dist_comm _ _).trans_le (hdist n)) (herr.comp hqinf)
  have h := jm_finite_envelope_limit_integer_right_deriv hx I hI
    (fun n => c (p n) (q n)) k 1 hlim (by intro n y hy; simp [E])
  simpa [L] using h

end ExtendedHarper
