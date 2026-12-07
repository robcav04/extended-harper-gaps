import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Order.Filter.Finite
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Data.Finset.Lattice.Fold

/-! A fixed finite set of slopes survives the Lyapunov limit in the
rational-trace argument. The coefficients need not converge. -/

noncomputable section
namespace ExtendedHarper

open Filter Set Topology

/-- A pointwise limit of finite affine envelopes has a support at every
point with a slope from the same finite list. -/
theorem jm_finite_slope_limit_has_support {ι : Type*} [Fintype ι]
    {S : Set ℝ} {L : ℝ → ℝ} {F : ℕ → ℝ → ℝ} (m : ι → ℝ)
    (hlim : ∀ x ∈ S, Tendsto (fun n => F n x) atTop (𝓝 (L x)))
    (hF : ∀ n x, x ∈ S → ∃ i, ∀ y ∈ S, F n x + m i * (y-x) ≤ F n y)
    {x : ℝ} (hx : x ∈ S) :
    ∃ i, ∀ y ∈ S, L x + m i * (y-x) ≤ L y := by
  have hf : ∃ᶠ n in atTop, ∃ i, ∀ y ∈ S, F n x + m i * (y-x) ≤ F n y :=
    (Eventually.of_forall (fun n => hF n x hx)).frequently
  obtain ⟨i, hi⟩ := frequently_exists.mp hf
  refine ⟨i, fun y hy => ?_⟩
  exact le_of_tendsto_of_tendsto_of_frequently ((hlim x hx).add_const _) (hlim y hy)
    (hi.mono (fun _ hn => hn y hy))

/-- Keeping just the slope lines that meet the limit gives an exact
finite max-affine representation, even if some slopes have disappeared. -/
theorem jm_finite_slope_support_envelope {ι : Type*} [Fintype ι]
    {S : Set ℝ} (hS : S.Nonempty) {L : ℝ → ℝ} (m : ι → ℝ)
    (hs : ∀ x ∈ S, ∃ i, ∀ y ∈ S, L x + m i * (y-x) ≤ L y) :
    ∃ (I : Finset ι) (hI : I.Nonempty) (c : ι → ℝ),
      ∀ x ∈ S, L x = I.sup' hI (fun i => c i + m i * x) := by
  classical
  let U (i : ι) := ∃ x ∈ S, ∀ y ∈ S, L x + m i * (y-x) ≤ L y
  let I := Finset.univ.filter U
  have hmem (i : ι) : i ∈ I ↔ U i := by simp [I]
  have hI : I.Nonempty := by
    obtain ⟨x, hx⟩ := hS
    obtain ⟨i, hi⟩ := hs x hx
    exact ⟨i, (hmem i).2 ⟨x, hx, hi⟩⟩
  let a (i : ι) := if hi : U i then hi.choose else 0
  have ha (i : ι) (hi : i ∈ I) :
      a i ∈ S ∧ ∀ y ∈ S, L (a i) + m i * (y - a i) ≤ L y := by
    dsimp only [a]
    rw [dite_eq_left ((hmem i).1 hi)]
    exact ((hmem i).1 hi).choose_spec
  let c (i : ι) := L (a i) - m i * a i
  refine ⟨I, hI, c, fun x hx => le_antisymm ?_ ?_⟩
  · obtain ⟨i, hi⟩ := hs x hx
    have hii := (hmem i).2 ⟨x, hx, hi⟩
    have hline : L x ≤ c i + m i * x := by
      have hh := hi (a i) (ha i hii).1
      dsimp [c]
      linarith
    exact hline.trans (I.le_sup' (fun i => c i + m i * x) hii)
  · apply I.sup'_le
    intro i hi
    have hh := (ha i hi).2 x hx
    dsimp [c]
    linarith

/-- To the right of an interior point, a finite affine envelope locally equals the
active line of largest slope. -/
theorem jm_finite_slope_envelope_right_deriv {ι : Type*}
    {S : Set ℝ} {x : ℝ} (hS : S ∈ 𝓝 x) {L : ℝ → ℝ}
    (I : Finset ι) (hI : I.Nonempty) (c m : ι → ℝ)
    (hL : ∀ z ∈ S, L z = I.sup' hI (fun i => c i + m i * z)) :
    ∃ i ∈ I, derivWithin L (Ioi x) x = m i := by
  classical
  let line (i : ι) (z : ℝ) := c i + m i * z
  let J := I.filter fun i => line i x = L x
  have hx : x ∈ S := mem_of_mem_nhds hS
  have hJ : J.Nonempty := by
    obtain ⟨i, hi, he⟩ := I.exists_mem_eq_sup' hI (fun i => line i x)
    exact ⟨i, Finset.mem_filter.2 ⟨hi, he.symm.trans (hL x hx).symm⟩⟩
  obtain ⟨i, hi, he⟩ := J.exists_mem_eq_sup' hJ m
  obtain ⟨hiI, hix⟩ := Finset.mem_filter.mp hi
  have hdom : ∀ᶠ z in 𝓝[Ioi x] x, ∀ j ∈ I, line j z ≤ line i z := by
    apply I.eventually_all.mpr
    intro j hj
    by_cases hxj : line j x = L x
    · have hm : m j ≤ m i := by
        rw [← he]
        exact J.le_sup' m (Finset.mem_filter.mpr ⟨hj, hxj⟩)
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hle := mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr hz.le)
      dsimp [line] at hxj hix ⊢
      linarith
    · have hjle : line j x ≤ L x := (I.le_sup' (fun k => line k x) hj).trans (hL x hx).symm.le
      have hjlt : line j x < line i x := hix.symm ▸ lt_of_le_of_ne hjle hxj
      have hc (k : ι) : Continuous (line k) := continuous_const.add
        (continuous_const.mul continuous_id)
      have hnear : ∀ᶠ z in 𝓝 x, line j z < line i z :=
        (hc j).continuousAt.eventually_lt (hc i).continuousAt hjlt
      exact (hnear.filter_mono nhdsWithin_le_nhds).mono (fun _ h => h.le)
  have heq : L =ᶠ[𝓝[Ioi x] x] line i := by
    have hs : ∀ᶠ z in 𝓝[Ioi x] x, z ∈ S := mem_nhdsWithin_of_mem_nhds hS
    filter_upwards [hs, hdom] with z hz hzdom
    rw [hL z hz]
    exact le_antisymm (I.sup'_le hI _ hzdom) (I.le_sup' (fun j => line j z) hiI)
  have hder : HasDerivAt (line i) (m i) x := by
    simpa [line, add_comm] using ((show HasDerivAt (fun z : ℝ => z) 1 x from hasDerivAt_id x).const_mul (m i)).add_const (c i)
  exact ⟨i, hiI, (hder.hasDerivWithinAt.congr_of_eventuallyEq heq hix.symm).derivWithin
    (uniqueDiffWithinAt_Ioi x)⟩

/-- Passing from rational trace envelopes to a pointwise limit preserves
integer slopes on the interior when the initial slopes are integer multiples. -/
theorem jm_finite_envelope_limit_integer_right_deriv {ι : Type*} [Fintype ι]
    {S : Set ℝ} {x : ℝ} (hS : S ∈ 𝓝 x)
    {L : ℝ → ℝ} {F : ℕ → ℝ → ℝ} (I : Finset ι) (hI : I.Nonempty)
    (c : ℕ → ι → ℝ) (k : ι → ℤ) (step : ℝ)
    (hlim : ∀ z ∈ S, Tendsto (fun n => F n z) atTop (𝓝 (L z)))
    (hF : ∀ n z, z ∈ S → F n z = I.sup' hI (fun i => c n i + (k i : ℝ)*step*z)) :
    ∃ j : ℤ, derivWithin L (Ioi x) x = (j : ℝ)*step := by
  let m (i : ι) := (k i : ℝ) * step
  have hs (n : ℕ) (z : ℝ) (hz : z ∈ S) :
      ∃ i, ∀ y ∈ S, F n z + m i*(y-z) ≤ F n y := by
    obtain ⟨i, hi, he⟩ := I.exists_mem_eq_sup' hI (fun i => c n i + m i*z)
    refine ⟨i, fun y hy => ?_⟩
    rw [hF n z hz, show _ = c n i + m i*z from he]
    have hh := (I.le_sup' (fun j => c n j + m j*y) hi).trans_eq (hF n y hy).symm
    linarith
  obtain ⟨J, hJ, d, hd⟩ := jm_finite_slope_support_envelope
    ⟨x, mem_of_mem_nhds hS⟩ m (fun z hz => jm_finite_slope_limit_has_support m hlim hs hz)
  obtain ⟨i, _, hi⟩ := jm_finite_slope_envelope_right_deriv hS J hJ d m hd
  exact ⟨k i, hi⟩

end ExtendedHarper
