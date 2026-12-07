import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Analytic square-root normalization of a nonsingular periodic complex
cocycle on a doubled strip, as in Jitomirskaya–Marx Lemma 2.3 and (2.11).
The auxiliary branch is constructed by the covering space method. -/

noncomputable section
open Set Filter Topology
namespace ExtendedHarper

def analyticDetStrip (l r : ℝ) : Set ℂ :=
  {z | l < z.im ∧ z.im < r}

private theorem analyticDetStrip_open (l r : ℝ) : IsOpen (analyticDetStrip l r) :=
  (isOpen_lt continuous_const Complex.continuous_im).inter
    (isOpen_lt Complex.continuous_im continuous_const)

private theorem analyticDetStrip_convex (l r : ℝ) : Convex ℝ (analyticDetStrip l r) :=
  (convex_halfSpace_im_gt l).inter (convex_halfSpace_im_lt r)

private theorem analyticDetStrip_add_real {l r : ℝ} (p : ℝ) {z : ℂ}
    (hz : z ∈ analyticDetStrip l r) : z + (p : ℂ) ∈ analyticDetStrip l r := by
  simpa [analyticDetStrip,Complex.add_im] using hz

/-- Continuous nonzero square-root branches of holomorphic functions are
holomorphic. The divided-difference identity extends the derivative. -/
theorem analyticDetSquareRoot_differentiable {U : Set ℂ} {f g : ℂ → ℂ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hg : ContinuousOn g U)
    (hgf : ∀ z ∈ U, g z ^ 2 = f z) (hgn : ∀ z ∈ U, g z ≠ 0) :
    DifferentiableOn ℂ g U := by
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  have hfz := (hf z hz).differentiableAt (hU.mem_nhds hz)
  have hgz := (hg z hz).continuousAt (hU.mem_nhds hz)
  have hp : g z + g z ≠ 0 := by rw [← two_mul]; exact mul_ne_zero (by norm_num) (hgn z hz)
  suffices hh : HasDerivAt g (deriv f z / (g z + g z)) z from hh.differentiableAt
  apply hasDerivAt_iff_tendsto_slope.mpr
  have ht : Tendsto (fun x => g x + g z) (𝓝[≠] z) (𝓝 (g z + g z)) :=
    (hgz.tendsto.add tendsto_const_nhds).mono_left nhdsWithin_le_nhds
  apply (hfz.hasDerivAt.tendsto_slope.div ht hp).congr'
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (hU.eventually_mem hz),
    self_mem_nhdsWithin, ht.eventually_ne hp] with x hx hxz hs
  have hne : x-z ≠ 0 := sub_ne_zero.mpr hxz
  change slope f z x / (g x + g z) = slope g z x
  rw [slope_def_field,slope_def_field,← hgf x hx,← hgf z hz]
  field_simp [hs,hne]
  ring

/-- The nonzero periodic determinant has a holomorphic square root
with twice the real period throughout its zero-free open strip. -/
theorem analyticDetSquareRoot_double_period {l r p : ℝ} (hlr : l < r)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (analyticDetStrip l r))
    (hfn : ∀ z ∈ analyticDetStrip l r, f z ≠ 0)
    (hper : ∀ z ∈ analyticDetStrip l r, f (z + (p : ℂ)) = f z) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (analyticDetStrip l r) ∧
      (∀ z ∈ analyticDetStrip l r, g z ^ 2 = f z) ∧
      (∀ z ∈ analyticDetStrip l r, g (z + (p : ℂ) + (p : ℂ)) = g z) := by
  let U := analyticDetStrip l r
  have hcv : Convex ℝ U := analyticDetStrip_convex l r
  have hop : IsOpen U := analyticDetStrip_open l r
  have hne : U.Nonempty := by
    refine ⟨((l+r)/2 : ℝ) * Complex.I, ?_⟩
    change _ < _ ∧ _ < _
    simp [Complex.mul_im]
    constructor <;> linarith
  let _ : ContractibleSpace U := hcv.contractibleSpace hne
  have hsc : IsSimplyConnected U := inferInstanceAs (SimplyConnectedSpace U)
  have h0 : (0 : ℂ) ∉ f '' U := by
    rintro ⟨z,hz,hfz⟩
    exact hfn z hz hfz
  obtain ⟨g,hgc,hgf⟩ := Complex.exists_continuousOn_pow_eq hsc hop hf.continuousOn h0
    (n := 2) (by norm_num)
  have hgn (z : ℂ) (hz : z ∈ U) : g z ≠ 0 := by
    intro h
    exact hfn z hz (by rw [← hgf z,h]; norm_num)
  refine ⟨g,(analyticDetSquareRoot_differentiable hop hf hgc (fun z _ => hgf z) hgn).analyticOnNhd hop,
    fun z _ => hgf z,?_⟩
  let q : ℂ → ℂ := fun z => g (z + (p : ℂ)) / g z
  have hqc : ContinuousOn q U :=
    (hgc.comp (continuous_id.add continuous_const).continuousOn
      (fun _ hz => analyticDetStrip_add_real p hz)).div hgc hgn
  have hqsq (z : ℂ) (hz : z ∈ U) : q z ^ 2 = 1 := by
    dsimp [q]
    rw [div_pow,hgf,hgf,hper z hz,div_self (hfn z hz)]
  have hqm : MapsTo q U ({1,-1} : Set ℂ) := by
    intro z hz
    have h := hqsq z hz
    have hp : (q z - 1) * (q z + 1) = 0 := calc
      _ = q z ^ 2 - 1 := by ring
      _ = 0 := by rw [h,sub_self]
    rcases mul_eq_zero.mp hp with hp | hp
    · exact Or.inl (sub_eq_zero.mp hp)
    · exact Or.inr (by simpa only [mem_singleton_iff,eq_neg_iff_add_eq_zero] using hp)
  have hdis : IsDiscrete ({1,-1} : Set ℂ) :=
    ((finite_singleton (-1 : ℂ)).insert 1).isDiscrete
  intro z hz
  have hz' : z + (p : ℂ) ∈ U := analyticDetStrip_add_real p hz
  have hc := hcv.isPreconnected.constant_of_mapsTo hdis hqc hqm hz' hz
  have hde (x : ℂ) (hx : x ∈ U) : g (x+(p : ℂ)) = q x * g x :=
    (eq_div_iff (hgn x hx)).mp rfl |>.symm
  calc
    g (z + (p : ℂ) + (p : ℂ)) = q (z + (p : ℂ)) * g (z + (p : ℂ)) := hde _ hz'
    _ = q z * (q z * g z) := by rw [hc,hde z hz]
    _ = g z := by rw [← mul_assoc,← pow_two,hqsq z hz,one_mul]

/-- Normalize an analytic 2×2 cocycle exactly to determinant one on
the doubled cover, not merely to determinant of modulus one. -/
theorem analyticDetSquareRoot_normalize {l r p : ℝ} (hlr : l < r)
    (A : ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    (hA : ∀ i j, DifferentiableOn ℂ (fun z => A z i j) (analyticDetStrip l r))
    (hn : ∀ z ∈ analyticDetStrip l r, (A z).det ≠ 0)
    (hp : ∀ z ∈ analyticDetStrip l r, A (z+(p : ℂ)) = A z) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (analyticDetStrip l r) ∧
      (∀ z ∈ analyticDetStrip l r, g z ^ 2 = (A z).det) ∧
      (∀ z ∈ analyticDetStrip l r, g (z+(p : ℂ)+(p : ℂ)) = g z) ∧
      (∀ i j, AnalyticOnNhd ℂ (fun z => (g z)⁻¹ * A z i j) (analyticDetStrip l r)) ∧
      (∀ z ∈ analyticDetStrip l r, ((g z)⁻¹ • A z).det = 1) ∧
      (∀ z ∈ analyticDetStrip l r,
        (g (z+(p : ℂ)+(p : ℂ)))⁻¹ • A (z+(p : ℂ)+(p : ℂ)) = (g z)⁻¹ • A z) := by
  have hd : DifferentiableOn ℂ (fun z => (A z).det) (analyticDetStrip l r) := by
    simp only [Matrix.det_fin_two]
    exact (hA 0 0 |>.mul (hA 1 1)).sub (hA 0 1 |>.mul (hA 1 0))
  obtain ⟨g,hgc,hgf,hgp⟩ := analyticDetSquareRoot_double_period hlr hd hn (fun z hz => by rw [hp z hz])
  have hg0 (z : ℂ) (hz : z ∈ analyticDetStrip l r) : g z ≠ 0 :=
    fun h => hn z hz (by rw [← hgf z hz,h]; norm_num)
  refine ⟨g,hgc,hgf,hgp,?_,?_,?_⟩
  · intro i j
    exact ((hgc.differentiableOn.inv hg0).mul (hA i j)).analyticOnNhd
      (analyticDetStrip_open l r)
  · intro z hz
    rw [Matrix.det_smul,Fintype.card_fin,← hgf z hz,← mul_pow,inv_mul_cancel₀ (hg0 z hz),one_pow]
  · intro z hz
    rw [hgp z hz,hp (z+(p : ℂ)) (analyticDetStrip_add_real p hz),hp z hz]

end ExtendedHarper
