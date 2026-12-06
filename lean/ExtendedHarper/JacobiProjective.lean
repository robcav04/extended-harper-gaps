import ExtendedHarper.JacobiUnstableData
import ExtendedHarper.JacobiLabelModulus

/-! Local projective charts for the invariant line; the doubled angle
removes the sign ambiguity of a real two-component representative. -/

noncomputable section
open Filter Topology Set
open scoped ComplexConjugate
namespace ExtendedHarper
set_option maxHeartbeats 1100000

def realPairComplex (v : Fin 2 → ℝ) : ℂ :=
  (v 0 : ℂ) + (v 1 : ℂ)*Complex.I

theorem realPairComplex_ne_zero {v : Fin 2 → ℝ} (hv : v ≠ 0) :
    realPairComplex v ≠ 0 := by
  intro hz
  have h₀ := congrArg Complex.re hz
  have h₁ := congrArg Complex.im hz
  simp [realPairComplex,Complex.mul_re] at h₀
  simp [realPairComplex,Complex.mul_im] at h₁
  apply hv
  funext i
  fin_cases i <;> assumption

def realProjectiveValue (v : Fin 2 → ℝ) : ℂ :=
  realPairComplex v / conj (realPairComplex v)

theorem realProjectiveValue_norm {v : Fin 2 → ℝ} (hv : v ≠ 0) :
    ‖realProjectiveValue v‖ = 1 := by
  rw [realProjectiveValue,norm_div,Complex.norm_conj,div_self (norm_ne_zero_iff.mpr (realPairComplex_ne_zero hv))]

theorem realProjectiveValue_smul (v : Fin 2 → ℝ) {c : ℝ} (hc : c ≠ 0) :
    realProjectiveValue (c • v) = realProjectiveValue v := by
  have he : realPairComplex (c • v) = (c : ℂ)*realPairComplex v := by
    simp [realPairComplex,Complex.ofReal_mul]
    ring
  rw [realProjectiveValue,he,map_mul,Complex.conj_ofReal,mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr hc)]
  rfl

theorem realProjectiveValue_continuousAt {v : Fin 2 → ℝ} (hv : v ≠ 0) :
    ContinuousAt realProjectiveValue v := by
  have h : Continuous realPairComplex := by
    exact (Complex.continuous_ofReal.comp (continuous_apply 0)).add
      ((Complex.continuous_ofReal.comp (continuous_apply 1)).mul continuous_const)
  exact h.continuousAt.div (Complex.continuous_conj.continuousAt.comp h.continuousAt)
    ((map_ne_zero (starRingEnd ℂ)).mpr (realPairComplex_ne_zero hv))

private theorem rowGapColumn_continuousAt {X : Type*} [TopologicalSpace X]
    {J : X → RowOperator} {x : X} {E : ℝ} (hc : ContinuousAt J x)
    (hE : (E : ℂ) ∉ spectrum ℂ (J x)) (j n : ℤ) :
    ContinuousAt (fun y => rowGapColumn (J y) E j n) x := by
  let A := fun y => algebraMap ℂ RowOperator (E : ℂ)-J y
  have hA : ContinuousAt A x := continuousAt_const.sub hc
  have hI : ContinuousAt Ring.inverse (A x) :=
    (contDiffAt_ringInverse ℂ (n := 1) (spectrum.notMem_iff.mp hE).unit).continuousAt
  have hEv : Continuous (fun v : Row => v n) := (lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 n).continuous
  exact hEv.continuousAt.comp
    ((ContinuousLinearMap.apply ℂ Row (rowSource j)).continuous.continuousAt.comp (hI.comp hA))

theorem rowRealBoundary_continuousAt {X : Type*} [TopologicalSpace X]
    {J : X → RowOperator} {x : X} {E : ℝ} (hc : ContinuousAt J x)
    (hE : (E : ℂ) ∉ spectrum ℂ (J x)) (k j : ℤ) :
    ContinuousAt (fun y => rowRealBoundary (J y) E k j) x := by
  rw [continuousAt_pi]
  intro i
  fin_cases i
  · exact Complex.continuous_re.continuousAt.comp (rowGapColumn_continuousAt hc hE k j)
  · exact Complex.continuous_re.continuousAt.comp (rowGapColumn_continuousAt hc hE k (j-1))

theorem unstableProjective_continuous {X : Type*} [TopologicalSpace X]
    {J : X → RowOperator} {E : ℝ} (hc : Continuous J)
    (hE : ∀ x, (E : ℂ) ∉ spectrum ℂ (J x)) (hJ : ∀ x, IsSelfAdjoint (J x))
    {a b : X → ℤ → ℝ}
    (hrow : ∀ x, ∀ f : Row, ∀ n,
      J x f n = (a x (n-1) : ℂ)*f (n-1)+(b x n : ℂ)*f n+(a x n : ℂ)*f (n+1))
    (M : ℝ) (hM : ∀ x n, |a x n| ≤ M) (j : ℤ) :
    Continuous (fun x => realProjectiveValue (rowUnstableData (J x) E j)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  let k := rowUnstableSource (J x) E j
  let v := fun y => rowRealBoundary (J y) E k j
  have hv : v x ≠ 0 := rowUnstableData_ne_zero (hE x) (hJ x) (hrow x) j
  have hvc : ContinuousAt v x := by
    rw [continuousAt_pi]
    intro i
    fin_cases i
    · exact Complex.continuous_re.continuousAt.comp (rowGapColumn_continuousAt hc.continuousAt (hE x) k j)
    · exact Complex.continuous_re.continuousAt.comp (rowGapColumn_continuousAt hc.continuousAt (hE x) k (j-1))
  have hne : ∀ᶠ y in 𝓝 x, v y ≠ 0 :=
    hvc.eventually_ne hv
  have hsame : (fun y => realProjectiveValue (rowUnstableData (J y) E j)) =ᶠ[𝓝 x]
      fun y => realProjectiveValue (v y) := by
    filter_upwards [hne] with y hy
    have hu := rowUnstableData_ne_zero (hE y) (hJ y) (hrow y) j
    have hd := realBoundary_det_eq_zero (hE y) (hrow y) M (hM y)
      (rowUnstableSource_ge (J y) E j) (rowUnstableSource_ge (J x) E j)
    obtain ⟨c,hc,he⟩ := eq_nonzero_smul_of_det_zero hu hy hd
    rw [he,realProjectiveValue_smul _ hc]
  exact ((realProjectiveValue_continuousAt hv).comp hvc).congr_of_eventuallyEq hsame

#print axioms unstableProjective_continuous
end ExtendedHarper
