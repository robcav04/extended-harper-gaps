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

end ExtendedHarper
