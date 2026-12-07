import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic

/-! # Signed reflection product

The factor reflection of Lemma 3.1, Step 1, in power-series form. The substitution
`X ↦ qX` implements the finite magnetic shift algebra. Everything used at order `h`
involves only the first `h+1` coefficients; the power series are a convenient notation
for these finite computations. -/

noncomputable section
open PowerSeries
open scoped PowerSeries

namespace ExtendedHarper.Reflection

variable {K : Type*} [Field K]

def binom (b : K) : K⟦X⟧ := 1 + C b * X

def gaugeCoeff (q b : K) : ℕ → K
  | 0 => 1
  | n + 1 => (b * q ^ n * gaugeCoeff q b n) / (1 - q ^ (n + 1))

def gauge (q b : K) : K⟦X⟧ := PowerSeries.mk (gaugeCoeff q b)

@[simp] theorem gauge_coeff_zero (q b : K) : coeff 0 (gauge q b) = 1 := by
  simp [gauge, gaugeCoeff]

@[simp] theorem constantCoeff_rescale (q : K) (f : K⟦X⟧) :
    constantCoeff (rescale q f) = constantCoeff f := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul,
    coeff_zero_eq_constantCoeff_apply]

@[simp] theorem gauge_constantCoeff (q b : K) : constantCoeff (gauge q b) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, gauge_coeff_zero]

/-- After moving one bond factor to the return wave, only single steps remain. -/
def single (q k c a b y : K) (f : K⟦X⟧) : K⟦X⟧ :=
  C (c * k) * binom a * rescale q f +
    C (c * k⁻¹) * binom (b * q⁻¹) * rescale q⁻¹ f + C y * X * f

def residual (L : K⟦X⟧ → K⟦X⟧) (E : K) (f : K⟦X⟧) : K⟦X⟧ := L f - C E * f

end ExtendedHarper.Reflection
