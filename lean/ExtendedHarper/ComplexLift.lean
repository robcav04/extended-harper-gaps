import ExtendedHarper.ReflectedBond
import ExtendedHarper.RowResponse

/-! Complex lifting of the resonant pair of waves for the weak gap (Proposition 3.3 and
Appendix A.1). All inverse powers keep the Laurent continuation of the real-momentum
matrix; the complex carrier is never conjugated. -/

noncomputable section
namespace ExtendedHarper
open scoped ComplexConjugate Matrix

/-- The analytic continuation of the forward crossing to a nonzero
carrier. At a unit carrier, inverse agrees with conjugate. -/
def laurentHop (u v : ℂ) (y : ℝ) (k : ℂ) : ℂ :=
  (y : ℂ) + u * k + v * k⁻¹

/-- Laurent continuation of the adjoint crossing. This is not obtained
by conjugating the complex argument of `laurentHop`. -/
def laurentReverse (u v : ℂ) (y : ℝ) (k : ℂ) : ℂ :=
  (y : ℂ) + conj u * k⁻¹ + conj v * k

/-- Carrier-divided stencil on a complex exponential. For real site
phase the bonds may still use complex conjugation; the carrier does
not. This gives the two Laurent off-diagonal entries at complex offset. -/
theorem complex_carrier_stencil (C s y : ℝ) (u v k q ζ : ℂ)
    (hq : ‖q‖ = 1) :
    conj (reflectedBond C s u v (ζ * conj q)) * k⁻¹ +
      (s : ℂ) * (y : ℂ) * (ζ + conj ζ) +
      reflectedBond C s u v (ζ * q) * k =
    reflectedConstant C s u v * k + conj (reflectedConstant C s u v) * k⁻¹ +
      (s : ℂ) * (ζ * laurentHop u v y (k * q) +
        conj ζ * laurentReverse u v y (k * conj q)) := by
  have hqc : q⁻¹ = conj q := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hq]
    simp
  have hqci : (conj q)⁻¹ = q := by rw [← hqc, inv_inv]
  simp only [reflectedBond, laurentHop, laurentReverse, map_add, map_mul,
    Complex.conj_ofReal, Complex.conj_conj, mul_inv_rev, hqc, hqci]
  ring

end ExtendedHarper
