import ExtendedHarper.CocyclePolynomialDegree
import ExtendedHarper.ShiftedJacobiGrowth

/-! The manuscript transfer has bounded Laurent degree before modulus
normalization, including on nonzero shifted phase circles. -/

noncomputable section
namespace ExtendedHarper
open MeasureTheory
open scoped Matrix
local notation "𝕋" => AddCircle PhasePeriod
local notation "w" => (fun θ : 𝕋 => fourier 1 θ)
local notation "I" => Complex.I
set_option maxHeartbeats 1000000

private theorem phaseCharacter_real (r : ℝ) :
    w (r : 𝕋) = Complex.exp ((r : ℂ)*I) := by
  change fourier 1 (r : 𝕋) = _
  rw [fourier_coe_apply]
  congr 1
  simp only [PhasePeriod,Complex.ofReal_mul,Complex.ofReal_ofNat,Int.cast_one,mul_one]
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  <;> ring

private theorem phaseCharacter_shifted (r : ℝ) (b : ℂ) :
    Complex.exp (((r : ℂ)+b)*I) = Complex.exp (b*I)*w (r : 𝕋) := by
  rw [add_mul,Complex.exp_add,phaseCharacter_real,mul_comm]

private theorem phaseCharacter_shifted_inv (r : ℝ) (b : ℂ) :
    Complex.exp (-((r : ℂ)+b)*I) = Complex.exp (-b*I)*(w (r : 𝕋))⁻¹ := by
  rw [neg_mul,Complex.exp_neg,phaseCharacter_shifted,mul_inv,neg_mul,Complex.exp_neg]

private def shiftBondLaurent (C D x s : ℝ) (b : ℂ) (θ : 𝕋) : ℂ :=
  (s*x : ℝ) + (C*Complex.exp (-b*I))*(w θ)⁻¹ + ((s^2*D : ℝ)*Complex.exp (b*I))*w θ

private def shiftBondReverseLaurent (C D x s : ℝ) (b : ℂ) (θ : 𝕋) : ℂ :=
  (s*x : ℝ) + (C*Complex.exp (b*I))*w θ + ((s^2*D : ℝ)*Complex.exp (-b*I))*(w θ)⁻¹

private theorem shiftBondLaurent_polynomial (C D x s : ℝ) (b : ℂ) :
    PhasePolynomial 1 (shiftBondLaurent C D x s b) :=
  ((PhasePolynomial.constant ((s*x : ℝ) : ℂ)).mono (by omega) |>.add
    (PhasePolynomial.inv_character.const_mul (C*Complex.exp (-b*I)))).add
    (PhasePolynomial.character.const_mul ((s^2*D : ℝ)*Complex.exp (b*I)))

private theorem shiftBondReverseLaurent_polynomial (C D x s : ℝ) (b : ℂ) :
    PhasePolynomial 1 (shiftBondReverseLaurent C D x s b) :=
  ((PhasePolynomial.constant ((s*x : ℝ) : ℂ)).mono (by omega) |>.add
    (PhasePolynomial.character.const_mul (C*Complex.exp (b*I)))).add
    (PhasePolynomial.inv_character.const_mul ((s^2*D : ℝ)*Complex.exp (-b*I)))

theorem shiftedCircleTransfer_polynomial (C D x y s α ε : ℝ) (z : ℂ) (i j : Fin 2) :
    PhasePolynomial 2 (fun θ => shiftedCircleTransfer C D x y s α ε z θ i j) := by
  let b := (ε : ℂ)*I
  let b' := b+((Real.pi*α : ℝ) : ℂ)
  have hv : PhasePolynomial 1 (fun θ =>
    z-(((s*y : ℝ)*Complex.exp (b*I))*w θ+((s*y : ℝ)*Complex.exp (-b*I))*(w θ)⁻¹)) :=
    ((PhasePolynomial.constant z).mono (by omega)).sub
      ((PhasePolynomial.character.const_mul _).add (PhasePolynomial.inv_character.const_mul _))
  fin_cases i <;> fin_cases j
  · apply (hv.mono (by decide)).congr
    funext θ
    obtain ⟨r,rfl⟩ := QuotientAddGroup.mk_surjective θ
    change _ = shiftedCircleTransfer C D x y s α ε z (r : 𝕋) 0 0
    rw [shiftedCircleTransfer_repr]
    change _ = z-2*(s*y : ℝ)*Complex.cos ((r : ℂ)+b)
    unfold Complex.cos
    rw [phaseCharacter_shifted,phaseCharacter_shifted_inv]
    ring
  · apply ((PhasePolynomial.constant (-1)).mono (by decide : 0 ≤ 2)).congr
    funext θ
    obtain ⟨r,rfl⟩ := QuotientAddGroup.mk_surjective θ
    rw [shiftedCircleTransfer_repr]
    rfl
  · apply ((shiftBondLaurent_polynomial C D x s b').mul
      (shiftBondReverseLaurent_polynomial C D x s b')).congr
    funext θ
    obtain ⟨r,rfl⟩ := QuotientAddGroup.mk_surjective θ
    rw [shiftedCircleTransfer_repr]
    change _ = squaredAnalyticBond C D x s α ((r : ℂ)+b)
    unfold shiftBondLaurent shiftBondReverseLaurent squaredAnalyticBond complexBond complexBondReverse
    rw [show (r : ℂ)+b+((Real.pi*α : ℝ) : ℂ) = (r : ℂ)+b' by exact add_assoc ..,
      phaseCharacter_shifted,phaseCharacter_shifted_inv]
    ring
  · apply ((PhasePolynomial.constant 0).mono (by decide : 0 ≤ 2)).congr
    funext θ
    obtain ⟨r,rfl⟩ := QuotientAddGroup.mk_surjective θ
    rw [shiftedCircleTransfer_repr]
    rfl

#print axioms shiftedCircleTransfer_polynomial
end ExtendedHarper
