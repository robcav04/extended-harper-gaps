import ExtendedHarper.WeakGapCarrier
import ExtendedHarper.ResponseLiftBounds

/-! At the common real momentum, elimination is linear in the two
retained components. This makes the carrier factor exact before adding
the decaying multipliers. -/

noncomputable section
open scoped BigOperators ComplexConjugate
namespace ExtendedHarper

def secondCarrier (w C s y φ : ℝ) (R : ℤ) (h : ℕ) (u v t E : ℂ)
    (iPlus iMinus : Fin 2) : ℤ →₀ ℂ :=
  let νPlus := resonantHarmonic h iPlus
  let phase (ν : ℤ) := Reflection.phase (((ν-νPlus : ℤ) : ℝ)*φ)
  Finsupp.single (resonantHarmonic h iMinus) (phase (resonantHarmonic h iMinus)) +
    ∑ i : HarmonicInterior h, Finsupp.single i.val
      (phase i.val * complexGuardLift w C s y R h u v t E (fun j => if j = iPlus then 0 else 1) i)

set_option maxHeartbeats 1500000 in
theorem lift_affine_in_resonance (w C s y φ : ℝ) (R : ℤ) (h : ℕ)
    (u v t E r : ℂ) (iPlus iMinus : Fin 2) :
    responseLiftCoefficients w C s y φ R h u v t E r iPlus iMinus =
      responseLiftCoefficients w C s y φ R h u v t E 0 iPlus iMinus +
        r • secondCarrier w C s y φ R h u v t E iPlus iMinus := by
  have hp : responsePair iPlus r =
      responsePair iPlus 0+r • (fun j => if j = iPlus then 0 else (1 : ℂ)) := by
    ext j
    by_cases hj : j = iPlus <;> simp [responsePair,hj]
  have hf : complexGuardLift w C s y R h u v t E (responsePair iPlus r) =
      complexGuardLift w C s y R h u v t E (responsePair iPlus 0) +
        r • complexGuardLift w C s y R h u v t E (fun j => if j = iPlus then 0 else 1) := by
    simp only [hp,complexGuardLift,Matrix.mulVec_add,Matrix.mulVec_smul]
  unfold responseLiftCoefficients secondCarrier
  rw [hf]
  simp only [mul_zero,Finsupp.single_zero,add_zero,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    smul_add,Finset.smul_sum,Finsupp.smul_single,mul_add,Finsupp.single_add,Finset.sum_add_distrib]
  simp_rw [mul_left_comm r]
  rw [mul_comm (Reflection.phase (((resonantHarmonic h iMinus-resonantHarmonic h iPlus : ℤ) : ℝ)*φ)) r]
  ac_nf
  first | rfl | exact add_left_comm _ _ _

private theorem carrier_demod_single (w : ℝ) (R : ℤ) (h : ℕ)
    (t : ℂ) (j ν : ℤ) (z : ℂ) :
    harmonicWave w R h t j (Finsupp.single ν z) / complexCarrier t j =
      z * Reflection.phase (harmonicMomentum w R h ν * (j : ℝ)) := by
  simp only [harmonicWave, Finsupp.linearCombination_single, smul_eq_mul]
  change z * complexCarrier (t + (harmonicMomentum w R h ν : ℂ)) j /
      complexCarrier t j = _
  have he : complexCarrier (t + (harmonicMomentum w R h ν : ℂ)) j =
      complexCarrier t j * Reflection.phase (harmonicMomentum w R h ν*(j : ℝ)) := by
    unfold complexCarrier Reflection.phase
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [he]
  field_simp [complexCarrier, Complex.exp_ne_zero]

/-- An auxiliary envelope changes no demodulated Fourier coefficient. -/
theorem demodulated_carrier_independent (w : ℝ) (R : ℤ) (h : ℕ)
    (t T : ℂ) (a : ℤ →₀ ℂ) (j : ℤ) :
    harmonicWave w R h T j a / complexCarrier T j =
      harmonicWave w R h t j a / complexCarrier t j := by
  induction a using Finsupp.induction_linear with
  | zero => simp [harmonicWave]
  | add f g hf hg =>
    simp only [harmonicWave,map_add,add_div] at hf hg ⊢
    rw [hf,hg]
  | single ν z => rw [carrier_demod_single,carrier_demod_single]

/-- Only the eliminated coefficients change when the common offset is
varied: the two resonant carriers cancel exactly in the difference. -/
theorem demodulated_offset_difference (w C s y φ : ℝ) (R : ℤ) (h : ℕ)
    (u v t T E r : ℂ) (iPlus iMinus : Fin 2) (j : ℤ) (M : ℝ)
    (hM : ∀ i : HarmonicInterior h,
      ‖complexGuardLift w C s y R h u v T E (responsePair iPlus r) i-
        complexGuardLift w C s y R h u v t E (responsePair iPlus r) i‖ ≤ M) :
    let ψ (Z : ℂ) := harmonicWave w R h Z j
      (responseLiftCoefficients w C s y φ R h u v Z E r iPlus iMinus) /
        complexCarrier Z j
    ‖ψ T-ψ t‖ ≤ (Fintype.card (HarmonicInterior h) : ℝ)*M := by
  intro ψ
  let g (ν : ℤ) := Reflection.phase (((ν-resonantHarmonic h iPlus : ℤ) : ℝ)*φ)
  let ℓ (ν : ℤ) := Reflection.phase (harmonicMomentum w R h ν*(j : ℝ))
  let a (Z : ℂ) := complexGuardLift w C s y R h u v Z E (responsePair iPlus r)
  let c := ℓ (resonantHarmonic h iPlus)+g (resonantHarmonic h iMinus)*r*ℓ (resonantHarmonic h iMinus)
  have hψ (Z : ℂ) :
      ψ Z = c+(∑ i : HarmonicInterior h, g i.val*a Z i*ℓ i.val) := by
    simp only [ψ,responseLiftCoefficients,map_add,map_sum,add_div,Finset.sum_div,
      carrier_demod_single,one_mul,c,ℓ,g,a]
  rw [hψ T,hψ t,add_sub_add_left_eq_sub,← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i : HarmonicInterior h, ‖g i.val*a T i*ℓ i.val-g i.val*a t i*ℓ i.val‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _ : HarmonicInterior h, M := by
      apply Finset.sum_le_sum
      intro i _
      rw [show g i.val*a T i*ℓ i.val-g i.val*a t i*ℓ i.val = g i.val*(a T i-a t i)*ℓ i.val by ring]
      simp only [norm_mul, g, ℓ, phase_norm, one_mul, mul_one]
      exact hM i
    _ = _ := by simp [nsmul_eq_mul]

/-- After removing the common envelope each value is the sum of an
unmixed first carrier and a scalar multiple of the unmixed second one. -/
theorem demodulated_wave_affine (w C s y φ : ℝ) (R : ℤ) (h : ℕ)
    (u v t E r : ℂ) (iPlus iMinus : Fin 2) (j : ℤ) :
    let ψ (r : ℂ) := harmonicWave w R h t j
      (responseLiftCoefficients w C s y φ R h u v t E r iPlus iMinus) /
        complexCarrier t j
    ψ r = ψ 0+r*(ψ 1-ψ 0) := by
  intro ψ
  let ψ₂ := harmonicWave w R h t j (secondCarrier w C s y φ R h u v t E iPlus iMinus) /
    complexCarrier t j
  have hψ (r : ℂ) : ψ r = ψ 0+r*ψ₂ := by
    dsimp only [ψ,ψ₂]
    rw [lift_affine_in_resonance w C s y φ R h u v t E r iPlus iMinus, map_add,map_smul,add_div]
    simp only [smul_eq_mul, mul_div_assoc]
  rw [hψ r,hψ 1,one_mul]
  ring

end ExtendedHarper
