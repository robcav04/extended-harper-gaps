import ExtendedHarper.TransverseFourier

/-! The checked transverse transform turns straight Landau hops into the
row action of §2.2, with the printed positive sign of the momentum. -/

noncomputable section

namespace ExtendedHarper

open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ENNReal

private abbrev phaseMeasure := @AddCircle.haarAddCircle PhasePeriod phasePeriod_pos

private theorem character_norm (m : ℤ) (φ : AddCircle PhasePeriod) :
    ‖fourier m φ‖ = 1 := Circle.norm_coe _

private theorem characterMul_mem (m : ℤ) (f : PhaseFibre) :
    MemLp (fun φ => fourier m φ * f φ) 2 phaseMeasure :=
  (Lp.memLp f).of_le_mul (c := 1)
    ((fourier m).continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
    (Eventually.of_forall fun φ => by rw [norm_mul, character_norm, one_mul])

private def characterMulFun (m : ℤ) (f : PhaseFibre) : PhaseFibre :=
  (characterMul_mem m f).toLp _

private theorem characterMulFun_coe (m : ℤ) (f : PhaseFibre) :
    ⇑(characterMulFun m f) =ᵐ[phaseMeasure] fun φ => fourier m φ * f φ :=
  (characterMul_mem m f).coeFn_toLp

/-- Multiplication by the phase circle character, as a bounded linear map. -/
def characterMul (m : ℤ) : PhaseFibre →L[ℂ] PhaseFibre :=
  ({ toFun := characterMulFun m
     map_add' := fun f g => by
       apply Lp.ext
       filter_upwards [characterMulFun_coe m (f+g), characterMulFun_coe m f,
         characterMulFun_coe m g, Lp.coeFn_add f g,
         Lp.coeFn_add (characterMulFun m f) (characterMulFun m g)] with φ ha hf hg hfg hout
       simp only [Pi.add_apply] at hfg hout
       rw [ha, hfg, hout, hf, hg, mul_add]
     map_smul' := fun z f => by
       apply Lp.ext
       filter_upwards [characterMulFun_coe m (z • f), characterMulFun_coe m f,
         Lp.coeFn_smul z f, Lp.coeFn_smul z (characterMulFun m f)] with φ ha hf hz hout
       simp only [Pi.smul_apply, smul_eq_mul] at hz hout
       simp only [RingHom.id_apply]
       rw [ha, hz, hout, hf, mul_left_comm] } : PhaseFibre →ₗ[ℂ] PhaseFibre).mkContinuous 1
     (fun f => by
       change ‖characterMulFun m f‖ ≤ 1 * ‖f‖
       rw [one_mul]
       apply Lp.norm_le_norm_of_ae_le
       filter_upwards [characterMulFun_coe m f] with φ hφ
       rw [hφ, norm_mul, character_norm, one_mul])

theorem characterMul_coe (m : ℤ) (f : PhaseFibre) :
    ⇑(characterMul m f) =ᵐ[phaseMeasure] fun φ => fourier m φ * f φ :=
  characterMulFun_coe m f

theorem characterMul_fourier (m n : ℤ) :
    characterMul m (@fourierLp PhasePeriod phasePeriod_pos 2 _ n) =
      @fourierLp PhasePeriod phasePeriod_pos 2 _ (m+n) := by
  apply Lp.ext
  filter_upwards [characterMul_coe m (@fourierLp PhasePeriod phasePeriod_pos 2 _ n),
    @coeFn_fourierLp PhasePeriod phasePeriod_pos 2 _ n,
    @coeFn_fourierLp PhasePeriod phasePeriod_pos 2 _ (m+n)] with φ h₁ h₂ h₃
  rw [h₁, h₂, h₃, fourier_add]

private theorem landauHop_siteVector (α : ℝ) (v p : Site) :
    landauHop α v (siteVector p) =
      intMagneticPhase α (landauExponent v (p-v)) • siteVector (p-v) := by
  classical
  ext q
  rw [landauHop_apply]
  change intMagneticPhase α (landauExponent v q) * siteVector p (q+v) =
    intMagneticPhase α (landauExponent v (p-v)) * siteVector (p-v) q
  by_cases h : q = p-v
  · subst q
    rw [sub_add_cancel]
    simp [siteVector]
  · have hc : q+v ≠ p := fun he => h (eq_sub_of_add_eq he)
    simp [siteVector, hc, h]

private abbrev rowEval (j : ℤ) : FourierRows →L[ℂ] PhaseFibre :=
  lp.evalCLM ℂ (fun _ : ℤ => PhaseFibre) 2 j

private abbrev fourierCLM : Plane →L[ℂ] FourierRows :=
  transverseFourier.toLinearIsometry.toContinuousLinearMap

private theorem transverseFourier_siteVector_pair (p : Site) :
    transverseFourier (siteVector p) =
      lp.single 2 p.1 (@fourierLp PhasePeriod phasePeriod_pos 2 _ (-p.2)) := by
  rcases p with ⟨j,k⟩
  exact transverseFourier_siteVector j k

private theorem transverse_straight_on_point (α : ℝ) (v p : Site) (j : ℤ) :
    transverseFourier (landauHop α v (siteVector p)) j =
      intMagneticPhase α (landauExponent v (j,0)) •
        characterMul v.2 (transverseFourier (siteVector p) (j+v.1)) := by
  classical
  rw [landauHop_siteVector, map_smul, transverseFourier_siteVector_pair,
    transverseFourier_siteVector_pair]
  have hj : j + v.1 = p.1 ↔ j = p.1-v.1 := by omega
  by_cases h : j = p.1-v.1
  · rw [show j = (p-v).1 from h]
    have h₁ : (p-v).1 + v.1 = p.1 := sub_add_cancel _ _
    rw [h₁, lp.single_apply_self]
    simp only [lp.coeFn_smul, Pi.smul_apply, lp.single_apply_self]
    congr 1
    rw [characterMul_fourier]
    congr 1
    change -(p.2-v.2) = v.2 + -p.2
    omega
  · have hl : j ≠ (p-v).1 := h
    have hr : j+v.1 ≠ p.1 := fun he => h (hj.mp he)
    simp only [lp.coeFn_smul, Pi.smul_apply, lp.single_apply_ne (E := fun _ : ℤ => PhaseFibre)
      2 (p-v).1 _ hl, lp.single_apply_ne (E := fun _ : ℤ => PhaseFibre) 2 p.1 _ hr, map_zero, smul_zero]

/-- The straight-hop identity on the full Hilbert space, not just
trigonometric polynomials. -/
theorem transverse_straight_hop (α : ℝ) (v : Site) (f : Plane) (j : ℤ) :
    transverseFourier (landauHop α v f) j =
      intMagneticPhase α (landauExponent v (j,0)) •
        characterMul v.2 (transverseFourier f (j+v.1)) := by
  let A : Plane →L[ℂ] PhaseFibre := (rowEval j).comp (fourierCLM.comp (landauHop α v))
  let B : Plane →L[ℂ] PhaseFibre := intMagneticPhase α (landauExponent v (j,0)) •
    (characterMul v.2).comp ((rowEval (j+v.1)).comp fourierCLM)
  suffices h : A = B from congrArg (fun U : Plane →L[ℂ] PhaseFibre => U f) h
  apply lp.ext_continuousLinearMap (by norm_num)
  intro p
  apply ContinuousLinearMap.ext
  intro z
  change A (lp.single 2 p z) = B (lp.single 2 p z)
  have hz : (lp.single 2 p z : Plane) = z • siteVector p := by
    rw [siteVector, ← lp.single_smul, smul_eq_mul, mul_one]
  rw [hz, map_smul, map_smul]
  congr 1
  exact transverse_straight_on_point α v p j

/-- On a representative real angle the coefficient is exactly
`exp (i v (φ + 2 j w + u w))` with `w = π α`. -/
theorem transverse_hop_phase (α φ : ℝ) (j : ℤ) (v : Site) :
    intMagneticPhase α (landauExponent v (j,0)) *
      fourier v.2 (φ : AddCircle PhasePeriod) =
    Complex.exp (Complex.I * (v.2 : ℂ) *
      ((φ : ℂ) + 2 * (j : ℂ) * (Real.pi : ℂ) * (α : ℂ) +
        (v.1 : ℂ) * (Real.pi : ℂ) * (α : ℂ))) := by
  rw [fourier_coe_apply, intMagneticPhase, ← Complex.exp_add]
  congr 1
  simp only [PhasePeriod, landauExponent, Complex.ofReal_mul, Complex.ofReal_ofNat]
  push_cast
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp [hp]
  ring

#print axioms transverse_straight_hop
#print axioms transverse_hop_phase

end ExtendedHarper
