import ExtendedHarper.Covariance
import ExtendedHarper.LandauGauge
import Mathlib.Analysis.Fourier.AddCircle

/-! The partial Fourier transform in §2.2. The minus sign in synthesis
is fixed by the paper's convention that a straight hop evaluates at
`(j+u,k+v)`, not at `(j-u,k-v)`. -/

noncomputable section

namespace ExtendedHarper

open Set Filter Topology MeasureTheory
open scoped InnerProductSpace

abbrev PhasePeriod : ℝ := 2 * Real.pi
instance phasePeriod_pos : Fact (0 < PhasePeriod) := ⟨by dsimp [PhasePeriod]; positivity⟩

abbrev PhaseFibre := Lp ℂ 2 (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)
abbrev FourierRows := lp (fun _ : ℤ => PhaseFibre) 2
abbrev TransverseCoeffs := lp (fun _ : ℤ => ℂ) 2

private def rowPoint (j k : ℤ) : ℂ →ₗᵢ[ℂ] Plane where
  __ := (lp.singleContinuousLinearMap ℂ (fun _ : Site => ℂ) 2 (j,-k)).toLinearMap
  norm_map' z := by
    change ‖(lp.single 2 (j,-k) z : Plane)‖ = ‖z‖
    exact lp.norm_single (E := fun _ : Site => ℂ) (p := 2) (by norm_num) (j,-k) z

private theorem rowPoint_orthogonal (j : ℤ) :
    OrthogonalFamily ℂ (fun _ : ℤ => ℂ) (rowPoint j) := by
  classical
  intro k l hkl z w
  change inner ℂ (lp.single 2 (j,-k) z : Plane) (lp.single 2 (j,-l) w) = 0
  rw [lp.inner_single_left, lp.single_apply_ne (E := fun _ : Site => ℂ) 2 (j,-l) w
    (fun h => hkl (neg_injective (congrArg Prod.snd h)))]
  simp

private def insertTransverseCoeffs (j : ℤ) : TransverseCoeffs →ₗᵢ[ℂ] Plane :=
  (rowPoint_orthogonal j).linearIsometry

private theorem insertTransverseCoeffs_zero_off (j : ℤ) (x : TransverseCoeffs)
    (p : Site) (hp : p.1 ≠ j) : insertTransverseCoeffs j x p = 0 := by
  let ev := lp.evalCLM ℂ (fun _ : Site => ℂ) 2 p
  have h := ((rowPoint_orthogonal j).hasSum_linearIsometry x).map ev ev.continuous
  change HasSum (fun k => (lp.single 2 (j,-k) (x k) : Plane) p)
    (insertTransverseCoeffs j x p) at h
  have hz (k : ℤ) : (lp.single 2 (j,-k) (x k) : Plane) p = 0 :=
    lp.single_apply_ne (E := fun _ : Site => ℂ) 2 (j,-k) (x k)
      (fun he => hp (congrArg Prod.fst he))
  rw [show (fun k => (lp.single 2 (j,-k) (x k) : Plane) p) = (fun _ => (0 : ℂ)) from funext hz] at h
  exact h.unique (by simp)

private def phaseFourierBasis : HilbertBasis ℤ ℂ PhaseFibre :=
  @fourierBasis PhasePeriod phasePeriod_pos

private def insertPhaseRow (j : ℤ) : PhaseFibre →ₗᵢ[ℂ] Plane :=
  (insertTransverseCoeffs j).comp phaseFourierBasis.repr.toLinearIsometry

private theorem insertPhaseRow_orthogonal :
    OrthogonalFamily ℂ (fun _ : ℤ => PhaseFibre) insertPhaseRow := by
  intro j l hjl f g
  rw [lp.inner_eq_tsum]
  have hzero (p : Site) : inner ℂ (insertPhaseRow j f p) (insertPhaseRow l g p) = 0 := by
    by_cases h : p.1 = j
    · have hl : p.1 ≠ l := h ▸ hjl
      change inner ℂ (insertTransverseCoeffs j (phaseFourierBasis.repr f) p)
        (insertTransverseCoeffs l (phaseFourierBasis.repr g) p) = 0
      rw [insertTransverseCoeffs_zero_off _ _ _ hl, inner_zero_right]
    · change inner ℂ (insertTransverseCoeffs j (phaseFourierBasis.repr f) p)
        (insertTransverseCoeffs l (phaseFourierBasis.repr g) p) = 0
      rw [insertTransverseCoeffs_zero_off _ _ _ h, inner_zero_left]
  simp_rw [hzero]
  simp

private theorem insertPhaseRow_basis (j k : ℤ) :
    insertPhaseRow j (phaseFourierBasis k) = siteVector (j,-k) := by
  classical
  change insertTransverseCoeffs j (phaseFourierBasis.repr (phaseFourierBasis k)) = _
  rw [phaseFourierBasis.repr_self]
  exact (rowPoint_orthogonal j).linearIsometry_apply_single (i := k) 1

private theorem insertPhaseRow_hilbertSum :
    IsHilbertSum ℂ (fun _ : ℤ => PhaseFibre) insertPhaseRow := by
  apply IsHilbertSum.mk insertPhaseRow_orthogonal
  intro f _
  let S := ⨆ j, LinearMap.range (insertPhaseRow j).toLinearMap
  change f ∈ S.topologicalClosure
  have h : HasSum (fun p : Site => (lp.single 2 p (f p) : Plane)) f :=
    lp.hasSum_single (by norm_num) f
  apply mem_closure_of_tendsto h
  apply Eventually.of_forall
  intro s
  apply Submodule.sum_mem
  intro p _
  rcases p with ⟨j,k⟩
  have hb : siteVector (j,k) ∈ S := by
    apply (le_iSup (fun j => LinearMap.range (insertPhaseRow j).toLinearMap) j)
    refine ⟨phaseFourierBasis (-k), ?_⟩
    change insertPhaseRow j (phaseFourierBasis (-k)) = _
    rw [insertPhaseRow_basis, neg_neg]
  have hh := S.smul_mem (f (j,k)) hb
  change (f (j,k)) • lp.single 2 (j,k) (1 : ℂ) ∈ S at hh
  rw [← lp.single_smul, smul_eq_mul, mul_one] at hh
  exact hh

/-- Unitary transverse Fourier transform from the plane to the Hilbert sum
of phase functions, one copy of the phase circle for each longitudinal site. -/
def transverseFourier : Plane ≃ₗᵢ[ℂ] FourierRows :=
  insertPhaseRow_hilbertSum.linearIsometryEquiv

/-- A point mass at `(j,k)` becomes the `j`th row times the character
`exp(-i k φ)`. -/
theorem transverseFourier_siteVector (j k : ℤ) :
    transverseFourier (siteVector (j,k)) =
      lp.single 2 j (@fourierLp PhasePeriod phasePeriod_pos 2 _ (-k)) := by
  apply transverseFourier.symm.injective
  rw [LinearIsometryEquiv.symm_apply_apply]
  change siteVector (j,k) = insertPhaseRow_hilbertSum.linearIsometryEquiv.symm
    (lp.single 2 j (@fourierLp PhasePeriod phasePeriod_pos 2 _ (-k)))
  rw [insertPhaseRow_hilbertSum.linearIsometryEquiv_symm_apply_single]
  have hk : @fourierLp PhasePeriod phasePeriod_pos 2 _ (-k) = phaseFourierBasis (-k) :=
    (congrFun (@coe_fourierBasis PhasePeriod phasePeriod_pos) (-k)).symm
  rw [hk, insertPhaseRow_basis, neg_neg]

theorem transverseFourier_origin :
    transverseFourier origin = lp.single 2 (0 : ℤ)
      (@fourierLp PhasePeriod phasePeriod_pos 2 _ 0) := by
  change transverseFourier (siteVector (0,0)) = _
  simpa only [neg_zero] using transverseFourier_siteVector 0 0

#print axioms transverseFourier_siteVector

end ExtendedHarper
