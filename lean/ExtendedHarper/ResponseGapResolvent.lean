import Mathlib.Analysis.CStarAlgebra.Spectrum
import ExtendedHarper.ReflectedOperator
import ExtendedHarper.DiagonalSpectrum

/-! The reflected row resolvent has a uniform bound in the inner complex
response tube. Separation is measured from the physical plane
gap; the imaginary displacement does not shrink the separation. -/

noncomputable section
namespace ExtendedHarper

open scoped ENNReal Pointwise
open Set spectrum

/-- A normal operator's resolvent is bounded by the inverse of any
strictly positive lower bound on the distance to its complex spectrum. -/
theorem normal_resolvent_bound {A : Type*} [CStarAlgebra A]
    (J : A) [IsStarNormal J] (z : ℂ) (d : ℝ) (hd : 0 < d)
    (hsep : ∀ w ∈ spectrum ℂ J, d ≤ ‖z-w‖) :
    z ∉ spectrum ℂ J ∧ ‖resolvent J z‖ ≤ d⁻¹ := by
  have hz : z ∉ spectrum ℂ J := by
    intro h
    have h' := hsep z h
    rw [sub_self, norm_zero] at h'
    exact hd.not_ge h'
  let hz' : z ∈ resolventSet ℂ J := spectrum.notMem_iff.mp hz
  have hcoe : (hz'.unit : A) = algebraMap ℂ A z - J := rfl
  have hscalar : IsStarNormal (algebraMap ℂ A z) := by
    rw [Algebra.algebraMap_eq_smul_one]
    infer_instance
  let : IsStarNormal (hz'.unit : A) :=
    hcoe.symm ▸ (Algebra.commute_algebraMap_left z (star J)).isStarNormal_sub
  refine ⟨hz,?_⟩
  rw [resolvent_eq hz']
  have hRadius : spectralRadius ℂ (↑hz'.unit⁻¹ : A) ≤ ENNReal.ofReal (d⁻¹) := by
    rw [spectralRadius_eq_of_unital]
    refine iSup₂_le fun w hw => ?_
    rw [← spectrum.map_inv] at hw
    have hw' : w⁻¹ ∈ spectrum ℂ (algebraMap ℂ A z - J) := by
      have hw'' : w⁻¹ ∈ spectrum ℂ (hz'.unit : A) := Set.mem_inv.mp hw
      rwa [hcoe] at hw''
    rw [← spectrum.singleton_sub_eq] at hw'
    obtain ⟨t,ht,v,hv,hEq⟩ := Set.mem_sub.mp hw'
    rw [Set.mem_singleton_iff.mp ht] at hEq
    have hdist := hsep v hv
    rw [hEq,norm_inv] at hdist
    have hwBound : ‖w‖ ≤ d⁻¹ := by
      simpa only [inv_inv] using (inv_anti₀ hd hdist)
    simpa only [ofReal_norm, enorm_eq_nnnorm] using ENNReal.ofReal_le_ofReal hwBound
  rw [IsStarNormal.spectralRadius_eq_nnnorm] at hRadius
  exact ENNReal.ofReal_le_ofReal_iff (inv_nonneg.mpr hd.le) |>.mp (by simpa only [ofReal_norm, enorm_eq_nnnorm] using hRadius)

/-- An interior margin from both real gap endpoints separates the complex
energy from the entire reflected-row spectrum, at every row phase. -/
theorem reflected_gap_resolvent_bound (α C D x y s φ : ℝ) (hα : Irrational α)
    (hC : C ≠ 0) (u v : ℂ) (huv : u+v = (x : ℂ)) (hprod : u*v = ((C*D : ℝ) : ℂ))
    (l r : ℝ) (hg : BoundedGap (hamiltonian α (restoringHops C D x y s)) l r)
    (z : ℂ) (d : ℝ) (hd : 0 < d) (hl : l+d ≤ z.re) (hr : z.re ≤ r-d) :
    let J := reflectedRow α C D x y s φ u v
    z ∉ spectrum ℂ J ∧ ‖resolvent J z‖ ≤ d⁻¹ := by
  intro J
  let : IsStarNormal J := (reflectedRow_selfAdjoint α C D x y s φ u v).isStarNormal
  apply normal_resolvent_bound J z d hd
  intro w hw
  have hs : spectrum ℂ J = spectrum ℂ (hamiltonian α (restoringHops C D x y s)) :=
    (reflectedRow_spectrum_and_green α C D x y s φ hC huv hprod).1.trans
      (diagonalJacobi_spectrum_eq_plane α hα _ _)
  have hspec := (IsSelfAdjoint.spectrumRestricts (A := RowOperator)
    (reflectedRow_selfAdjoint α C D x y s φ u v)).algebraMap_image
  change (algebraMap ℝ ℂ) '' spectrum ℝ J = spectrum ℂ J at hspec
  rw [← hspec] at hw
  obtain ⟨w,hw,rfl⟩ := hw
  have hphys : w ∈ realSpectrum (hamiltonian α (restoringHops C D x y s)) := by
    change ((w : ℂ) ∈ spectrum ℂ (hamiltonian α (restoringHops C D x y s)))
    rw [← hs]
    exact (spectrum.algebraMap_mem_iff ℂ (R := ℝ) (A := RowOperator) (a := J) (r := w)).mpr hw
  have hside : w ≤ l ∨ r ≤ w := by
    by_contra! h
    exact (hg.2.2.2 w h.1 h.2) hphys
  have hdist : d ≤ |z.re-w| := by
    rcases hside with hL | hR
    · exact (show d ≤ z.re-w by linarith).trans (le_abs_self _)
    · exact (show d ≤ -(z.re-w) by linarith).trans (neg_le_abs _)
  change d ≤ ‖z-(w : ℂ)‖
  exact hdist.trans (by simpa only [Complex.sub_re, Complex.ofReal_re] using
    Complex.abs_re_le_norm (z-(w : ℂ)))

/-- In response coordinates `z=e+μX`, a fixed interior bound on the real
part of `X` gives an order-`μ⁻¹` estimate with explicit constants. The
same bound holds throughout the complex tube, uniformly in row phase. -/
theorem reflected_innerTube_resolvent_bound (α C D x y s φ : ℝ) (hα : Irrational α)
    (hC : C ≠ 0) (u v : ℂ) (huv : u+v = (x : ℂ)) (hprod : u*v = ((C*D : ℝ) : ℂ))
    (l r e μ κ a : ℝ) (hg : BoundedGap (hamiltonian α (restoringHops C D x y s)) l r)
    (hμ : 0 < μ) (ha : a < 1) (hκ : κ ≤ (1-a)*μ/2)
    (hL : |l-(e-μ)| ≤ κ) (hR : |r-(e+μ)| ≤ κ) (X : ℂ) (hX : |X.re| ≤ a) :
    let z := (e : ℂ)+(μ : ℂ)*X
    let J := reflectedRow α C D x y s φ u v
    z ∉ spectrum ℂ J ∧ ‖resolvent J z‖ ≤ 2/((1-a)*μ) := by
  intro z J
  let d := (1-a)*μ/2
  have hd : 0 < d := div_pos (mul_pos (sub_pos.mpr ha) hμ) (by norm_num)
  have hz : z.re = e+μ*X.re := by simp [z, Complex.mul_re]
  have hXL : -(μ*a) ≤ μ*X.re := by nlinarith only [mul_le_mul_of_nonneg_left (abs_le.mp hX).1 hμ.le]
  have hXR : μ*X.re ≤ μ*a := mul_le_mul_of_nonneg_left (abs_le.mp hX).2 hμ.le
  have hl : l+d ≤ z.re := by rw [hz]; dsimp [d] at *; nlinarith only [(abs_le.mp hL).2,hXL,hκ]
  have hr : z.re ≤ r-d := by rw [hz]; dsimp [d] at *; nlinarith only [(abs_le.mp hR).1,hXR,hκ]
  have h := reflected_gap_resolvent_bound α C D x y s φ hα hC u v huv hprod l r hg z d hd hl hr
  simpa [d, inv_div] using h

end ExtendedHarper
