import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import ExtendedHarper.IntervalSpectralProjection
import ExtendedHarper.MagneticTrace

/-! Opposite-field translations commute with the magnetic Hamiltonian and
move the source at the origin to every lattice site. This is the geometric
step needed to turn the site measure into a full-support DOS. -/

noncomputable section

namespace ExtendedHarper

def siteVector (p : Site) : Plane := lp.single 2 p 1

theorem magneticHop_opposite_commute (α : ℝ) (v u : Site) :
    Commute (magneticHop α v) (magneticHop (-α) u) := by
  show magneticHop α v * magneticHop (-α) u = magneticHop (-α) u * magneticHop α v
  ext f p
  change straightPhase α v p * (straightPhase (-α) u (p+v) * f ((p+v)+u)) =
    straightPhase (-α) u p * (straightPhase α v (p+u) * f ((p+u)+v))
  rw [add_assoc, add_assoc, add_comm u v, ← mul_assoc, ← mul_assoc]
  congr 1
  rw [straightPhase, straightPhase, straightPhase, straightPhase, ← Complex.exp_add, ← Complex.exp_add]
  apply congrArg Complex.exp
  simp only [determinant, Prod.fst_add, Prod.snd_add]
  push_cast
  ring

theorem hamiltonian_opposite_commute (α : ℝ) (t : Hoppings) (u : Site) :
    Commute (hamiltonian α t) (magneticHop (-α) u) := by
  have hp (r : ℝ) (v : Site) : Commute (pairedHop α r v) (magneticHop (-α) u) := by
    unfold pairedHop
    rw [magneticHop_adjoint]
    exact ((magneticHop_opposite_commute α v u).add_left
      (magneticHop_opposite_commute α (-v) u)).smul_left (r : ℂ)
  unfold hamiltonian
  exact (((hp _ _).add_left (hp _ _)).add_left (hp _ _)).add_left (hp _ _)

theorem opposite_hop_origin (α : ℝ) (p : Site) :
    magneticHop (-α) (-p) origin = siteVector p := by
  classical
  ext r
  simp only [magneticHop_apply, origin, siteVector, lp.coeFn_single]
  by_cases h : r = p
  · subst r
    rw [add_neg_cancel, Pi.single_eq_same]
    have h0 : (0 : Site) = (0,0) := rfl
    rw [h0, Pi.single_eq_same, mul_one]
    have hd : determinant p (-p) = 0 := by
      simp only [determinant, Prod.fst_neg, Prod.snd_neg]
      ring
    simp [straightPhase, hd]
  · have hr : r + -p ≠ (0 : Site) := by
      intro hz
      exact h (sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using hz))
    rw [Pi.single_eq_of_ne (show r + -p ≠ (0,0) from hr), Pi.single_eq_of_ne h, mul_zero]

theorem operator_eq_zero_of_selfAdjoint_siteVectors (A : PlaneOperator)
    (hA : IsSelfAdjoint A) (h : ∀ p, A (siteVector p) = 0) : A = 0 := by
  ext f p
  have hinner : inner ℂ (siteVector p) (A f) = 0 := by
    rw [← ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.isSelfAdjoint_iff'.mp hA, h p, inner_zero_left]
  simpa [siteVector, lp.inner_single_left] using hinner

set_option backward.isDefEq.respectTransparency false in
theorem realSpectrum_eq_real_algebraSpectrum (H : PlaneOperator) (hH : IsSelfAdjoint H) :
    realSpectrum H = spectrum ℝ H := by
  ext E
  change ((E : ℂ) ∈ spectrum ℂ H) ↔ E ∈ spectrum ℝ H
  have h := (IsSelfAdjoint.spectrumRestricts (A := PlaneOperator) hH).algebraMap_image
  rw [← h]
  constructor
  · rintro ⟨e, he, heq⟩
    have : e = E := Complex.ofReal_injective heq
    subst e
    exact he
  · intro hE
    exact ⟨E, hE, rfl⟩

/-- The opposite-field translation preserves the expectation of a
commuting operator, hence transports its diagonal from the origin. -/
theorem diagonal_eq_origin_of_opposite_commute (α : ℝ) (B : PlaneOperator) (p : Site)
    (h : Commute B (magneticHop (-α) (-p))) :
    inner ℂ (siteVector p) (B (siteVector p)) = inner ℂ origin (B origin) := by
  let T := magneticHop (-α) (-p)
  let L : Plane →ₗᵢ[ℂ] Plane :=
    ⟨T.toLinearMap, twistedShiftLinear_norm _ _ (norm_straightPhase (-α) (-p))⟩
  have hcomm : B (T origin) = T (B origin) :=
    congrArg (fun S : PlaneOperator => S origin) h.eq
  rw [← opposite_hop_origin α p, show magneticHop (-α) (-p) = T from rfl, hcomm]
  exact L.inner_map_map origin (B origin)

/-- Every neighborhood of a spectral energy has positive site probability:
the interval projection has constant translated diagonal, and a projection
of zero origin expectation must kill every site vector. -/
theorem siteEnergyMeasure_Ioo_pos (α : ℝ) (t : Hoppings) (E a b : ℝ)
    (ha : a < E) (hb : E < b) (he : E ∈ realSpectrum (hamiltonian α t)) :
    0 < siteEnergyMeasure (hamiltonian α t) (hamiltonian_selfAdjoint α t) (Set.Ioo a b) := by
  let H := hamiltonian α t
  let hH := hamiltonian_selfAdjoint α t
  let B := intervalSpectralProjection H a b
  apply pos_iff_ne_zero.mpr
  intro hm
  have hmean : siteMeanReal B = 0 := by
    rw [intervalSpectralProjection_mean H hH, MeasureTheory.Measure.real_def, hm]
    rfl
  have hB : B = 0 := by
    apply operator_eq_zero_of_selfAdjoint_siteVectors B (intervalSpectralProjection_selfAdjoint H a b)
    intro p
    have hc := intervalSpectralProjection_commute H _ hH (hamiltonian_opposite_commute α t (-p)) a b
    have hp := congrArg Complex.re (diagonal_eq_origin_of_opposite_commute α B p hc)
    change (inner ℂ (siteVector p) (B (siteVector p))).re = siteMeanReal B at hp
    rw [intervalSpectralProjection_diag_eq_norm_sq H a b, hmean] at hp
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hp)
  have hEr : E ∈ spectrum ℝ H := by
    rw [← realSpectrum_eq_real_algebraSpectrum H hH]
    exact he
  exact intervalSpectralProjection_ne_zero H hH hEr ⟨ha,hb⟩ hB

end ExtendedHarper
