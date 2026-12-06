import ExtendedHarper.FiniteSquare
import Mathlib.Analysis.Normed.Lp.LpEquiv

/-! The actual finite self-adjoint Dirichlet operator on the square, whose
extension agrees with the compressed plane operator in the moment estimate. -/

noncomputable section

namespace ExtendedHarper

open scoped BigOperators InnerProductSpace

abbrev SquareSpace (L : ℕ) := EuclideanSpace ℂ ↥(squareSites L)

private def insertSquareSite (L : ℕ) (p : squareSites L) : ℂ →ₗᵢ[ℂ] Plane where
  __ := (lp.singleContinuousLinearMap ℂ (fun _ : Site => ℂ) 2 p.val).toLinearMap
  norm_map' x := by
    change ‖(lp.single 2 p.val x : Plane)‖ = ‖x‖
    exact lp.norm_single (E := fun _ : Site => ℂ) (p := 2) (by norm_num) p.val x

private theorem insertSquareSite_orthogonal (L : ℕ) :
    OrthogonalFamily ℂ (fun _ : squareSites L => ℂ) (insertSquareSite L) := by
  classical
  intro i j hij x y
  change inner ℂ (lp.single 2 i.val x : Plane) (lp.single 2 j.val y) = 0
  rw [lp.inner_single_left, lp.single_apply_ne (E := fun _ : Site => ℂ) 2 j.val y (fun he => hij (Subtype.ext he))]
  simp

/-- Extension by zero from the finite square, built from its point masses. -/
def squareInclusion (L : ℕ) : SquareSpace L →ₗᵢ[ℂ] Plane :=
  (insertSquareSite_orthogonal L).linearIsometry.comp
    (lpPiLpₗᵢ (p := 2) (fun _ : squareSites L => ℂ) ℂ).symm.toLinearIsometry

private theorem squareInclusion_apply_sum (L : ℕ) (x : SquareSpace L) :
    squareInclusion L x = ∑ p : squareSites L, (lp.single 2 p.val (x p) : Plane) := by
  change (insertSquareSite_orthogonal L).linearIsometry
    ((lpPiLpₗᵢ (p := 2) (fun _ : squareSites L => ℂ) ℂ).symm x) = _
  rw [OrthogonalFamily.linearIsometry_apply, tsum_fintype]
  rfl

theorem squareInclusion_apply (L : ℕ) (x : SquareSpace L) (p : Site) :
    squareInclusion L x p = if hp : p ∈ squareSites L then x ⟨p,hp⟩ else 0 := by
  classical
  rw [squareInclusion_apply_sum, lp.coeFn_sum, Finset.sum_apply]
  by_cases h : p ∈ squareSites L
  · rw [dite_eq_left h, Finset.sum_eq_single (⟨p,h⟩ : squareSites L)]
    · simp
    · intro j _ hj
      exact lp.single_apply_ne (E := fun _ : Site => ℂ) 2 j.val (x j) (fun he => hj (Subtype.ext he.symm))
    · simp
  · rw [dite_eq_right h]
    apply Finset.sum_eq_zero
    intro j _
    exact lp.single_apply_ne (E := fun _ : Site => ℂ) 2 j.val (x j) (fun he : p = j.val => h (he.symm ▸ j.property))

theorem squareInclusion_single (L : ℕ) (p : squareSites L) :
    squareInclusion L (PiLp.single 2 p 1) = siteVector p.val := by
  classical
  ext q
  rw [squareInclusion_apply]
  by_cases h : q = p.val
  · subst q
    simp [p.property, siteVector]
  · by_cases hq : q ∈ squareSites L
    · have hn : (⟨q,hq⟩ : squareSites L) ≠ p := fun he => h (congrArg Subtype.val he)
      simp [hq, hn, siteVector, h]
    · simp [hq, siteVector, h]

set_option backward.isDefEq.respectTransparency false in
theorem squareInclusion_adjoint_apply (L : ℕ) (f : Plane) (p : squareSites L) :
    (squareInclusion L).toContinuousLinearMap.adjoint f p = f p.val := by
  classical
  have h := ContinuousLinearMap.adjoint_inner_right (squareInclusion L).toContinuousLinearMap
    (PiLp.single 2 p 1) f
  rw [EuclideanSpace.inner_single_left] at h
  change star (1 : ℂ) * ((squareInclusion L).toContinuousLinearMap.adjoint f p) =
    inner ℂ (squareInclusion L (PiLp.single 2 p 1)) f at h
  rw [squareInclusion_single, siteVector, lp.inner_single_left] at h
  simpa using h

/-- The copy of the finite coefficient space has exactly the original mask
projection onto its image. -/
theorem squareInclusion_comp_adjoint (L : ℕ) :
    (squareInclusion L).toContinuousLinearMap.comp
      (squareInclusion L).toContinuousLinearMap.adjoint = squareProjection L := by
  classical
  ext f p
  change squareInclusion L ((squareInclusion L).toContinuousLinearMap.adjoint f) p =
    squareMask L f p
  rw [squareInclusion_apply]
  by_cases h : p ∈ squareSites L
  · rw [dite_eq_left h, squareInclusion_adjoint_apply, squareMask_apply_of_mem _ (mem_squareSites.mp h)]
  · rw [dite_eq_right h, squareMask_apply_of_notMem _ (fun hp => h (mem_squareSites.mpr hp))]

/-- The square Dirichlet Hamiltonian acting on the finite square itself. -/
def finiteSquareOperator (L : ℕ) (H : PlaneOperator) : SquareSpace L →L[ℂ] SquareSpace L :=
  let J := (squareInclusion L).toContinuousLinearMap
  J.adjoint.comp (H.comp J)

theorem finiteSquareOperator_selfAdjoint (L : ℕ) {H : PlaneOperator} (hH : IsSelfAdjoint H) :
    IsSelfAdjoint (finiteSquareOperator L H) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff'] at hH ⊢
  simp [finiteSquareOperator, hH, ContinuousLinearMap.comp_assoc]

private theorem norm_squareInclusion_le (L : ℕ) :
    ‖(squareInclusion L).toContinuousLinearMap‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro f
  simp

theorem norm_finiteSquareOperator_le (L : ℕ) (H : PlaneOperator) :
    ‖finiteSquareOperator L H‖ ≤ ‖H‖ := by
  let J := (squareInclusion L).toContinuousLinearMap
  have hj : ‖J‖ ≤ 1 := norm_squareInclusion_le L
  have hja : ‖J.adjoint‖ ≤ 1 := by simpa using hj
  calc
    ‖finiteSquareOperator L H‖ ≤ ‖J.adjoint‖ * ‖H.comp J‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖J.adjoint‖ * (‖H‖ * ‖J‖) :=
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    _ ≤ 1 * (‖H‖ * 1) := by gcongr
    _ = _ := by simp

theorem norm_finiteSquareOperator_sub_le (L : ℕ) (H K : PlaneOperator) :
    ‖finiteSquareOperator L H - finiteSquareOperator L K‖ ≤ ‖H-K‖ := by
  have hh : finiteSquareOperator L H - finiteSquareOperator L K = finiteSquareOperator L (H-K) := by
    ext x
    simp [finiteSquareOperator]
  rw [hh]
  exact norm_finiteSquareOperator_le L _


theorem squareCompression_intertwines (L : ℕ) (H : PlaneOperator) :
    (squareCompression L H).comp (squareInclusion L).toContinuousLinearMap =
      (squareInclusion L).toContinuousLinearMap.comp (finiteSquareOperator L H) := by
  let J := (squareInclusion L).toContinuousLinearMap
  have hp : J.comp J.adjoint = squareProjection L := squareInclusion_comp_adjoint L
  have hi : J.adjoint.comp J = 1 := (squareInclusion L).adjoint_comp_self
  have hJ : (squareProjection L).comp J = J := by
    rw [← hp, ContinuousLinearMap.comp_assoc, hi]
    exact ContinuousLinearMap.comp_id J
  change ((squareProjection L).comp (H.comp (squareProjection L))).comp J =
    J.comp (J.adjoint.comp (H.comp J))
  rw [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc,
    hJ, ← ContinuousLinearMap.comp_assoc J J.adjoint, hp]

theorem squareCompression_pow_intertwines (L : ℕ) (H : PlaneOperator) (k : ℕ) (x : SquareSpace L) :
    ((squareCompression L H)^k) (squareInclusion L x) =
      squareInclusion L (((finiteSquareOperator L H)^k) x) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ']
    change squareCompression L H (((squareCompression L H)^k) (squareInclusion L x)) =
      squareInclusion L (finiteSquareOperator L H (((finiteSquareOperator L H)^k) x))
    rw [ih]
    exact congrArg (fun A : SquareSpace L →L[ℂ] Plane => A (((finiteSquareOperator L H)^k) x))
      (squareCompression_intertwines L H)

/-- The power diagonal from the lattice argument is the diagonal of the
finite operator in the ordinary orthonormal site basis. -/
theorem finiteSquareOperator_pow_diagonal (L : ℕ) (H : PlaneOperator) (k : ℕ)
    (p : squareSites L) :
    ((finiteSquareOperator L H)^k) (PiLp.single 2 p 1) p =
      ((squareCompression L H)^k) (siteVector p.val) p.val := by
  have h := congrArg (fun f : Plane => f p.val)
    (squareCompression_pow_intertwines L H k (PiLp.single 2 p 1))
  rw [squareInclusion_single, squareInclusion_apply, dite_eq_left p.property] at h
  exact h.symm

#print axioms finiteSquareOperator_pow_diagonal

#print axioms finiteSquareOperator_selfAdjoint
#print axioms norm_finiteSquareOperator_sub_le

end ExtendedHarper
