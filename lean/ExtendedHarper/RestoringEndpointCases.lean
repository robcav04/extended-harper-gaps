import ExtendedHarper.RestoringParameters

/-! The degenerate endpoint and the change of coordinates by a determinant-one integer
basis (§2.2). -/

noncomputable section
namespace ExtendedHarper

/-- Signed integer coordinates in the ordered column basis `(u,v)`. -/
def integralBasisCoordinates (u v p : Site) : Site :=
  (u.1*p.1+v.1*p.2, u.2*p.1+v.2*p.2)

theorem integralBasisCoordinates_add (u v p q : Site) :
    integralBasisCoordinates u v (p+q) =
      integralBasisCoordinates u v p + integralBasisCoordinates u v q := by
  apply Prod.ext <;> simp only [integralBasisCoordinates, Prod.fst_add, Prod.snd_add] <;> ring

theorem determinant_integralBasisCoordinates (u v p q : Site) :
    determinant (integralBasisCoordinates u v p) (integralBasisCoordinates u v q) =
      determinant u v * determinant p q := by
  simp only [determinant, integralBasisCoordinates]
  ring

/-- Positively oriented integer columns of cell area one give an
invertible additive change of coordinates over the integer lattice. -/
def integerUnimodularBasis (u v : Site) (huv : determinant u v = 1) : Site ≃+ Site where
  toFun := integralBasisCoordinates u v
  invFun p := (v.2*p.1-v.1*p.2, u.1*p.2-u.2*p.1)
  left_inv p := by
    have h₁ : v.2*(u.1*p.1+v.1*p.2)-v.1*(u.2*p.1+v.2*p.2) = determinant u v * p.1 := by
      unfold determinant
      ring
    have h₂ : u.1*(u.2*p.1+v.2*p.2)-u.2*(u.1*p.1+v.1*p.2) = determinant u v * p.2 := by
      unfold determinant
      ring
    apply Prod.ext
    · change v.2*(u.1*p.1+v.1*p.2)-v.1*(u.2*p.1+v.2*p.2) = p.1
      rw [h₁,huv,one_mul]
    · change u.1*(u.2*p.1+v.2*p.2)-u.2*(u.1*p.1+v.1*p.2) = p.2
      rw [h₂,huv,one_mul]
  right_inv p := by
    have h₁ : u.1*(v.2*p.1-v.1*p.2)+v.1*(u.1*p.2-u.2*p.1) = determinant u v * p.1 := by
      unfold determinant
      ring
    have h₂ : u.2*(v.2*p.1-v.1*p.2)+v.2*(u.1*p.2-u.2*p.1) = determinant u v * p.2 := by
      unfold determinant
      ring
    apply Prod.ext
    · change u.1*(v.2*p.1-v.1*p.2)+v.1*(u.1*p.2-u.2*p.1) = p.1
      rw [h₁,huv,one_mul]
    · change u.2*(v.2*p.1-v.1*p.2)+v.2*(u.1*p.2-u.2*p.1) = p.2
      rw [h₂,huv,one_mul]
  map_add' := integralBasisCoordinates_add u v

/-- Reindexing by any such basis intertwines the straight hops. -/
def useIntegerUnimodularBasis (u v : Site) (huv : determinant u v = 1) :
    Plane →ₗᵢ[ℂ] Plane where
  __ := twistedShiftLinear (integerUnimodularBasis u v huv).toEquiv (fun _ => 1) (by simp)
  norm_map' f := twistedShiftLinear_norm _ _ (by simp) f

@[simp] theorem useIntegerUnimodularBasis_apply (u v : Site) (huv : determinant u v = 1)
    (f : Plane) (p : Site) :
    useIntegerUnimodularBasis u v huv f p = f (integerUnimodularBasis u v huv p) := by
  change 1 * f (integerUnimodularBasis u v huv p) = _
  simp

end ExtendedHarper
