import ExtendedHarper.RestoringParameters

/-! The endpoint degeneracy and the arbitrary determinant-one change of
coordinates in manuscript §2.2. -/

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

/-- In any positively oriented unimodular integer basis the symmetric
gauge determinant, hence the straight magnetic phase, is unchanged. -/
theorem determinant_integerUnimodularBasis (u v p q : Site)
    (huv : determinant u v = 1) :
    determinant (integerUnimodularBasis u v huv p) (integerUnimodularBasis u v huv q) =
      determinant p q := by
  change determinant (integralBasisCoordinates u v p) (integralBasisCoordinates u v q) = _
  rw [determinant_integralBasisCoordinates,huv,one_mul]

theorem straightPhase_integerUnimodularBasis (α : ℝ) (u v p q : Site)
    (huv : determinant u v = 1) :
    straightPhase α (integerUnimodularBasis u v huv p) (integerUnimodularBasis u v huv q) =
      straightPhase α p q := by
  simp only [straightPhase, determinant_integerUnimodularBasis]

/-- Reindexing by any such basis intertwines the actual straight hops. -/
def useIntegerUnimodularBasis (u v : Site) (huv : determinant u v = 1) :
    Plane →ₗᵢ[ℂ] Plane where
  __ := twistedShiftLinear (integerUnimodularBasis u v huv).toEquiv (fun _ => 1) (by simp)
  norm_map' f := twistedShiftLinear_norm _ _ (by simp) f

@[simp] theorem useIntegerUnimodularBasis_apply (u v : Site) (huv : determinant u v = 1)
    (f : Plane) (p : Site) :
    useIntegerUnimodularBasis u v huv f p = f (integerUnimodularBasis u v huv p) := by
  change 1 * f (integerUnimodularBasis u v huv p) = _
  simp

theorem integerUnimodularBasis_hop (α : ℝ) (u v : Site) (huv : determinant u v = 1)
    (w : Site) (f : Plane) :
    useIntegerUnimodularBasis u v huv
      (magneticHop α (integerUnimodularBasis u v huv w) f) =
      magneticHop α w (useIntegerUnimodularBasis u v huv f) := by
  ext p
  simp only [useIntegerUnimodularBasis_apply, magneticHop_apply, map_add,
    straightPhase_integerUnimodularBasis]

/-- Explicit endpoint in the manuscript's case `M=0`: the two axes
vanish, the diagonals are opposite, and the two restoring roots are
`C=|c|` and `D=-C`. -/
theorem restoringEndpoint_of_magnitude_zero (t : Hoppings) (hM : magnitude t = 0) :
    t.east = 0 ∧ t.north = 0 ∧ t.southeast = -t.northeast ∧
      restoringC t = |t.southeast| ∧ restoringD t = -restoringC t := by
  have ha : |t.east| ≤ magnitude t := le_max_left _ _
  have hb : |t.north| ≤ magnitude t := (le_max_left _ _).trans (le_max_right _ _)
  have hcd : |t.southeast+t.northeast| ≤ magnitude t :=
    (le_max_right _ _).trans (le_max_right _ _)
  rw [hM] at ha hb hcd
  have ha' := abs_eq_zero.mp (le_antisymm ha (abs_nonneg _))
  have hb' := abs_eq_zero.mp (le_antisymm hb (abs_nonneg _))
  have hcd' := abs_eq_zero.mp (le_antisymm hcd (abs_nonneg _))
  have hn : t.northeast = -t.southeast := by linarith
  refine ⟨ha',hb',by linarith,?_,?_⟩
  · unfold restoringC
    rw [hM,hn,show (0:ℝ)^2 - 4*t.southeast*(-t.southeast) = (2*t.southeast)^2 by ring,
      Real.sqrt_sq_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    ring
  · simp [restoringD,hM]

/-- The completely decoupled endpoint has no nonzero spectral energies
and its marking polynomial vanishes at every angle, for every field. -/
theorem zeroHoppings_spectrum_and_mark (α : ℝ) (t : Hoppings)
    (ha : t.east = 0) (hb : t.north = 0) (hc : t.southeast = 0) (hd : t.northeast = 0) :
    hamiltonian α t = 0 ∧ spectrum ℂ (hamiltonian α t) = {0} ∧
      realSpectrum (hamiltonian α t) = {0} ∧ ∀ θ, mark t θ = 0 := by
  have hH : hamiltonian α t = 0 := by
    ext f p
    rw [hamiltonian_apply]
    simp [ha,hb,hc,hd]
  let : Nontrivial PlaneOperator := ⟨⟨0,1,by
    intro hz
    have h := congrArg (fun A : PlaneOperator => A origin (0,0)) hz
    change (0 : ℂ) = origin (0,0) at h
    simp [origin] at h⟩⟩
  have hspec : spectrum ℂ (hamiltonian α t) = {0} := by
    rw [hH, ← map_zero (algebraMap ℂ PlaneOperator), spectrum.scalar_eq]
  refine ⟨hH,hspec,?_⟩
  refine ⟨?_,fun θ => by simp [mark,magnitude,ha,hb,hc,hd]⟩
  ext E
  change (E : ℂ) ∈ spectrum ℂ (hamiltonian α t) ↔ E ∈ ({0} : Set ℝ)
  rw [hspec]
  simp

/-- If both `M` and `C` vanish in the previous branch, all four
hoppings vanish. This is the final sentence of the endpoint proof. -/
theorem restoringEndpoint_of_magnitude_and_C_zero (α : ℝ) (t : Hoppings)
    (hM : magnitude t = 0) (hC : restoringC t = 0) :
    hamiltonian α t = 0 ∧ spectrum ℂ (hamiltonian α t) = {0} ∧
      realSpectrum (hamiltonian α t) = {0} ∧ ∀ θ, mark t θ = 0 := by
  obtain ⟨ha,hb,hcd,hc',_⟩ := restoringEndpoint_of_magnitude_zero t hM
  have hc : t.southeast = 0 := abs_eq_zero.mp (hc'.symm.trans hC)
  have hd : t.northeast = 0 := by linarith
  exact zeroHoppings_spectrum_and_mark α t ha hb hc hd

#print axioms determinant_integerUnimodularBasis
#print axioms integerUnimodularBasis_hop
#print axioms restoringEndpoint_of_magnitude_zero
#print axioms zeroHoppings_spectrum_and_mark
#print axioms restoringEndpoint_of_magnitude_and_C_zero
end ExtendedHarper
