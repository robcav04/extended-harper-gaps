import ExtendedHarper.JacobiOperator

/-! At the resonant cut phase, the two half-rows have a reflected copy of
any square-summable solution supported on one half. This states the
coexistence mechanism, without asserting an eigenvalue exists. -/

noncomputable section
namespace ExtendedHarper
open scoped ComplexConjugate ENNReal

/-- In the turn convention of the dual row, the cut phase is resonant:
twice the phase is (1-α). -/
theorem cutPhase_resonant (α : ℝ) :
    ∃ k n : ℤ, 2*((Real.pi-Real.pi*α)/(2*Real.pi)) = (k : ℝ)*α+(n : ℝ) := by
  refine ⟨-1,1,?_⟩
  push_cast
  field_simp [Real.pi_ne_zero]
  <;> ring

private theorem cutPhase_bond_reflect (α : ℝ) (t : Hoppings) (j : ℤ) :
    eastwardBond α t ((Real.pi-Real.pi*α : ℝ) : AddCircle PhasePeriod) (-j) =
      conj (eastwardBond α t ((Real.pi-Real.pi*α : ℝ) : AddCircle PhasePeriod) j) := by
  let θ (i : ℤ) : ℂ := (Real.pi-Real.pi*α : ℝ) + 2*(i : ℂ)*(Real.pi : ℂ)*(α : ℂ) +
    (Real.pi : ℂ)*(α : ℂ)
  have ht : θ (-j) = 2*(Real.pi : ℂ)-θ j := by
    dsimp [θ]
    push_cast
    ring
  rw [eastwardBond_at_angle,eastwardBond_at_angle]
  change (t.east : ℂ)+(t.southeast : ℂ)*Complex.exp (-Complex.I*θ (-j))+
      (t.northeast : ℂ)*Complex.exp (Complex.I*θ (-j)) =
    conj ((t.east : ℂ)+(t.southeast : ℂ)*Complex.exp (-Complex.I*θ j)+
      (t.northeast : ℂ)*Complex.exp (Complex.I*θ j))
  have hθ (i : ℤ) : conj (θ i) = θ i := by
    have h₂ : conj (2 : ℂ) = 2 := map_natCast (starRingEnd ℂ) 2
    simp [θ,h₂]
  have hpos : Complex.exp (2*(Real.pi : ℂ)*Complex.I) = 1 := Complex.exp_two_pi_mul_I
  have hneg : Complex.exp (-(2*(Real.pi : ℂ)*Complex.I)) = 1 := by simp [Complex.exp_neg,hpos]
  rw [ht, show -Complex.I*(2*(Real.pi : ℂ)-θ j) =
    -(2*(Real.pi : ℂ)*Complex.I)+Complex.I*θ j by ring,
    show Complex.I*(2*(Real.pi : ℂ)-θ j) =
    2*(Real.pi : ℂ)*Complex.I+(-Complex.I)*θ j by ring,
    Complex.exp_add, Complex.exp_add,hpos,hneg]
  simp only [one_mul, map_add, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_neg,
    Complex.conj_I, neg_neg, hθ]

private theorem cutPhase_site_reflect (α : ℝ) (t : Hoppings) (j : ℤ) :
    eastwardSiteEnergy α t ((Real.pi-Real.pi*α : ℝ) : AddCircle PhasePeriod) (1-j) =
      eastwardSiteEnergy α t ((Real.pi-Real.pi*α : ℝ) : AddCircle PhasePeriod) j := by
  rw [eastwardSiteEnergy_at_angle, eastwardSiteEnergy_at_angle]
  have h : (Real.pi-Real.pi*α)+2*((1-j : ℤ) : ℝ)*Real.pi*α =
      -((Real.pi-Real.pi*α)+2*(j : ℝ)*Real.pi*α)+2*Real.pi := by
    push_cast
    ring
  rw [h,Real.cos_add_two_pi,Real.cos_neg]

def cutReflectSites : ℤ ≃ ℤ where
  toFun j := 1-j
  invFun j := 1-j
  left_inv j := by change 1-(1-j)=j; omega
  right_inv j := by change 1-(1-j)=j; omega

def cutReflect (f : Row) : Row :=
  ⟨fun j => f (1-j), by
    apply (memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).2
    simpa [cutReflectSites, Function.comp_def] using
      cutReflectSites.summable_iff.mpr
        ((memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).1 (lp.memℓp f))⟩

@[simp] theorem cutReflect_apply (f : Row) (j : ℤ) :
    cutReflect f j = f (1-j) := rfl

theorem eastwardCutPhase_reflect (α : ℝ) (t : Hoppings) (f : Row) :
    let J := eastwardJacobiOperator α t ((Real.pi-Real.pi*α : ℝ) : AddCircle PhasePeriod)
    J (cutReflect f) = cutReflect (J f) := by
  dsimp only
  ext j
  rw [cutReflect_apply, eastwardJacobiOperator_apply,
    eastwardJacobiOperator_apply]
  simp only [jacobiRowAction, cutReflect_apply, cutPhase_site_reflect]
  have hb := cutPhase_bond_reflect α t (j-1)
  rw [show -(j-1) = 1-j by omega] at hb
  rw [hb, show 1-j-1 = -j by omega, cutPhase_bond_reflect α t j,
    show 1-(j-1) = 1-j+1 by omega, show 1-(j+1) = -j by omega]
  simp only [starRingEnd_apply, star_star]
  ring

theorem halfRow_sameEnergy_partner (α : ℝ) (t : Hoppings) (E : ℂ)
    (f : Row) (hf : f ≠ 0) (hleft : ∀ j : ℤ, 1 ≤ j → f j = 0)
    (hE : eastwardJacobiOperator α t ((Real.pi-Real.pi*α : ℝ) : AddCircle PhasePeriod) f = E • f) :
    ∃ g : Row, g ≠ 0 ∧ (∀ j : ℤ, j ≤ 0 → g j = 0) ∧
      eastwardJacobiOperator α t ((Real.pi-Real.pi*α : ℝ) : AddCircle PhasePeriod) g = E • g := by
  refine ⟨cutReflect f, ?_, ?_, ?_⟩
  · intro h
    apply hf
    ext j
    have h' := congrArg (fun u : Row => u (1-j)) h
    rw [cutReflect_apply, show 1-(1-j) = j by omega] at h'
    exact h'
  · intro j hj
    exact hleft (1-j) (by omega)
  · rw [eastwardCutPhase_reflect, hE]
    ext j
    rfl

/-- At the cut phase, any nonzero square-summable eigenfunction on the
left half has an independent reflected partner of the same energy. -/
theorem cut_two_independent_at_same_energy (α : ℝ) (t : Hoppings) (E : ℂ)
    (f : Row) (hf : f ≠ 0) (hleft : ∀ j : ℤ, 1 ≤ j → f j = 0)
    (hE : eastwardJacobiOperator α t ((Real.pi-Real.pi*α : ℝ) : AddCircle PhasePeriod) f = E • f) :
    ∃ g : Row, eastwardJacobiOperator α t ((Real.pi-Real.pi*α : ℝ) : AddCircle PhasePeriod) g =
      E • g ∧ ∀ a b : ℂ, a • f + b • g = 0 → a = 0 ∧ b = 0 := by
  obtain ⟨g,hg,hr,hEg⟩ := halfRow_sameEnergy_partner α t E f hf hleft hE
  refine ⟨g,hEg,?_⟩
  have hx (v : Row) (hv : v ≠ 0) : ∃ j : ℤ, v j ≠ 0 := by
    by_contra! hall
    apply hv
    ext j
    simpa using hall j
  obtain ⟨j,hj⟩ := hx f hf
  obtain ⟨k,hk⟩ := hx g hg
  have hj' : j ≤ 0 := by
    by_contra! hpos
    exact hj (hleft j (by omega))
  have hk' : 1 ≤ k := by
    by_contra! hneg
    exact hk (hr k (by omega))
  intro a b h
  have H₁ := congrArg (fun v : Row => v j) h
  have H₂ := congrArg (fun v : Row => v k) h
  change a*f j+b*g j = 0 at H₁
  change a*f k+b*g k = 0 at H₂
  rw [hr j hj',mul_zero,add_zero] at H₁
  rw [hleft k hk',mul_zero,zero_add] at H₂
  exact ⟨(mul_eq_zero.mp H₁).resolve_right hj, (mul_eq_zero.mp H₂).resolve_right hk⟩

end ExtendedHarper
