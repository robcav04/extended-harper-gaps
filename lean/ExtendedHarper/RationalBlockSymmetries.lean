import ExtendedHarper.RationalMagneticBlock

/-! Exact symmetries of the printed q-site Bloch block. -/

noncomputable section

namespace ExtendedHarper

open scoped ComplexConjugate Matrix

theorem blockHopPhase_periodic_multiple (p : ℤ) (q : ℕ) (hq : q ≠ 0)
    (θ φ : ℝ) (j k : ℤ) (v : Site) :
    blockHopPhase (rationalFlux p q) θ φ (j+k*(q : ℤ)) v =
      blockHopPhase (rationalFlux p q) θ φ j v := by
  unfold blockHopPhase
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  rw [show (v.1 : ℝ)*θ+(v.2 : ℝ)*(φ+(2*((j+k*(q:ℤ) : ℤ) : ℝ)+(v.1 : ℝ))*Real.pi*rationalFlux p q) =
    ((v.1 : ℝ)*θ+(v.2 : ℝ)*(φ+(2*(j : ℝ)+(v.1 : ℝ))*Real.pi*rationalFlux p q)) +
      ((v.2*k*p : ℤ) : ℝ)*(2*Real.pi) by
    unfold rationalFlux
    push_cast
    field_simp
    ring]
  rw [Reflection.phase_add,Reflection.phase_int_twopi,mul_one]

private theorem blockHopPhase_reverse (α θ φ : ℝ) (j : ℤ) (v : Site) :
    blockHopPhase α θ φ (j+v.1) (-v) = conj (blockHopPhase α θ φ j v) := by
  unfold blockHopPhase
  have he (r : ℝ) : conj (Reflection.phase r) = (Reflection.phase r)⁻¹ := by
    unfold Reflection.phase
    rw [← Complex.exp_conj,← Complex.exp_neg]
    push_cast
    simp
  rw [he,Reflection.phase_inv]
  congr 1
  simp only [Prod.fst_neg,Prod.snd_neg]
  push_cast
  ring

theorem blockIndex_eq_cast_iff (q : ℕ) (hq : 0 < q) (j : ℤ) (l : Fin q) :
    blockIndex q hq j = l ↔ ∃ k : ℤ, j = (l.val : ℤ)+k*(q : ℤ) := by
  constructor
  · intro he
    have h := blockIndex_val q hq j
    rw [he] at h
    refine ⟨j/(q : ℤ),?_⟩
    rw [h,mul_comm]
    exact (Int.emod_add_mul_ediv j (q : ℤ)).symm
  · rintro ⟨k,rfl⟩
    rw [blockIndex_add_period,blockIndex_cast]

theorem blockIndex_shift_iff (q : ℕ) (hq : 0 < q) (j l : Fin q) (u : ℤ) :
    blockIndex q hq ((j.val : ℤ)+u) = l ↔ blockIndex q hq ((l.val : ℤ)-u) = j := by
  rw [blockIndex_eq_cast_iff,blockIndex_eq_cast_iff]
  constructor <;> rintro ⟨k,hk⟩ <;> exact ⟨-k,by push_cast at *; linear_combination -hk⟩

theorem rationalBlockHop_conjTranspose (p : ℤ) (q : ℕ) (hq : 0 < q) (θ φ : ℝ) (v : Site) :
    (rationalBlockHop p q hq θ φ v)ᴴ = rationalBlockHop p q hq θ φ (-v) := by
  ext j l
  simp only [rationalBlockHop,Matrix.conjTranspose_apply,Prod.fst_neg,← sub_eq_add_neg]
  have hiff := blockIndex_shift_iff q hq l j v.1
  by_cases h : blockIndex q hq ((l.val : ℤ)+v.1) = j
  · rw [ite_eq_left h,ite_eq_left (hiff.mp h)]
    obtain ⟨k,hk⟩ := (blockIndex_eq_cast_iff q hq _ _).mp h
    have hj : (j.val : ℤ) = (l.val : ℤ)+v.1+(-k)*(q : ℤ) := by
      push_cast at *
      linear_combination -hk
    rw [hj,blockHopPhase_periodic_multiple p q hq.ne' θ φ,blockHopPhase_reverse]
    rfl
  · rw [ite_eq_right h,ite_eq_right (mt hiff.mpr h),star_zero]

theorem rationalBlockPair_isHermitian (p : ℤ) (q : ℕ) (hq : 0 < q) (θ φ t : ℝ) (v : Site) :
    (rationalBlockPair p q hq θ φ t v).IsHermitian := by
  unfold Matrix.IsHermitian rationalBlockPair
  rw [Matrix.conjTranspose_smul,Matrix.conjTranspose_add,
    rationalBlockHop_conjTranspose,rationalBlockHop_conjTranspose,neg_neg,
    show star (t : ℂ) = (t : ℂ) from Complex.conj_ofReal _,add_comm]

theorem rationalMagneticBlock_isHermitian (p : ℤ) (q : ℕ) (hq : 0 < q) (θ φ : ℝ) (t : Hoppings) :
    (rationalMagneticBlock p q hq θ φ t).IsHermitian := by
  unfold rationalMagneticBlock
  exact (((rationalBlockPair_isHermitian p q hq θ φ _ _).add
    (rationalBlockPair_isHermitian p q hq θ φ _ _)).add
    (rationalBlockPair_isHermitian p q hq θ φ _ _)).add
    (rationalBlockPair_isHermitian p q hq θ φ _ _)

#print axioms rationalMagneticBlock_isHermitian

end ExtendedHarper
