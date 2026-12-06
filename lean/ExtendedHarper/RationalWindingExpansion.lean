import ExtendedHarper.RationalBlockWraps

/-! Expand the actual characteristic determinant by choosing a labelled
step in each row. The stationary label is the energy term, not a hop. -/

noncomputable section
namespace ExtendedHarper
open scoped Matrix BigOperators

abbrev WindingStep := Fin 3 × Fin 3

def windingDisplacement (a : WindingStep) : Site :=
  ((a.1.val : ℤ)-1,(a.2.val : ℤ)-1)

def windingWeight (t : Hoppings) (z : ℂ) (a : WindingStep) : ℂ :=
  if a.1 = 1 then
    if a.2 = 1 then z else -(t.north : ℂ)
  else if a.2 = 1 then -(t.east : ℂ)
  else if a.1 = a.2 then -(t.northeast : ℂ) else -(t.southeast : ℂ)

def windingEntry (p : ℤ) (q : ℕ) (hq : 0 < q) (θ φ : ℝ) (t : Hoppings)
    (z : ℂ) (j l : Fin q) (a : WindingStep) : ℂ :=
  windingWeight t z a * rationalBlockHop p q hq θ φ (windingDisplacement a) j l

theorem rationalCharacteristic_entry_sum (p : ℤ) (q : ℕ) (hq : 0 < q)
    (θ φ : ℝ) (t : Hoppings) (z : ℂ) (j l : Fin q) :
    (z • (1 : Matrix (Fin q) (Fin q) ℂ)-rationalMagneticBlock p q hq θ φ t) j l =
      ∑ a, windingEntry p q hq θ φ t z j l a := by
  have hzero : rationalBlockHop p q hq θ φ (0,0) j l = (1 : Matrix (Fin q) (Fin q) ℂ) j l := by
    simp [rationalBlockHop,blockIndex_cast,blockHopPhase,Reflection.phase,Matrix.one_apply]
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three,windingEntry,windingDisplacement,windingWeight]
  norm_num [hzero,rationalMagneticBlock,rationalBlockPair,Matrix.smul_apply,
    Matrix.sub_apply,Matrix.add_apply,smul_eq_mul]
  ring

def windingX {q : ℕ} (a : Fin q → WindingStep) : ℤ :=
  ∑ j, (windingDisplacement (a j)).1

def windingY {q : ℕ} (a : Fin q → WindingStep) : ℤ :=
  ∑ j, (windingDisplacement (a j)).2

private theorem windingX_bounds {q : ℕ} (a : Fin q → WindingStep) :
    -(q : ℤ) ≤ windingX a ∧ windingX a ≤ (q : ℤ) := by
  have h (j : Fin q) : (-1 : ℤ) ≤ (windingDisplacement (a j)).1 ∧
      (windingDisplacement (a j)).1 ≤ 1 := by
    unfold windingDisplacement
    have := (a j).1.isLt
    omega
  constructor
  · calc
      -(q : ℤ) = ∑ _j : Fin q, (-1 : ℤ) := by simp
      _ ≤ windingX a := Finset.sum_le_sum fun j _ => (h j).1
  · calc
      windingX a ≤ ∑ _j : Fin q, (1 : ℤ) := Finset.sum_le_sum fun j _ => (h j).2
      _ = (q : ℤ) := by simp

theorem windingY_bounds {q : ℕ} (a : Fin q → WindingStep) :
    -(q : ℤ) ≤ windingY a ∧ windingY a ≤ (q : ℤ) := by
  let b (j : Fin q) : WindingStep := ((a j).2,(a j).1)
  exact windingX_bounds b

def windingTerm (p : ℤ) (q : ℕ) (hq : 0 < q) (t : Hoppings) (z : ℂ)
    (σ : Equiv.Perm (Fin q)) (a : Fin q → WindingStep) : ℂ :=
  Equiv.Perm.sign σ • ∏ j, windingEntry p q hq 0 0 t z j (σ j) (a j)

theorem windingEntry_factor (p : ℤ) (q : ℕ) (hq : 0 < q) (θ φ : ℝ) (t : Hoppings)
    (z : ℂ) (j l : Fin q) (a : WindingStep) :
    windingEntry p q hq θ φ t z j l a = windingEntry p q hq 0 0 t z j l a *
      Reflection.phase (((windingDisplacement a).1 : ℝ)*θ+((windingDisplacement a).2 : ℝ)*φ) := by
  unfold windingEntry rationalBlockHop
  split_ifs with h
  · unfold blockHopPhase
    rw [mul_assoc (windingWeight t z a),← Reflection.phase_add]
    congr 2
    ring
  · simp

theorem phase_sum (q : ℕ) (h : Fin q → ℝ) :
    ∏ j, Reflection.phase (h j) = Reflection.phase (∑ j, h j) := by
  classical
  suffices ∀ s : Finset (Fin q), ∏ j ∈ s, Reflection.phase (h j) =
      Reflection.phase (∑ j ∈ s, h j) from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [Reflection.phase]
  | @insert j s hj ih =>
    simp [hj,ih,Reflection.phase_add]

theorem rationalCharacteristic_winding_expansion (p : ℤ) (q : ℕ) (hq : 0 < q)
    (θ φ : ℝ) (t : Hoppings) (z : ℂ) :
    rationalCharacteristic p q hq θ φ t z =
      ∑ σ : Equiv.Perm (Fin q), ∑ a : Fin q → WindingStep,
        windingTerm p q hq t z σ a * Reflection.phase ((windingX a : ℝ)*θ+(windingY a : ℝ)*φ) := by
  classical
  unfold rationalCharacteristic
  rw [← Matrix.det_transpose,Matrix.det_apply]
  simp only [Matrix.transpose_apply,rationalCharacteristic_entry_sum,Fintype.prod_sum,
    Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  apply Finset.sum_congr rfl
  intro a _
  simp only [windingEntry_factor p q hq θ φ,Finset.prod_mul_distrib,windingTerm]
  rw [← smul_mul_assoc,phase_sum]
  congr 2
  simp [windingX,windingY,Finset.sum_add_distrib,Finset.sum_mul]

def windingRange (q : ℕ) : Finset ℤ := Finset.Icc (-(q : ℤ)) (q : ℤ)

def windingCoefficient (p : ℤ) (q : ℕ) (hq : 0 < q) (t : Hoppings) (z : ℂ)
    (u v : ℤ) : ℂ :=
  ∑ σ : Equiv.Perm (Fin q), ∑ a : Fin q → WindingStep,
    if windingX a = u ∧ windingY a = v then windingTerm p q hq t z σ a else 0

/-- Before enforcing period divisibility, each exponent is between
-q and q, because each permutation row contributes one labelled step. -/
theorem rationalCharacteristic_winding_range (p : ℤ) (q : ℕ) (hq : 0 < q)
    (θ φ : ℝ) (t : Hoppings) (z : ℂ) :
    rationalCharacteristic p q hq θ φ t z =
      ∑ u ∈ windingRange q, ∑ v ∈ windingRange q,
        windingCoefficient p q hq t z u v * Reflection.phase ((u : ℝ)*θ+(v : ℝ)*φ) := by
  classical
  rw [rationalCharacteristic_winding_expansion]
  unfold windingCoefficient
  simp_rw [Finset.sum_mul]
  symm
  simp_rw [Finset.sum_comm (s := windingRange q) (t := (Finset.univ : Finset (Equiv.Perm (Fin q))))]
  apply Finset.sum_congr rfl
  intro σ _
  simp_rw [Finset.sum_comm (s := windingRange q) (t := (Finset.univ : Finset (Fin q → WindingStep)))]
  apply Finset.sum_congr rfl
  intro a _
  have hx : windingX a ∈ windingRange q := Finset.mem_Icc.mpr (windingX_bounds a)
  have hy : windingY a ∈ windingRange q := Finset.mem_Icc.mpr (windingY_bounds a)
  rw [Finset.sum_eq_single_of_mem (windingX a) hx]
  · rw [Finset.sum_eq_single_of_mem (windingY a) hy]
    · simp
    · intro v _ hv
      simp [Ne.symm hv]
  · intro u _ hu
    simp [Ne.symm hu]

#print axioms rationalCharacteristic_winding_range

end ExtendedHarper
