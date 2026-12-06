import ExtendedHarper.SchurWalkCoefficients

/-! Restrict harmonic path sums to forward steps before identifying
them with the directed recurrence. -/

noncomputable section

namespace ExtendedHarper

open scoped BigOperators Polynomial Matrix
attribute [local instance] Classical.propDecidable

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The forward part retains the matrix entries for strictly increasing
harmonic index. The decreasing and diagonal entries are set to zero. -/
def forwardHarmonicPart {A : Type*} [Zero A] (coord : I → ℤ) (F : Matrix I I A) : Matrix I I A :=
  fun i j => if coord j < coord i then F i j else 0

omit [Fintype I] in
/-- When there are no stationary steps, keeping only forward walks
can equivalently be done on the single-step matrix. -/
theorem harmonicWalkCoeff_forwardPart {A : Type*} [Semiring A] (coord : I → ℤ)
    (F : Matrix I I A) (hD : ∀ i j, coord i = coord j → F i j = 0)
    (i j : I) (n : ℕ) (p : Fin n → I) :
    harmonicWalkCoeff (forwardHarmonicPart coord F) i j n p =
      if harmonicWalkForward coord i n p then harmonicWalkCoeff F i j n p else 0 := by
  classical
  induction n generalizing i with
  | zero => simp [harmonicWalkCoeff, harmonicWalkForward]
  | succ n ih =>
    simp only [harmonicWalkCoeff, harmonicWalkForward, ih, forwardHarmonicPart]
    by_cases hlt : coord (p 0) < coord i
    · simp only [hlt, ite_true, hlt.le, true_and]
      split_ifs <;> simp
    · by_cases he : coord (p 0) = coord i
      · have hz : F i (p 0) = 0 := hD _ _ he.symm
        simp [hlt,hz]
      · have hn : ¬ coord (p 0) ≤ coord i := by omega
        simp [hlt,hn]

/-- A strictly increasing walk between given indices cannot take more
steps than its displacement, giving a finite cutoff in the forward sum. -/
theorem forwardHarmonicPower_zero_of_distance_lt {A : Type*} [Semiring A]
    (coord : I → ℤ) (F : Matrix I I A) (n : ℕ) (i j : I)
    (h : coord i-coord j < (n : ℤ)) : ((forwardHarmonicPart coord F)^n) i j = 0 := by
  induction n generalizing i with
  | zero =>
    have hne : i ≠ j := fun he => by subst i; omega
    simp [hne]
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hforward : coord k < coord i
    · rw [ih k (by omega), mul_zero]
    · simp [forwardHarmonicPart,hforward]

/-- At the displacement degree the graded power of a harmonic matrix
is exactly the corresponding power of its forward part. -/
theorem graded_power_coeff_eq_forwardPower (coord : I → ℤ) (F : Matrix I I ℂ)
    (hD : ∀ i j, coord i = coord j → F i j = 0)
    (n : ℕ) (i j : I) (k : ℕ) (hk : (k : ℤ) = coord i-coord j) :
    ((gradedHarmonicMatrix coord F ^ n) i j).coeff k =
      ((forwardHarmonicPart coord F)^n) i j := by
  classical
  rw [graded_power_leading_forward _ _ _ _ _ _ hk, power_eq_harmonicWalk_sum]
  simp_rw [harmonicWalkCoeff_forwardPart coord F hD, harmonicWalkBackward_eq_zero_iff]

#print axioms graded_power_coeff_eq_forwardPower
#print axioms forwardHarmonicPower_zero_of_distance_lt


def forwardSchurLeft (w : ℝ) (R : ℤ) (h : ℕ) (C D x y : ℝ) :
    Matrix (Fin 2) (HarmonicInterior h) ℂ := fun i j =>
  if j.val < resonantHarmonic h i then interiorToResonant w R h C D x y 1 i j else 0

def forwardSchurRight (w : ℝ) (R : ℤ) (h : ℕ) (C D x y E : ℝ) :
    Matrix (HarmonicInterior h) (Fin 2) ℂ := fun i j =>
  if resonantHarmonic h j < i.val then
    ((interiorDetuning w R h C D x y E 0)⁻¹ * resonantToInterior w R h C D x y 1) i j
  else 0

private theorem interior_ne_resonant (h : ℕ) (a : HarmonicInterior h) (i : Fin 2) :
    a.val ≠ resonantHarmonic h i := by
  unfold resonantHarmonic
  split_ifs
  · exact (Finset.mem_filter.mp a.property).2.1
  · exact (Finset.mem_filter.mp a.property).2.2

/-- Grading the two endpoint couplings selects the matrix product of
their forward parts and the forward interior matrix power. -/
theorem schurWalk_leading_eq_forward_product (w : ℝ) (R : ℤ) (h : ℕ) (C D x y E : ℝ)
    (n : ℕ) (i j : Fin 2) (k : ℕ)
    (hu : IsUnit (interiorDetuning w R h C D x y E 0))
    (hk : (k : ℤ) = resonantHarmonic h i - resonantHarmonic h j) :
    (schurWalkPolynomial w R h C D x y E n i j).coeff k =
      (forwardSchurLeft w R h C D x y *
        (forwardHarmonicPart Subtype.val (interiorWalkCoefficient w R h C D x y E))^n *
        forwardSchurRight w R h C D x y E) i j := by
  classical
  have hD (a b : HarmonicInterior h) (he : a.val = b.val) :
      interiorWalkCoefficient w R h C D x y E a b = 0 := by
    rw [interiorWalkCoefficient_apply _ _ _ _ _ _ _ _ _ _ hu, ite_eq_left (Subtype.ext he)]
  rw [schurWalkPolynomial_leading_forward w R h C D x y E n i j k hk]
  simp only [Matrix.mul_apply]
  simp_rw [power_eq_harmonicWalk_sum, harmonicWalkCoeff_forwardPart Subtype.val _ hD,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun a _ =>
    Finset.sum_congr rfl (fun p _ => ?_)))
  rw [if_congr (schurWalkBackward_eq_zero_iff h i j n a b p) rfl rfl]
  have ha : a.val ≤ resonantHarmonic h i ↔ a.val < resonantHarmonic h i := by
    have hh := interior_ne_resonant h a i
    omega
  have hb : resonantHarmonic h j ≤ b.val ↔ resonantHarmonic h j < b.val := by
    have hh := interior_ne_resonant h b j
    omega
  simp only [ha,hb]
  unfold forwardSchurLeft forwardSchurRight schurWalkWeight
  split_ifs <;> simp_all

#print axioms schurWalk_leading_eq_forward_product


theorem schurWalk_forward_too_long (w : ℝ) (R : ℤ) (h : ℕ) (C D x y E : ℝ) (n : ℕ)
    (hu : IsUnit (interiorDetuning w R h C D x y E 0)) (hn : h < n+2) :
    (schurWalkPolynomial w R h C D x y E n 1 0).coeff h = 0 := by
  have h1 : resonantHarmonic h 1 = (h : ℤ) := by simp [resonantHarmonic]
  have h0 : resonantHarmonic h 0 = 0 := by simp [resonantHarmonic]
  rw [schurWalk_leading_eq_forward_product w R h C D x y E n 1 0 h hu (by rw [h1,h0,sub_zero])]
  simp only [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun b _ => ?_
  by_cases hb : 0 < b.val
  · suffices hh : (∑ a, forwardSchurLeft w R h C D x y 1 a *
        (forwardHarmonicPart Subtype.val (interiorWalkCoefficient w R h C D x y E) ^ n) a b) = 0 by
      rw [hh,zero_mul]
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases ha : a.val < (h : ℤ)
    · have hdist : a.val - b.val < (n : ℤ) := by omega
      rw [forwardHarmonicPower_zero_of_distance_lt _ _ _ _ _ hdist, mul_zero]
    · simp [forwardSchurLeft,h1,ha]
  · simp [forwardSchurRight,h0,hb]

#print axioms schurWalk_forward_too_long


/-- At sufficiently high truncation order the leading coefficient is
the direct resonant hop plus all forward walks through the interior.
Its cutoff may be reduced to length h. -/
theorem finiteSchur_leading_forward_product (w : ℝ) (R : ℤ) (h : ℕ) (C D x y E : ℝ) (N : ℕ)
    (hN : h-1 ≤ N) (hu : IsUnit (interiorDetuning w R h C D x y E 0)) :
    (finiteSchurPolynomial w R h C D x y E N 1 0).coeff h =
      resonantBlock w R h C D x y 1 1 0 +
        ∑ n ∈ Finset.range (h-1),
          (forwardSchurLeft w R h C D x y *
            (forwardHarmonicPart Subtype.val (interiorWalkCoefficient w R h C D x y E))^n *
            forwardSchurRight w R h C D x y E) 1 0 := by
  have hd : resonantHarmonic h 1 - resonantHarmonic h 0 = (h : ℤ) := by
    simp [resonantHarmonic]
  simp only [finiteSchurPolynomial, Matrix.add_apply, gradedHarmonicMatrix, Polynomial.coeff_add,
    Matrix.sum_apply, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, hd, Int.natAbs_natCast,
    ite_true]
  congr 1
  have he : (∑ n ∈ Finset.range (h-1), (schurWalkPolynomial w R h C D x y E n 1 0).coeff h) =
      ∑ n ∈ Finset.range N, (schurWalkPolynomial w R h C D x y E n 1 0).coeff h := by
    apply Finset.sum_subset (Finset.range_mono hN)
    intro n _ hn
    have hh : h < n+2 := by
      simp only [Finset.mem_range, not_lt] at hn
      omega
    exact schurWalk_forward_too_long w R h C D x y E n hu hh
  rw [← he]
  exact Finset.sum_congr rfl (fun n _ =>
    schurWalk_leading_eq_forward_product w R h C D x y E n 1 0 h hu hd.symm)

#print axioms finiteSchur_leading_forward_product


/-- The permitted forward hops on the guarded interior form a strictly
triangular matrix; hence a sufficiently long power vanishes. -/
theorem guardedForward_nilpotent (h : ℕ) (F : Matrix (HarmonicInterior h) (HarmonicInterior h) ℂ) :
    forwardHarmonicPart Subtype.val F ^ (3*h+3) = 0 := by
  ext i j
  have hi := Finset.mem_Icc.mp (Finset.mem_filter.mp i.property).1
  have hj := Finset.mem_Icc.mp (Finset.mem_filter.mp j.property).1
  change (forwardHarmonicPart Subtype.val F ^ (3*h+3)) i j = 0
  apply forwardHarmonicPower_zero_of_distance_lt
  push_cast
  omega

/-- The finite forward geometric sum is the two-sided algebraic
inverse of one minus the forward step matrix. -/
theorem guardedForward_geom (h : ℕ) (F : Matrix (HarmonicInterior h) (HarmonicInterior h) ℂ) :
    let Q := forwardHarmonicPart Subtype.val F
    let S := ∑ n ∈ Finset.range (3*h+3), Q^n
    (1-Q)*S = 1 ∧ S*(1-Q) = 1 := by
  dsimp only
  let Q := forwardHarmonicPart Subtype.val F
  have hQ : Q^(3*h+3) = 0 := guardedForward_nilpotent h F
  exact ⟨by rw [mul_neg_geom_sum, hQ, sub_zero],
    by rw [geom_sum_mul_neg, hQ, sub_zero]⟩

/-- The directed sum solves the triangular forced equations on the
interior and at nonpositive harmonics is identically zero when the
source acts only at positive harmonics. -/
theorem guardedForward_response (h : ℕ) (F : Matrix (HarmonicInterior h) (HarmonicInterior h) ℂ)
    (g : HarmonicInterior h → ℂ) (hg : ∀ i, i.val ≤ 0 → g i = 0) :
    let Q := forwardHarmonicPart Subtype.val F
    let v := (∑ n ∈ Finset.range (3*h+3), Q^n) *ᵥ g
    v = g + Q *ᵥ v ∧ ∀ i, i.val ≤ 0 → v i = 0 := by
  dsimp only
  let Q := forwardHarmonicPart Subtype.val F
  let S := ∑ n ∈ Finset.range (3*h+3), Q^n
  let v := S *ᵥ g
  have hm : (1-Q)*S = 1 := (guardedForward_geom h F).1
  constructor
  · have hv := congrArg (fun A : Matrix _ _ ℂ => A *ᵥ g) hm
    change ((1-Q)*S)*ᵥ g = (1 : Matrix (HarmonicInterior h) (HarmonicInterior h) ℂ) *ᵥ g at hv
    rw [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.one_mulVec] at hv
    exact (sub_eq_iff_eq_add.mp hv)
  · intro i hi
    change (S *ᵥ g) i = 0
    simp only [S, Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : j.val ≤ 0
    · simp [hg j hj]
    · apply Finset.sum_eq_zero
      intro n _
      have hn : i.val-j.val < (n : ℤ) := by omega
      rw [forwardHarmonicPower_zero_of_distance_lt _ _ _ _ _ hn, zero_mul]

#print axioms guardedForward_response


/-- The only permitted forward step weights are the literal single and
double harmonic crossings. -/
def forwardHarmonicEntry (w : ℝ) (R : ℤ) (h : ℕ) (D x y : ℝ) (i j : ℤ) : ℂ :=
  if i = j+1 then harmonicSingle w R h x y 1 j
  else if i = j+2 then harmonicDouble w R h D 1 j
  else 0

theorem forwardHarmonicEntry_eq_ite (w : ℝ) (R : ℤ) (h : ℕ) (C D x y : ℝ) (i j : ℤ) :
    (if j < i then harmonicEntry w R h C D x y 1 i j else 0) =
      forwardHarmonicEntry w R h D x y i j := by
  unfold harmonicEntry forwardHarmonicEntry
  split_ifs <;> (first | rfl | omega)

theorem forwardInterior_apply (w : ℝ) (R : ℤ) (h : ℕ) (C D x y E : ℝ)
    (i j : HarmonicInterior h) (hu : IsUnit (interiorDetuning w R h C D x y E 0)) :
    forwardHarmonicPart Subtype.val (interiorWalkCoefficient w R h C D x y E) i j =
      ((E : ℂ)-(rowFreeEnergy w R h C i.val : ℂ))⁻¹ *
        forwardHarmonicEntry w R h D x y i.val j.val := by
  rw [← forwardHarmonicEntry_eq_ite w R h C D x y]
  unfold forwardHarmonicPart
  by_cases hlt : j.val < i.val
  · have hne : i ≠ j := fun he => by subst j; omega
    simp [hlt, interiorWalkCoefficient_apply _ _ _ _ _ _ _ _ _ _ hu, hne]
  · simp [hlt]

theorem forwardSchurLeft_apply (w : ℝ) (R : ℤ) (h : ℕ) (C D x y : ℝ)
    (i : Fin 2) (j : HarmonicInterior h) :
    forwardSchurLeft w R h C D x y i j =
      forwardHarmonicEntry w R h D x y (resonantHarmonic h i) j.val := by
  exact forwardHarmonicEntry_eq_ite w R h C D x y _ _

theorem forwardSchurRight_apply (w : ℝ) (R : ℤ) (h : ℕ) (C D x y E : ℝ)
    (i : HarmonicInterior h) (j : Fin 2) (hu : IsUnit (interiorDetuning w R h C D x y E 0)) :
    forwardSchurRight w R h C D x y E i j =
      ((E : ℂ)-(rowFreeEnergy w R h C i.val : ℂ))⁻¹ *
        forwardHarmonicEntry w R h D x y i.val (resonantHarmonic h j) := by
  rw [interiorDetuning_at_zero, Matrix.isUnit_diagonal] at hu
  -- The inverse diagonal is evaluated coordinatewise because every
  -- interior detuning is nonzero.
  have hinv (f : HarmonicInterior h → ℂ) (hf : IsUnit f) (k : HarmonicInterior h) :
      Ring.inverse f k = (f k)⁻¹ := by
    exact eq_inv_of_mul_eq_one_left (congrArg (fun g : HarmonicInterior h → ℂ => g k)
      (Ring.inverse_mul_cancel f hf))
  rw [← forwardHarmonicEntry_eq_ite w R h C D x y]
  unfold forwardSchurRight
  by_cases hlt : resonantHarmonic h j < i.val
  · rw [ite_eq_left hlt, ite_eq_left hlt, interiorDetuning_at_zero, Matrix.inv_diagonal,
      Matrix.diagonal_mul, hinv _ hu, Complex.ofReal_sub]
    rfl
  · simp [hlt]

#print axioms forwardInterior_apply
#print axioms forwardSchurRight_apply

end ExtendedHarper
