import ExtendedHarper.HarmonicForwardPowers

/-! The finite forward response obeys the manuscript's directed path
recurrence, read from the terminal harmonic. -/

noncomputable section

namespace ExtendedHarper

open scoped Matrix BigOperators

private def extendInterior (h : ℕ) (u : HarmonicInterior h → ℂ) (j : ℤ) : ℂ :=
  if hj : j ∈ (guardedIndices h).filter (fun i => i ≠ (0:ℤ) ∧ i ≠ (h:ℤ)) then
    u ⟨j,hj⟩ else 0

private theorem extendInterior_at (h : ℕ) (u : HarmonicInterior h → ℂ) (j : HarmonicInterior h) :
    extendInterior h u j.val = u j := by simp [extendInterior,j.property]

private theorem extendInterior_zero_of_nonpos (h : ℕ) (u : HarmonicInterior h → ℂ)
    (hu : ∀ i, i.val ≤ 0 → u i = 0) (j : ℤ) (hj : j ≤ 0) :
    extendInterior h u j = 0 := by
  unfold extendInterior
  split_ifs with hs
  · exact hu ⟨j,hs⟩ hj
  · rfl

private theorem sum_select_interior (h : ℕ) (u : HarmonicInterior h → ℂ) (j : ℤ) :
    (∑ k : HarmonicInterior h, if k.val = j then u k else 0) = extendInterior h u j := by
  classical
  unfold extendInterior
  split_ifs with hj
  · let k : HarmonicInterior h := ⟨j,hj⟩
    rw [Finset.sum_eq_single k]
    · simp [k]
    · intro b _ hb
      have hne : b.val ≠ j := fun he => hb (Subtype.ext he)
      simp [hne]
    · simp
  · apply Finset.sum_eq_zero
    intro k _
    have hne : k.val ≠ j := fun h => hj (h ▸ k.property)
    simp [hne]

private theorem sum_forward_entries (w : ℝ) (R : ℤ) (h : ℕ) (D x y : ℝ)
    (u : HarmonicInterior h → ℂ) (i : ℤ) :
    (∑ j : HarmonicInterior h, forwardHarmonicEntry w R h D x y i j.val * u j) =
      harmonicSingle w R h x y 1 (i-1)*extendInterior h u (i-1) +
      harmonicDouble w R h D 1 (i-2)*extendInterior h u (i-2) := by
  rw [← sum_select_interior, ← sum_select_interior, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  unfold forwardHarmonicEntry
  split_ifs <;> try omega
  · simp [show (j.val : ℤ) = i-1 by omega]
  · simp [show (j.val : ℤ) = i-2 by omega]
  · simp

def harmonicDetuning (w : ℝ) (R : ℤ) (h : ℕ) (C E : ℝ) (j : ℤ) : ℂ :=
  (E : ℂ)-(rowFreeEnergy w R h C j : ℂ)

def interiorForwardResponse (w : ℝ) (R : ℤ) (h : ℕ) (C D x y E : ℝ) :
    HarmonicInterior h → ℂ :=
  (∑ n ∈ Finset.range (3*h+3),
      (forwardHarmonicPart Subtype.val (interiorWalkCoefficient w R h C D x y E))^n) *ᵥ
    (fun j => forwardSchurRight w R h C D x y E j 0)

private theorem harmonicDetuning_ne_zero (w : ℝ) (R : ℤ) (h : ℕ) (C D x y E : ℝ)
    (hu : IsUnit (interiorDetuning w R h C D x y E 0)) (j : HarmonicInterior h) :
    harmonicDetuning w R h C E j.val ≠ 0 := by
  rw [interiorDetuning_at_zero, Matrix.isUnit_diagonal] at hu
  have he := isUnit_iff_ne_zero.mp (hu.apply j)
  simpa only [harmonicDetuning, Complex.ofReal_sub] using he

private theorem interiorForwardResponse_properties (w : ℝ) (R : ℤ) (h : ℕ) (C D x y E : ℝ) :
    let u := interiorForwardResponse w R h C D x y E
    let g := fun j => forwardSchurRight w R h C D x y E j 0
    let Q := forwardHarmonicPart Subtype.val (interiorWalkCoefficient w R h C D x y E)
    u = g + Q *ᵥ u ∧ ∀ j, j.val ≤ 0 → u j = 0 := by
  exact guardedForward_response h _ _ (fun j hj => by
    simp [forwardSchurRight,resonantHarmonic,not_lt.mpr hj])

/-- The directed response satisfies the literal last-hop recurrence,
with source at 0 and with the reciprocal detuning at each visited
interior destination. -/
theorem interiorForwardResponse_recurrence (w : ℝ) (R : ℤ) (h : ℕ) (C D x y E : ℝ)
    (hu : IsUnit (interiorDetuning w R h C D x y E 0)) (i : HarmonicInterior h) :
    let u := interiorForwardResponse w R h C D x y E
    harmonicDetuning w R h C E i.val * u i =
      forwardHarmonicEntry w R h D x y i.val 0 +
        (harmonicSingle w R h x y 1 (i.val-1)*extendInterior h u (i.val-1) +
        harmonicDouble w R h D 1 (i.val-2)*extendInterior h u (i.val-2)) := by
  dsimp only
  let u := interiorForwardResponse w R h C D x y E
  have he := congrFun (interiorForwardResponse_properties w R h C D x y E).1 i
  change u i = forwardSchurRight w R h C D x y E i 0 +
    ∑ j : HarmonicInterior h,
      forwardHarmonicPart Subtype.val (interiorWalkCoefficient w R h C D x y E) i j * u j at he
  rw [forwardSchurRight_apply _ _ _ _ _ _ _ _ _ _ hu] at he
  simp only [resonantHarmonic, ite_true] at he
  simp_rw [forwardInterior_apply w R h C D x y E i _ hu, mul_assoc] at he
  simp only [← Finset.mul_sum, ← mul_add] at he
  change u i = (harmonicDetuning w R h C E i.val)⁻¹ *
    (forwardHarmonicEntry w R h D x y i.val 0 +
      ∑ j : HarmonicInterior h, forwardHarmonicEntry w R h D x y i.val j.val * u j) at he
  change harmonicDetuning w R h C E i.val * u i = _
  rw [he, ← mul_assoc, mul_inv_cancel₀ (harmonicDetuning_ne_zero w R h C D x y E hu i), one_mul,
    sum_forward_entries]

#print axioms interiorForwardResponse_recurrence


private theorem extendInterior_zero (h : ℕ) (u : HarmonicInterior h → ℂ) :
    extendInterior h u 0 = 0 := by simp [extendInterior]

def forwardResponseWithSource (h : ℕ) (u : HarmonicInterior h → ℂ) (j : ℤ) : ℂ :=
  if j = 0 then 1 else extendInterior h u j

private theorem source_last_hops (w : ℝ) (R : ℤ) (h : ℕ) (D x y : ℝ)
    (u : HarmonicInterior h → ℂ) (i : ℤ) :
    forwardHarmonicEntry w R h D x y i 0 +
        (harmonicSingle w R h x y 1 (i-1)*extendInterior h u (i-1) +
          harmonicDouble w R h D 1 (i-2)*extendInterior h u (i-2)) =
      harmonicSingle w R h x y 1 (i-1)*forwardResponseWithSource h u (i-1) +
        harmonicDouble w R h D 1 (i-2)*forwardResponseWithSource h u (i-2) := by
  by_cases h1 : i = 1
  · subst i
    simp [forwardHarmonicEntry,forwardResponseWithSource,extendInterior_zero]
  · by_cases h2 : i = 2
    · subst i
      simp [forwardHarmonicEntry,forwardResponseWithSource,extendInterior_zero,add_comm]
    · have hn₁ : i-1 ≠ 0 := by omega
      have hn₂ : i-2 ≠ 0 := by omega
      simp [forwardHarmonicEntry,forwardResponseWithSource,h1,h2,hn₁,hn₂]

theorem interiorForwardResponse_source_recurrence (w : ℝ) (R : ℤ) (h : ℕ) (C D x y E : ℝ)
    (hu : IsUnit (interiorDetuning w R h C D x y E 0)) (i : HarmonicInterior h) :
    let u := interiorForwardResponse w R h C D x y E
    harmonicDetuning w R h C E i.val * u i =
      harmonicSingle w R h x y 1 (i.val-1)*forwardResponseWithSource h u (i.val-1) +
        harmonicDouble w R h D 1 (i.val-2)*forwardResponseWithSource h u (i.val-2) := by
  dsimp only
  rw [interiorForwardResponse_recurrence w R h C D x y E hu i, source_last_hops]

private theorem interior_positive_mem (h k : ℕ) (hk : 0 < k) (hkh : k < h) :
    (k : ℤ) ∈ (guardedIndices h).filter (fun j => j ≠ (0:ℤ) ∧ j ≠ (h:ℤ)) := by
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega, by omega⟩

private theorem responseAtPositive_eq (w : ℝ) (R : ℤ) (h : ℕ) (C D x y E : ℝ)
    (hu : IsUnit (interiorDetuning w R h C D x y E 0)) (k : ℕ) (hkh : k < h) :
    let u := interiorForwardResponse w R h C D x y E
    let s := fun j : ℕ => harmonicSingle w R h x y 1 (j : ℤ)
    let d := fun j : ℕ => harmonicDouble w R h D 1 (j : ℤ)
    let δ := fun j : ℕ => harmonicDetuning w R h C E (j : ℤ)
    forwardResponseWithSource h u (k : ℤ) =
      if k = 0 then 1 else Reflection.forwardWalkWeight s d δ 0 k / δ k := by
  dsimp only
  let u := interiorForwardResponse w R h C D x y E
  let s := fun j : ℕ => harmonicSingle w R h x y 1 (j : ℤ)
  let d := fun j : ℕ => harmonicDouble w R h D 1 (j : ℤ)
  let δ := fun j : ℕ => harmonicDetuning w R h C E (j : ℤ)
  have hδ (j : ℕ) (hj : 0 < j) (hjh : j < h) : δ j ≠ 0 :=
    harmonicDetuning_ne_zero w R h C D x y E hu ⟨j,interior_positive_mem h j hj hjh⟩
  have hneg : forwardResponseWithSource h u (-1 : ℤ) = 0 := by
    simp only [forwardResponseWithSource, show (-1:ℤ) ≠ 0 by norm_num, ite_false]
    exact extendInterior_zero_of_nonpos h u
      (interiorForwardResponse_properties w R h C D x y E).2 _ (by norm_num)
  change forwardResponseWithSource h u (k : ℤ) =
    if k = 0 then 1 else Reflection.forwardWalkWeight s d δ 0 k / δ k
  induction k using Nat.twoStepInduction with
  | zero => simp [forwardResponseWithSource]
  | one =>
    have hm := interior_positive_mem h 1 (by omega) hkh
    let i : HarmonicInterior h := ⟨1,hm⟩
    have hr := interiorForwardResponse_source_recurrence w R h C D x y E hu i
    dsimp only at hr
    have hi : i.val = (1 : ℤ) := rfl
    have hsrc : forwardResponseWithSource h u 0 = 1 := by simp [forwardResponseWithSource]
    simp only [hi, show (1:ℤ)-1=0 by norm_num, show (1:ℤ)-2=-1 by norm_num] at hr
    change δ 1 * u i = s 0 * forwardResponseWithSource h u 0 +
      harmonicDouble w R h D 1 (-1) * forwardResponseWithSource h u (-1) at hr
    rw [hsrc,hneg,mul_one,mul_zero,add_zero] at hr
    have he : forwardResponseWithSource h u (1 : ℤ) = u i := by
      simp only [forwardResponseWithSource, one_ne_zero, ite_false]
      exact extendInterior_at h u i
    simp only [Nat.cast_one, one_ne_zero, ite_false, Reflection.forwardWalkWeight, he]
    apply (eq_div_iff (hδ 1 (by omega) hkh)).mpr
    simpa only [mul_comm] using hr
  | more n ih₀ ih₁ =>
    have hm := interior_positive_mem h (n+2) (by omega) hkh
    let i : HarmonicInterior h := ⟨((n+2 : ℕ) : ℤ),hm⟩
    have hi : i.val = ((n+2 : ℕ) : ℤ) := rfl
    have hr := interiorForwardResponse_source_recurrence w R h C D x y E hu i
    have hn₁ : i.val-1 = ((n+1 : ℕ) : ℤ) := by omega
    have hn₂ : i.val-2 = (n : ℤ) := by omega
    dsimp only at hr
    rw [hn₁,hn₂] at hr
    change δ (n+2)*u i =
      s (n+1)*forwardResponseWithSource h u (n+1 : ℕ) +
        d n*forwardResponseWithSource h u (n : ℕ) at hr
    rw [ih₁ (by omega), ih₀ (by omega)] at hr
    have he : forwardResponseWithSource h u ((n+2 : ℕ) : ℤ) = u i := by
      simp only [← hi, forwardResponseWithSource, show i.val ≠ 0 by omega, ite_false]
      exact extendInterior_at h u i
    rw [he, ite_eq_right (by omega : n+2 ≠ 0)]
    apply (eq_div_iff (hδ (n+2) (by omega) hkh)).mpr
    rw [Reflection.forwardWalkWeight_split_last s d δ 0 n
      (fun j hj hjh => hδ j hj (by omega))]
    simp only [zero_add]
    by_cases hzero : n=0
    · subst n
      simp [Reflection.forwardWalkWeight] at hr ⊢
      linear_combination hr
    · simp only [hzero, ite_false, show n+1 ≠ 0 by omega] at hr ⊢
      linear_combination hr

#print axioms responseAtPositive_eq


/-- The coefficient at degree h is obtained by evaluating the
directed interior response at the terminal harmonic, without dividing
out the terminal detuning. -/
theorem finiteSchur_leading_eq_terminal_response (w : ℝ) (R : ℤ) (h : ℕ)
    (hh : 0 < h) (C D x y E : ℝ) (N : ℕ) (hN : h-1 ≤ N)
    (hu : IsUnit (interiorDetuning w R h C D x y E 0)) :
    (finiteSchurPolynomial w R h C D x y E N 1 0).coeff h =
      let u := interiorForwardResponse w R h C D x y E
      harmonicSingle w R h x y 1 ((h : ℤ)-1)*forwardResponseWithSource h u ((h : ℤ)-1) +
        harmonicDouble w R h D 1 ((h : ℤ)-2)*forwardResponseWithSource h u ((h : ℤ)-2) := by
  let L := forwardSchurLeft w R h C D x y
  let Q := forwardHarmonicPart Subtype.val (interiorWalkCoefficient w R h C D x y E)
  let G := forwardSchurRight w R h C D x y E
  let u := interiorForwardResponse w R h C D x y E
  rw [finiteSchur_leading_forward_product w R h C D x y E N hN hu]
  change resonantBlock w R h C D x y 1 1 0 + (∑ n ∈ Finset.range (h-1), (L*Q^n*G) 1 0) = _
  have hsum : (∑ n ∈ Finset.range (h-1), (L*Q^n*G) 1 0) =
       ∑ n ∈ Finset.range (3*h+3), (L*Q^n*G) 1 0 := by
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro n _ hn
    have hh' : h < n+2 := by
      simp only [Finset.mem_range, not_lt] at hn
      omega
    rw [← schurWalk_leading_eq_forward_product w R h C D x y E n 1 0 h hu
      (by simp [resonantHarmonic])]
    exact schurWalk_forward_too_long w R h C D x y E n hu hh'
  have hsumM : (∑ n ∈ Finset.range (3*h+3), L*Q^n*G) =
      L*(∑ n ∈ Finset.range (3*h+3), Q^n)*G := by
    rw [Matrix.mul_sum, Matrix.sum_mul]
  rw [hsum, ← Matrix.sum_apply, hsumM]
  have hm : (L * (∑ n ∈ Finset.range (3*h+3), Q^n) * G) 1 0 =
      ∑ j : HarmonicInterior h, forwardHarmonicEntry w R h D x y (h : ℤ) j.val * u j := by
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro j _
    change forwardSchurLeft w R h C D x y 1 j *
      ((∑ n ∈ Finset.range (3*h+3), Q^n)*G) j 0 = _
    rw [forwardSchurLeft_apply]
    simp only [resonantHarmonic, one_ne_zero, ite_false, Matrix.mul_apply]
    rfl
  rw [hm, sum_forward_entries]
  have hr : resonantBlock w R h C D x y 1 1 0 =
      forwardHarmonicEntry w R h D x y (h : ℤ) 0 := by
    rw [← forwardHarmonicEntry_eq_ite w R h C D x y, ite_eq_left (by exact_mod_cast hh)]
    simp [resonantBlock,resonantHarmonic]
  rw [hr, source_last_hops]

#print axioms finiteSchur_leading_eq_terminal_response


/-- The coefficient at degree h in the actual guarded Schur block is
the manuscript's forward sum, without any approximation at this step. -/
theorem finiteSchur_leading_eq_forwardWalk (w : ℝ) (R : ℤ) (h : ℕ)
    (hh : 0 < h) (C D x y E : ℝ) (N : ℕ) (hN : h-1 ≤ N)
    (hu : IsUnit (interiorDetuning w R h C D x y E 0)) :
    (finiteSchurPolynomial w R h C D x y E N 1 0).coeff h =
      Reflection.forwardWalkWeight
        (fun j => harmonicSingle w R h x y 1 (j : ℤ))
        (fun j => harmonicDouble w R h D 1 (j : ℤ))
        (fun j => harmonicDetuning w R h C E (j : ℤ)) 0 h := by
  rw [finiteSchur_leading_eq_terminal_response w R h hh C D x y E N hN hu]
  rcases h with _|h
  · omega
  rcases h with _|n
  · have hz : forwardResponseWithSource 1 (interiorForwardResponse w R 1 C D x y E) (-1) = 0 := by
      unfold forwardResponseWithSource
      rw [ite_eq_right (by norm_num : (-1:ℤ) ≠ 0)]
      exact extendInterior_zero_of_nonpos _ _
        (interiorForwardResponse_properties w R 1 C D x y E).2 _ (by norm_num)
    norm_num [Reflection.forwardWalkWeight, forwardResponseWithSource] at hz ⊢
    simp [hz]
  · let h := n+2
    let u := interiorForwardResponse w R h C D x y E
    let s := fun j : ℕ => harmonicSingle w R h x y 1 (j : ℤ)
    let d := fun j : ℕ => harmonicDouble w R h D 1 (j : ℤ)
    let δ := fun j : ℕ => harmonicDetuning w R h C E (j : ℤ)
    have h1 : (h : ℤ)-1 = ((n+1 : ℕ) : ℤ) := by dsimp [h]; omega
    have h2 : (h : ℤ)-2 = (n : ℤ) := by dsimp [h]; omega
    change _*_ + _*_ = Reflection.forwardWalkWeight s d δ 0 (n+2)
    have hL : harmonicSingle w R h x y 1 ((h : ℤ)-1)*forwardResponseWithSource h u ((h : ℤ)-1) +
        harmonicDouble w R h D 1 ((h : ℤ)-2)*forwardResponseWithSource h u ((h : ℤ)-2) =
        s (n+1)*forwardResponseWithSource h u ((n+1 : ℕ) : ℤ) +
          d n*forwardResponseWithSource h u (n : ℤ) := by rw [h1,h2]
    rw [hL, responseAtPositive_eq w R h C D x y E hu (n+1) (by dsimp [h]; omega),
      responseAtPositive_eq w R h C D x y E hu n (by dsimp [h]; omega)]
    rw [Reflection.forwardWalkWeight_split_last s d δ 0 n
      (fun j hj hjh => harmonicDetuning_ne_zero w R h C D x y E hu
        ⟨(j : ℤ),interior_positive_mem h j hj (by dsimp [h]; omega)⟩)]
    simp only [zero_add]
    by_cases hz : n = 0
    · subst n
      simp [Reflection.forwardWalkWeight, s, d, δ]
      ring
    · simp only [hz, ite_false, show n+1 ≠ 0 by omega]
      ring

/-- At the resonant energy the checked determinant criterion is the
criterion for the actual leading coefficient in the finite Schur block. -/
theorem finiteSchur_leading_at_resonance_ne_zero_iff (α : ℝ) (hα : Irrational α) (R : ℤ)
    (h : ℕ) (hh : 0 < h) (C D x y : ℝ) (hC : C ≠ 0) (N : ℕ) (hN : h-1 ≤ N) :
    let w := Real.pi*α
    (finiteSchurPolynomial w R h C D x y (rowFreeEnergy w R h C 0) N 1 0).coeff h ≠ 0 ↔
      ∀ j < h, Reflection.restoredMark x y (C*D) (Reflection.midpointAngle w R h j) ≠ 0 := by
  dsimp only
  rw [finiteSchur_leading_eq_forwardWalk _ R h hh C D x y _ N hN
    (interiorDetuning_isUnit_at_resonance α hα R h C D x y hC)]
  exact Reflection.row_forwardWalk_ne_zero_iff α hα R h hh C D x y (by exact_mod_cast hC)

#print axioms finiteSchur_leading_eq_forwardWalk
#print axioms finiteSchur_leading_at_resonance_ne_zero_iff


/-- The actual coefficient in the guarded pair expansion is the
determinant formula (3.5), with its sign and its detuning denominator. -/
theorem finiteSchur_leading_at_resonance_formula (α : ℝ) (hα : Irrational α) (R : ℤ)
    (h : ℕ) (hh : 0 < h) (C D x y : ℝ) (hC : C ≠ 0) (N : ℕ) (hN : h-1 ≤ N) :
    let w := Real.pi*α
    let E₀ := rowFreeEnergy w R h C 0
    let δ := fun j : ℕ => harmonicDetuning w R h C E₀ (j : ℤ)
    (finiteSchurPolynomial w R h C D x y E₀ N 1 0).coeff h =
      (((y : ℂ)+(-1 : ℂ)^R*(x : ℂ))^(h%2) *
        ∏ j ∈ Finset.range (h/2), (Reflection.restoredMark x y (C*D)
          (Reflection.midpointAngle w R h j) : ℂ)) /
          ∏ j ∈ Finset.range (h-1), δ (j+1) := by
  dsimp only
  rw [finiteSchur_leading_eq_forwardWalk _ R h hh C D x y _ N hN
    (interiorDetuning_isUnit_at_resonance α hα R h C D x y hC)]
  exact Reflection.row_forwardWalk_formula α hα R h hh C D x y (by exact_mod_cast hC)

#print axioms finiteSchur_leading_at_resonance_formula


open Filter Topology Asymptotics

private theorem analyticAt_walkEnergy (single double : ℕ → ℂ) (e : ℕ → ℝ)
    (E₀ : ℝ) (r n : ℕ) (hne : ∀ j, r < j → j < r+n → E₀ ≠ e j) :
    AnalyticAt ℝ (fun E : ℝ => Reflection.forwardWalkWeight single double
      (fun j => (E : ℂ)-(e j : ℂ)) r n) E₀ := by
  have hδ (k : ℕ) : AnalyticAt ℝ (fun E : ℝ => (E : ℂ)-(e k : ℂ)) E₀ :=
    (Complex.ofRealCLM.analyticAt _).sub analyticAt_const
  induction n using Nat.twoStepInduction generalizing r with
  | zero => exact analyticAt_const
  | one => exact analyticAt_const
  | more n ih₀ ih₁ =>
    have h1 : ((E₀ : ℂ)-(e (r+1) : ℂ)) ≠ 0 := by
      exact_mod_cast sub_ne_zero.mpr (hne _ (by omega) (by omega))
    have h2 : (if n=0 then 1 else ((E₀ : ℂ)-(e (r+2) : ℂ))) ≠ 0 := by
      split_ifs with hh
      · exact one_ne_zero
      · exact_mod_cast sub_ne_zero.mpr (hne _ (by omega) (by omega))
    have hδ' : AnalyticAt ℝ (fun E : ℝ => if n=0 then 1 else ((E : ℂ)-(e (r+2) : ℂ))) E₀ := by
      split_ifs
      · exact analyticAt_const
      · exact hδ _
    rw [show (fun E : ℝ => Reflection.forwardWalkWeight single double
        (fun j => (E : ℂ)-(e j : ℂ)) r (n+2)) =
      (fun E : ℝ => single r / ((E : ℂ)-(e (r+1) : ℂ)) *
        Reflection.forwardWalkWeight single double (fun j => (E : ℂ)-(e j : ℂ)) (r+1) (n+1) +
        double r / (if n=0 then 1 else ((E : ℂ)-(e (r+2) : ℂ))) *
        Reflection.forwardWalkWeight single double (fun j => (E : ℂ)-(e j : ℂ)) (r+2) n) from rfl]
    exact ((analyticAt_const.div (hδ _) h1).mul
      (ih₁ (r+1) (fun j hj hjh => hne j (by omega) (by omega)))).add
      ((analyticAt_const.div hδ' h2).mul
        (ih₀ (r+2) (fun j hj hjh => hne j (by omega) (by omega))))

def forwardAmplitudeAtEnergy (w : ℝ) (R : ℤ) (h : ℕ) (C D x y E : ℝ) : ℂ :=
  Reflection.forwardWalkWeight (fun j => harmonicSingle w R h x y 1 (j : ℤ))
    (fun j => harmonicDouble w R h D 1 (j : ℤ))
    (fun j => harmonicDetuning w R h C E (j : ℤ)) 0 h

theorem forwardAmplitudeAtEnergy_analytic (α : ℝ) (hα : Irrational α) (R : ℤ)
    (h : ℕ) (C D x y : ℝ) (hC : C ≠ 0) :
    let w := Real.pi*α
    AnalyticAt ℝ (forwardAmplitudeAtEnergy w R h C D x y) (rowFreeEnergy w R h C 0) := by
  dsimp only
  apply analyticAt_walkEnergy
  intro j hj hjh he
  have hz := (rowFreeEnergy_eq_at_resonance_iff α hα R h C hC (j : ℤ)).mp he.symm
  omega

/-- The leading forward amplitude changes by at most first order in
the energy displacement from resonance. -/
theorem forwardAmplitude_energy_bigO (α : ℝ) (hα : Irrational α) (R : ℤ)
    (h : ℕ) (C D x y : ℝ) (hC : C ≠ 0) :
    let w := Real.pi*α
    let E₀ := rowFreeEnergy w R h C 0
    (fun E => forwardAmplitudeAtEnergy w R h C D x y E -
      forwardAmplitudeAtEnergy w R h C D x y E₀) =O[𝓝 E₀] (fun E => E-E₀) :=
  (forwardAmplitudeAtEnergy_analytic α hα R h C D x y hC).differentiableAt.isBigO_sub

#print axioms forwardAmplitude_energy_bigO

end ExtendedHarper
