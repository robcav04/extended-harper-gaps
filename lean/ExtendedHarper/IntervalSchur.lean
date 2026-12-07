import ExtendedHarper.GuardCofactor

/-! The full Schur complement on any consecutive harmonic interval containing the pair. -/

noncomputable section
namespace ExtendedHarper
open Finset Filter Topology
open scoped BigOperators Matrix

/-- The integer interval retained for the harmonic matrix, including both resonances. -/
structure HarmonicInterval (h : ℕ) where
  lo : ℤ
  hi : ℤ
  lower : lo ≤ 0
  upper : (h : ℤ) ≤ hi

def intervalHarmonicIndices {h : ℕ} (I : HarmonicInterval h) : Finset ℤ :=
  (Finset.Icc I.lo I.hi).filter (fun j => j ≠ 0 ∧ j ≠ (h : ℤ))

abbrev IntervalHarmonicInterior {h : ℕ} (I : HarmonicInterval h) :=
  ↥(intervalHarmonicIndices I)

def intervalDetuning (α C y s t : ℝ) (R : ℤ) (h : ℕ)
    (u v : ℂ) (E : ℝ) (I : HarmonicInterval h) :
    Matrix (IntervalHarmonicInterior I) (IntervalHarmonicInterior I) ℂ :=
  Matrix.scalar _ (E : ℂ) - Matrix.of (fun (i j : IntervalHarmonicInterior I) =>
    harmonicEntry α C y s t R h u v i.val j.val)

def intervalOut (α C y s t : ℝ) (R : ℤ) (h : ℕ) (u v : ℂ)
    (I : HarmonicInterval h) : Matrix (Fin 2) (IntervalHarmonicInterior I) ℂ :=
  fun i j => harmonicEntry α C y s t R h u v (resonantHarmonic h i) j.val

def intervalIn (α C y s t : ℝ) (R : ℤ) (h : ℕ) (u v : ℂ)
    (I : HarmonicInterval h) : Matrix (IntervalHarmonicInterior I) (Fin 2) ℂ :=
  fun i j => harmonicEntry α C y s t R h u v i.val (resonantHarmonic h j)

def intervalEffectivePair (α C y s t : ℝ) (R : ℤ) (h : ℕ) (u v : ℂ) (E : ℝ)
    (I : HarmonicInterval h) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of (fun (i j : Fin 2) => harmonicEntry α C y s t R h u v
    (resonantHarmonic h i) (resonantHarmonic h j)) +
    intervalOut α C y s t R h u v I * (intervalDetuning α C y s t R h u v E I)⁻¹ *
      intervalIn α C y s t R h u v I

private theorem matrix_inverse_respects_partition
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    {A : Matrix ι ι ℂ} (hA : IsUnit A) (f : ι → κ)
    (hz : ∀ i j, f i ≠ f j → A i j = 0)
    {i j : ι} (hij : f i ≠ f j) : A⁻¹ i j = 0 := by
  let d : ι → ℂ := fun k => if f k = f i then 1 else 0
  let D := Matrix.diagonal d
  have hD : A * D = D * A := by
    ext k l
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases h : f k = f l
    · rw [show d k = d l by simp [d,h]]
      apply mul_comm
    · simp [hz k l h]
  have hu := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have he : D * A⁻¹ = A⁻¹ * D := calc
    _ = 1 * (D * A⁻¹) := by simp
    _ = (A⁻¹ * A) * (D * A⁻¹) := by rw [Matrix.nonsing_inv_mul _ hu]
    _ = A⁻¹ * ((A * D) * A⁻¹) := by simp only [mul_assoc]
    _ = A⁻¹ * (D * (A * A⁻¹)) := by rw [hD, mul_assoc]
    _ = _ := by rw [Matrix.mul_nonsing_inv _ hu, mul_one]
  have h := congrArg (fun M : Matrix ι ι ℂ => M i j) he
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at h
  simpa [d,Ne.symm hij] using h

def intervalPart (h : ℕ) {I : HarmonicInterval h} (j : IntervalHarmonicInterior I) : ℕ :=
  if j.val < 0 then 0 else if j.val < (h : ℤ) then 1 else 2

private theorem interval_not_endpoints {h : ℕ} {I : HarmonicInterval h} (j : IntervalHarmonicInterior I) :
    j.val ≠ 0 ∧ j.val ≠ (h : ℤ) :=
  (Finset.mem_filter.mp (show j.val ∈ (Finset.Icc I.lo I.hi).filter
    (fun k => k ≠ 0 ∧ k ≠ (h : ℤ)) from j.property)).2

private theorem intervalDetuning_disconnected (α C y s t : ℝ) (R : ℤ)
    (h : ℕ) (u v : ℂ) (E : ℝ) (I : HarmonicInterval h) (i j : IntervalHarmonicInterior I)
    (hpart : intervalPart h i ≠ intervalPart h j) :
    intervalDetuning α C y s t R h u v E I i j = 0 := by
  have he : i ≠ j := fun hh => by subst j; exact hpart rfl
  have hnear : i.val + 1 ≠ j.val ∧ j.val + 1 ≠ i.val := by
    have hi := interval_not_endpoints i
    have hj := interval_not_endpoints j
    unfold intervalPart at hpart
    split_ifs at hpart <;> omega
  simp [intervalDetuning, Matrix.scalar_apply, harmonicEntry, he,
    hnear.1, hnear.2]

theorem intervalInverse_disconnected (α C y s t : ℝ) (R : ℤ)
    (h : ℕ) (u v : ℂ) (E : ℝ) (I : HarmonicInterval h)
    (hu : IsUnit (intervalDetuning α C y s t R h u v E I))
    (i j : IntervalHarmonicInterior I) (hpart : intervalPart h i ≠ intervalPart h j) :
    (intervalDetuning α C y s t R h u v E I)⁻¹ i j = 0 :=
  matrix_inverse_respects_partition hu (intervalPart h)
    (intervalDetuning_disconnected α C y s t R h u v E I) hpart

/-- The middle component is indexed in order by 1,…,h−1. -/
def intervalMiddle (h : ℕ) (I : HarmonicInterval h) (i : Fin (h-1)) : IntervalHarmonicInterior I :=
  ⟨1 + (i.val : ℤ), by
    have hi := i.isLt
    have hl := I.lower
    have hu := I.upper
    simp only [intervalHarmonicIndices, Finset.mem_filter, Finset.mem_Icc]
    omega⟩

private theorem intervalMiddle_injective (h : ℕ) (I : HarmonicInterval h) :
    Function.Injective (intervalMiddle h I) := by
  intro i j hij
  have he := congrArg Subtype.val hij
  apply Fin.ext
  change 1 + (i.val : ℤ) = 1 + (j.val : ℤ) at he
  omega

private theorem intervalMiddle_part (h : ℕ) (I : HarmonicInterval h) (i : Fin (h-1)) :
    intervalPart h (intervalMiddle h I i) = 1 := by
  have hi := i.isLt
  change (if 1 + (i.val : ℤ) < 0 then 0 else
    if 1 + (i.val : ℤ) < (h : ℤ) then 1 else 2) = 1
  split_ifs <;> omega

private theorem intervalMiddle_mem_range {h : ℕ} {I : HarmonicInterval h} (j : IntervalHarmonicInterior I)
    (hj : intervalPart h j = 1) : j ∈ Set.range (intervalMiddle h I) := by
  have hbounds : 1 ≤ j.val ∧ j.val < (h : ℤ) := by
    have hn := interval_not_endpoints j
    unfold intervalPart at hj
    split_ifs at hj <;> omega
  refine ⟨⟨(j.val - 1).toNat, by omega⟩, Subtype.ext ?_⟩
  change 1 + ((j.val - 1).toNat : ℤ) = j.val
  omega

theorem intervalMiddle_detuning (α C y s t : ℝ) (R : ℤ)
    (h : ℕ) (u v : ℂ) (E : ℝ) (I : HarmonicInterval h) :
    (intervalDetuning α C y s t R h u v E I).submatrix
      (intervalMiddle h I) (intervalMiddle h I) =
    interiorDetMatrix α C y s t R 1 h (h-1) u v E := by
  ext i j
  have heq : (intervalMiddle h I i = intervalMiddle h I j) ↔ i = j :=
    (intervalMiddle_injective h I).eq_iff
  simp only [Matrix.submatrix_apply, intervalDetuning, interiorDetMatrix,
    Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.of_apply, heq,
    finitePath_entry]
  rfl

private theorem matrix_restrict_mul {ι μ : Type*} [Fintype ι] [Fintype μ]
    (A B : Matrix ι ι ℂ) (f : μ → ι) (hf : Function.Injective f)
    (hz : ∀ i j, j ∉ Set.range f → A (f i) j = 0) :
    (A * B).submatrix f f = A.submatrix f f * B.submatrix f f := by
  classical
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  let g (k : ι) := A (f i) k * B k (f j)
  change ∑ k : ι, g k = ∑ k : μ, g (f k)
  calc
    _ = ∑ k ∈ Finset.univ.image f, g k := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro k _ hk
      exact (congrArg (fun z : ℂ => z * B k (f j))
        (hz i k (fun h => hk (Finset.mem_image.mpr (by simpa using h))))).trans (zero_mul _)
    _ = _ := Finset.sum_image hf.injOn

theorem intervalMiddle_inverse (α C y s t : ℝ) (R : ℤ)
    (h : ℕ) (u v : ℂ) (E : ℝ) (I : HarmonicInterval h)
    (hu : IsUnit (intervalDetuning α C y s t R h u v E I)) :
    ((intervalDetuning α C y s t R h u v E I)⁻¹).submatrix
      (intervalMiddle h I) (intervalMiddle h I) =
    (interiorDetMatrix α C y s t R 1 h (h-1) u v E)⁻¹ := by
  let A := intervalDetuning α C y s t R h u v E I
  let f := intervalMiddle h I
  have hM := intervalMiddle_detuning α C y s t R h u v E I
  change A.submatrix f f = _ at hM
  rw [← hM]
  symm
  apply Matrix.inv_eq_right_inv
  rw [← matrix_restrict_mul A A⁻¹ f (intervalMiddle_injective h I)]
  · rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)]
    ext i j
    simp [Matrix.one_apply, (intervalMiddle_injective h I).eq_iff, f]
  · intro i j hj
    apply intervalDetuning_disconnected α C y s t R h u v E I
    rw [intervalMiddle_part]
    exact fun he => hj (intervalMiddle_mem_range j he.symm)

private theorem harmonicEntry_zero_far (α C y s t : ℝ) (R : ℤ)
    (h : ℕ) (u v : ℂ) {i j : ℤ} (hne : i ≠ j)
    (hleft : i ≠ j+1) (hright : j ≠ i+1) :
    harmonicEntry α C y s t R h u v i j = 0 := by
  simp [harmonicEntry, hne, Ne.symm hleft, Ne.symm hright]

private theorem intervalEffectivePair_forward_expand (α C y s t : ℝ) (R : ℤ)
    (h : ℕ) (u v : ℂ) (E : ℝ) (I : HarmonicInterval h) :
    intervalEffectivePair α C y s t R h u v E I 1 0 =
      harmonicEntry α C y s t R h u v h 0 +
      ∑ j : IntervalHarmonicInterior I, ∑ i : IntervalHarmonicInterior I,
        harmonicEntry α C y s t R h u v h i.val *
        (intervalDetuning α C y s t R h u v E I)⁻¹ i j *
        harmonicEntry α C y s t R h u v j.val 0 := by
  simp [intervalEffectivePair, Matrix.mul_apply, Finset.sum_mul, intervalOut,
    intervalIn, resonantHarmonic]

/-- Adjacent resonances already couple directly, with no contribution
from the separated left and right components of the inverse. -/
theorem intervalEffectivePair_adjacent_forward (α C y s t : ℝ) (R : ℤ)
    (u v : ℂ) (E : ℝ) (I : HarmonicInterval 1) (hu : IsUnit (intervalDetuning α C y s t R 1 u v E I)) :
    intervalEffectivePair α C y s t R 1 u v E I 1 0 =
      (s : ℂ) * pathForward α y t R 1 u v 0 := by
  rw [intervalEffectivePair_forward_expand]
  have hh (i j : IntervalHarmonicInterior I) :
      harmonicEntry α C y s t R 1 u v 1 i.val *
        (intervalDetuning α C y s t R 1 u v E I)⁻¹ i j *
        harmonicEntry α C y s t R 1 u v j.val 0 = 0 := by
    have hi := interval_not_endpoints i
    have hj := interval_not_endpoints j
    by_cases hi₂ : i.val = 2
    · by_cases hj₁ : j.val = -1
      · have hp : intervalPart 1 i ≠ intervalPart 1 j := by
          norm_num [intervalPart, hi₂, hj₁]
        rw [intervalInverse_disconnected α C y s t R 1 u v E I hu i j hp, mul_zero, zero_mul]
      · rw [harmonicEntry_zero_far α C y s t R 1 u v (i := j.val) (j := 0)
          (by omega) (by omega) (by omega), mul_zero]
    · rw [harmonicEntry_zero_far α C y s t R 1 u v (i := 1) (j := i.val)
        (by omega) (by omega) (by omega), zero_mul, zero_mul]
  have hsum :
      (∑ j : IntervalHarmonicInterior I, ∑ i : IntervalHarmonicInterior I,
        harmonicEntry α C y s t R 1 u v 1 i.val *
        (intervalDetuning α C y s t R 1 u v E I)⁻¹ i j *
        harmonicEntry α C y s t R 1 u v j.val 0) = 0 :=
    Finset.sum_eq_zero (fun j _ => Finset.sum_eq_zero (fun i _ => hh i j))
  exact (congrArg (fun z : ℂ => harmonicEntry α C y s t R 1 u v 1 0 + z) hsum).trans
    (by norm_num [harmonicEntry])

/-- In the nonadjacent guard only the two inner neighbors of the
resonances can contribute. The exterior neighbors are in different blocks. -/
private theorem intervalEffectivePair_forward_reduce (α C y s t : ℝ) (R : ℤ) (n : ℕ)
    (u v : ℂ) (E : ℝ) (I : HarmonicInterval (n+2))
    (hu : IsUnit (intervalDetuning α C y s t R (n+2) u v E I)) :
    let h := n+2
    let a : Fin (h-1) := Fin.last n
    let b : Fin (h-1) := (0 : Fin (n+1))
    let i := intervalMiddle h I a
    let j := intervalMiddle h I b
    intervalEffectivePair α C y s t R h u v E I 1 0 =
      ((s : ℂ) * pathForward α y t R h u v (n+1 : ℕ)) *
        (intervalDetuning α C y s t R h u v E I)⁻¹ i j *
        ((s : ℂ) * pathForward α y t R h u v 0) := by
  let h := n+2
  let i₀ := intervalMiddle h I (Fin.last n)
  let j₀ := intervalMiddle h I (0 : Fin (n+1))
  let A := intervalDetuning α C y s t R h u v E I
  let out (i : IntervalHarmonicInterior I) := harmonicEntry α C y s t R h u v h i.val
  let inn (j : IntervalHarmonicInterior I) := harmonicEntry α C y s t R h u v j.val 0
  have hi₀ : i₀.val = (n : ℤ)+1 := by simp [i₀, intervalMiddle, add_comm]
  have hj₀ : j₀.val = 1 := by simp [j₀, intervalMiddle]
  have hh (i j : IntervalHarmonicInterior I) (hij : i ≠ i₀ ∨ j ≠ j₀) :
      out i * A⁻¹ i j * inn j = 0 := by
    have hi := interval_not_endpoints i
    have hj := interval_not_endpoints j
    by_cases hl : i.val = (h : ℤ)-1 ∨ i.val = (h : ℤ)+1
    · by_cases hr : j.val = 1 ∨ j.val = -1
      · have hp : intervalPart h i ≠ intervalPart h j := by
          rcases hl with hl | hl <;> rcases hr with hr | hr
          · exfalso
            have he₁ : i = i₀ := Subtype.ext (by rw [hi₀,hl]; dsimp [h]; omega)
            have he₂ : j = j₀ := Subtype.ext (hr.trans hj₀.symm)
            exact hij.elim (fun hn => hn he₁) (fun hn => hn he₂)
          all_goals
            unfold intervalPart
            split_ifs <;> dsimp [h] at * <;> omega
        rw [intervalInverse_disconnected α C y s t R h u v E I hu i j hp, mul_zero, zero_mul]
      · have hn : inn j = 0 :=
          harmonicEntry_zero_far α C y s t R h u v (by omega) (by omega) (by omega)
        rw [hn,mul_zero]
    · have hn : out i = 0 :=
        harmonicEntry_zero_far α C y s t R h u v (by omega) (by omega) (by omega)
      rw [hn,zero_mul,zero_mul]
  change intervalEffectivePair α C y s t R h u v E I 1 0 = _
  rw [intervalEffectivePair_forward_expand,
    harmonicEntry_zero_far α C y s t R h u v (i := h) (j := 0)
      (by dsimp [h]; omega) (by dsimp [h]; omega) (by dsimp [h]; omega), zero_add]
  change ∑ j, ∑ i, out i * A⁻¹ i j * inn j = _
  rw [Finset.sum_eq_single j₀, Finset.sum_eq_single i₀]
  · have ho : out i₀ = (s : ℂ) * pathForward α y t R h u v (n+1 : ℕ) := by
      unfold out
      rw [hi₀]
      simp [harmonicEntry, h, show (n : ℤ) + 2 ≠ (n : ℤ) + 1 by omega, add_assoc]
    have hin : inn j₀ = (s : ℂ) * pathForward α y t R h u v 0 := by
      simp [inn, hj₀,harmonicEntry]
    rw [ho,hin]
  · intro i _ hi
    exact hh i j₀ (Or.inl hi)
  · simp
  · intro j _ hj
    exact Finset.sum_eq_zero (fun i _ => hh i j (Or.inr hj))
  · simp

/-- The guarded Schur entry is the quotient of the intermediate-path cofactor by the
determinant of the intermediate segment (Lemma 3.1, Step 2). -/
theorem intervalEffectivePair_schur_forward (α C y s t : ℝ) (R : ℤ)
    (n : ℕ) (u v : ℂ) (E : ℝ) (I : HarmonicInterval (n+2))
    (hu : IsUnit (intervalDetuning α C y s t R (n+2) u v E I)) :
    let h := n+2
    let A := interiorDetMatrix α C y s t R 1 h (n+1) u v E
    let L := pathForward α y t R h u v
    intervalEffectivePair α C y s t R h u v E I 1 0 =
      ((s : ℂ)^h * (L 0 * ∏ i : Fin n, L (1+(i.val : ℤ))) * L (n+1 : ℕ)) / A.det := by
  dsimp only
  have hred := intervalEffectivePair_forward_reduce α C y s t R n u v E I hu
  dsimp only at hred
  have hmid := intervalMiddle_inverse α C y s t R (n+2) u v E I hu
  have he := congrArg (fun M : Matrix (Fin (n+1)) (Fin (n+1)) ℂ =>
    M (Fin.last n) 0) hmid
  rw [Matrix.submatrix_apply] at he
  rw [hred]
  let L := pathForward α y t R (n+2) u v
  have hrepl := congrArg (fun z : ℂ => ((s : ℂ)*L (n+1 : ℕ))*z*((s : ℂ)*L 0)) he
  refine hrepl.trans ?_
  have hp := finitePath_schur_forward α C y s t R n u v E
  dsimp only at hp
  simp only [single_dotProduct, Matrix.mulVec, dotProduct_single] at hp
  rw [mul_assoc]
  exact hp

/-- The displayed middle-path cofactor, in its quotient form. -/
theorem intervalEffectivePair_forward_quotient (α C y s t : ℝ) (R : ℤ)
    (h : ℕ) (hh : 0 < h) (u v : ℂ) (E : ℝ) (I : HarmonicInterval h)
    (hu : IsUnit (intervalDetuning α C y s t R h u v E I)) :
    intervalEffectivePair α C y s t R h u v E I 1 0 =
      ((s : ℂ)^h * ∏ j : Fin h, pathForward α y t R h u v (j.val : ℤ)) /
        (interiorDetMatrix α C y s t R 1 h (h-1) u v (E : ℂ)).det := by
  obtain ⟨k, rfl⟩ : ∃ k, h = k+1 := ⟨h-1, by omega⟩
  cases k with
  | zero =>
    rw [intervalEffectivePair_adjacent_forward α C y s t R u v E I hu]
    simp [Matrix.det_fin_zero]
  | succ k =>
    rw [intervalEffectivePair_schur_forward α C y s t R k u v E I hu]
    rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc]
    simp only [Fin.val_zero, Nat.cast_zero, Fin.val_succ, Fin.val_castSucc,
      Fin.val_last, Nat.cast_add, Nat.cast_one]
    simp only [mul_div_assoc, mul_assoc]
    simp only [add_comm (1 : ℤ)]
    rfl

/-- The interval of harmonic indices forming the guard of Proposition 3.3. -/
def openingInterval (h : ℕ) : HarmonicInterval h :=
  ⟨-(h : ℤ)-1, 2*(h : ℤ)+1, by omega, by omega⟩

theorem intervalEffectivePair_openingInterval (α C y s t : ℝ) (R : ℤ)
    (h : ℕ) (u v : ℂ) (E : ℝ) :
    intervalEffectivePair α C y s t R h u v E (openingInterval h) =
      effectivePair α C y s t R h u v E := rfl

theorem intervalDetuning_unit_at_crossing (α : ℝ) (hα : Irrational α)
    (C y : ℝ) (hC : C ≠ 0) (R : ℤ) (h : ℕ) (u v : ℂ) (I : HarmonicInterval h) :
    IsUnit (intervalDetuning α C y 0 0 R h u v
      (rowFreeEnergy (Real.pi*α) R h C 0) I) := by
  have hdiag :
      intervalDetuning α C y 0 0 R h u v (rowFreeEnergy (Real.pi*α) R h C 0) I =
      Matrix.diagonal (fun j : IntervalHarmonicInterior I =>
        ((rowFreeEnergy (Real.pi*α) R h C 0 -
          rowFreeEnergy (Real.pi*α) R h C j.val : ℝ) : ℂ)) := by
    ext i j
    by_cases he : i = j
    · subst i
      simp [intervalDetuning, harmonicEntry_at_zero, pathMomentum,
        rowFreeEnergy, Matrix.scalar_apply]
    · simp [intervalDetuning, harmonicEntry_at_zero, Matrix.scalar_apply, he]
  rw [hdiag, Matrix.isUnit_diagonal, Pi.isUnit_iff]
  intro j
  apply isUnit_iff_ne_zero.mpr
  have hj := interval_not_endpoints j
  exact_mod_cast sub_ne_zero.mpr (fun he =>
    ((rowFreeEnergy_eq_at_resonance_iff α hα R h C hC j.val).mp he.symm).elim hj.1 hj.2)

theorem intervalDetuning_analyticAt (α C y : ℝ) (R : ℤ) (h : ℕ)
    (u v : ℂ) (I : HarmonicInterval h) (i j : IntervalHarmonicInterior I)
    (p : CrossingVariables) :
    AnalyticAt ℝ (fun q : CrossingVariables =>
      intervalDetuning α C y q.1 q.2.2 R h u v q.2.1 I i j) p := by
  have he : AnalyticAt ℝ (fun q : CrossingVariables => (q.2.1 : ℂ)) p :=
    ((Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).analyticAt p
  simp only [intervalDetuning, Matrix.sub_apply, Matrix.of_apply, Matrix.scalar_apply]
  apply AnalyticAt.sub _ (harmonicEntry_analyticAt α C y R h u v i.val j.val p)
  by_cases hEq : i = j
  · simpa only [hEq, Matrix.diagonal_apply_eq] using he
  · simpa only [Matrix.diagonal_apply_ne _ hEq] using
      (analyticAt_const : AnalyticAt ℝ (fun _ : CrossingVariables => (0 : ℂ)) p)

/-- For every chosen interval all eliminated detunings are nonzero at the
free crossing, and its finite inverse remains available in a neighborhood. -/
theorem intervalDetuning_eventually_unit (α : ℝ) (hα : Irrational α)
    (C y : ℝ) (hC : C ≠ 0) (R : ℤ) (h : ℕ) (u v : ℂ) (I : HarmonicInterval h) :
    ∀ᶠ q : CrossingVariables in 𝓝 (0,(rowFreeEnergy (Real.pi*α) R h C 0,0)),
      IsUnit (intervalDetuning α C y q.1 q.2.2 R h u v q.2.1 I) := by
  let p : CrossingVariables := (0,(rowFreeEnergy (Real.pi*α) R h C 0,0))
  let A (q : CrossingVariables) := intervalDetuning α C y q.1 q.2.2 R h u v q.2.1 I
  have hA := analytic_det_entries A p
    (fun a b => intervalDetuning_analyticAt α C y R h u v I a b p)
  have hU := intervalDetuning_unit_at_crossing α hα C y hC R h u v I
  have hne : (A p).det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hU)
  filter_upwards [hA.continuousAt.eventually_ne hne] with q hq
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hq)

end ExtendedHarper
