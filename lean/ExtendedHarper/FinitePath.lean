import ExtendedHarper.EndpointSchur
import ExtendedHarper.ReflectedBond
import ExtendedHarper.HarmonicSchur

/-! Finite tridiagonal sections of the rephased southeast Jacobi operator `J^♯` (Lemma
3.1, Step 1). The diagonal keeps the complex constant bond `C_s`. -/

noncomputable section
namespace ExtendedHarper
open scoped BigOperators Matrix ComplexConjugate

def pathMomentum (α : ℝ) (R : ℤ) (h : ℕ) (t : ℝ) (j : ℤ) : ℝ :=
  harmonicMomentum (Real.pi*α) R h j + t

def pathDiagonal (α C s t : ℝ) (R : ℤ) (h : ℕ) (u v : ℂ) (j : ℤ) : ℂ :=
  let q := Reflection.phase (pathMomentum α R h t j)
  reflectedConstant C s u v * q + conj (reflectedConstant C s u v * q)

def pathForward (α y t : ℝ) (R : ℤ) (h : ℕ) (u v : ℂ) (j : ℤ) : ℂ :=
  Reflection.markFactor u v y (pathMomentum α R h t j + Real.pi*α)

def finitePath (α C y s t : ℝ) (R start : ℤ) (h N : ℕ) (u v : ℂ) :
    Matrix (Fin N) (Fin N) ℂ := fun i j =>
  if i = j then pathDiagonal α C s t R h u v (start + (j.val : ℤ))
  else if j.val+1 = i.val then (s : ℂ) * pathForward α y t R h u v (start + (j.val : ℤ))
  else if i.val+1 = j.val then conj ((s : ℂ) * pathForward α y t R h u v (start + (i.val : ℤ)))
  else 0

def interiorDetMatrix (α C y s t : ℝ) (R start : ℤ) (h N : ℕ) (u v : ℂ) (E : ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.scalar _ E - finitePath α C y s t R start h N u v

theorem interiorDetMatrix_far (α C y s t : ℝ) (R start : ℤ) (h N : ℕ)
    (u v E : ℂ) (i j : Fin N) (hij : j.val+1 < i.val) :
    interiorDetMatrix α C y s t R start h N u v E i j = 0 := by
  have hne : i ≠ j := fun he => by subst i; omega
  have hf : j.val+1 ≠ i.val := by omega
  have hb : i.val+1 ≠ j.val := by omega
  simp [interiorDetMatrix, finitePath, Matrix.scalar_apply, hne, hf, hb]

theorem interiorDetMatrix_forward (α C y s t : ℝ) (R start : ℤ) (h n : ℕ)
    (u v E : ℂ) (i : Fin n) :
    interiorDetMatrix α C y s t R start h (n+1) u v E i.succ i.castSucc =
      -(s : ℂ) * pathForward α y t R h u v (start + (i.val : ℤ)) := by
  have hne : i.succ ≠ i.castSucc := by
    intro he
    have hh := congrArg Fin.val he
    simp at hh
  simp [interiorDetMatrix, finitePath, Matrix.scalar_apply, hne, neg_mul]

/-- In the nonadjacent case, the interior has `n+1` sites, with
`h = n+2`. All forward factors occur once in the end-to-end entry. -/
theorem finitePath_schur_forward (α C y s t : ℝ) (R : ℤ) (n : ℕ)
    (u v E : ℂ) :
    let h := n+2
    let A := interiorDetMatrix α C y s t R 1 h (n+1) u v E
    let L := pathForward α y t R h u v
    Pi.single (Fin.last n) ((s : ℂ)*L (n+1 : ℕ)) ⬝ᵥ
        (A⁻¹ *ᵥ Pi.single (0 : Fin (n+1)) ((s : ℂ)*L 0)) =
      ((s : ℂ)^h * (L 0 * ∏ i : Fin n, L (1+(i.val : ℤ))) * L (n+1 : ℕ)) / A.det := by
  dsimp only
  exact tridiagonal_schur_entry _ (s : ℂ) _ _ _
    (interiorDetMatrix_far α C y s t R 1 (n+2) (n+1) u v E)
    (interiorDetMatrix_forward α C y s t R 1 (n+2) n u v E)

theorem pathDiagonal_at_zero (α C : ℝ) (R : ℤ) (h : ℕ) (u v : ℂ) (j : ℤ) :
    pathDiagonal α C 0 0 R h u v j = (rowFreeEnergy (Real.pi*α) R h C j : ℂ) := by
  let p := harmonicMomentum (Real.pi*α) R h j
  have hr : (Reflection.phase p).re = Real.cos p := by
    unfold Reflection.phase
    rw [Complex.exp_ofReal_mul_I]
    simp [← Complex.ofReal_cos]
  simp only [pathDiagonal, pathMomentum, add_zero, reflectedConstant,
    Complex.ofReal_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, zero_div]
  rw [Complex.add_conj, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hr]
  push_cast [rowFreeEnergy]
  ring

theorem interiorDetMatrix_at_zero (α C y : ℝ) (R start : ℤ) (h N : ℕ)
    (u v E : ℂ) :
    interiorDetMatrix α C y 0 0 R start h N u v E = Matrix.diagonal
      (fun j : Fin N => E - (rowFreeEnergy (Real.pi*α) R h C (start + (j.val : ℤ)) : ℂ)) := by
  ext i j
  by_cases he : i = j
  · subst i
    simp [interiorDetMatrix, finitePath, Matrix.scalar_apply, pathDiagonal_at_zero]
  · simp [interiorDetMatrix, finitePath, Matrix.scalar_apply, he]

theorem interiorDetMatrix_free_isUnit (α : ℝ) (hα : Irrational α)
    (C y : ℝ) (hC : C ≠ 0) (R start : ℤ) (h N : ℕ) (u v : ℂ)
    (hidx : ∀ j : Fin N, start + (j.val : ℤ) ≠ 0 ∧ start + (j.val : ℤ) ≠ (h : ℤ)) :
    IsUnit (interiorDetMatrix α C y 0 0 R start h N u v
      (rowFreeEnergy (Real.pi*α) R h C 0 : ℂ)) := by
  rw [interiorDetMatrix_at_zero, Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal]
  apply isUnit_iff_ne_zero.mpr
  refine Finset.prod_ne_zero_iff.mpr (fun j _ => sub_ne_zero.mpr ?_)
  intro hc
  have he := Complex.ofReal_injective hc
  exact (rowFreeEnergy_eq_at_resonance_iff α hα R h C hC _).mp he.symm |>.elim
    (hidx j).1 (hidx j).2

end ExtendedHarper
