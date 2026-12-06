import ExtendedHarper.RestoringParameters

/-! Manuscript §2.2, line 166. The layer stack realises the restoring
powers by splitting equally up and down for each chain spacing crossed.
This proves the calculation on a layer Fourier character, not a new
spectral decomposition of the stacked operator. -/

noncomputable section
namespace ExtendedHarper

def stackLayerCharacter (κ : ℝ) (j : ℤ) : ℂ :=
  Complex.exp ((κ : ℂ) * (j : ℂ) * Complex.I)

private theorem stackLayerCharacter_add (κ : ℝ) (i j : ℤ) :
    stackLayerCharacter κ (i+j) = stackLayerCharacter κ i * stackLayerCharacter κ j := by
  unfold stackLayerCharacter
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

private theorem stackLayerCharacter_cos (κ : ℝ) :
    ((1/2 : ℂ) * (stackLayerCharacter κ 1 + stackLayerCharacter κ (-1))) =
      (Real.cos κ : ℂ) := by
  have he : (κ : ℂ) * (-1 : ℂ) * Complex.I = (-(κ : ℂ)) * Complex.I := by ring
  simp only [stackLayerCharacter,Int.cast_one,Int.cast_neg,mul_one,he]
  rw [Complex.exp_mul_I,Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg,Complex.ofReal_cos]
  ring

/-- A split sends half the amplitude to each neighbouring layer. -/
def restoringLayerSplit (F : ℤ → Plane) (j : ℤ) : Plane :=
  (1/2 : ℂ) • (F (j+1) + F (j-1))

/-- Iterate once for every free-chain spacing crossed by the hop. -/
def restoringLayerSplits : ℕ → (ℤ → Plane) → (ℤ → Plane)
  | 0, F => F
  | k+1, F => restoringLayerSplit (restoringLayerSplits k F)

theorem restoringLayerSplits_character (κ : ℝ) (k : ℕ) (f : Plane) (j : ℤ) :
    restoringLayerSplits k (fun i => stackLayerCharacter κ i • f) j =
      (stackLayerCharacter κ j * ((Real.cos κ : ℝ) : ℂ)^k) • f := by
  induction k generalizing j with
  | zero => simp [restoringLayerSplits]
  | succ k ih =>
    rw [restoringLayerSplits,restoringLayerSplit,ih,ih,sub_eq_add_neg,
      stackLayerCharacter_add, stackLayerCharacter_add,
      ← add_smul,smul_smul,pow_succ]
    congr 1
    calc
      _ = (stackLayerCharacter κ j * ((Real.cos κ : ℝ) : ℂ)^k) *
          ((1/2 : ℂ) * (stackLayerCharacter κ 1 + stackLayerCharacter κ (-1))) := by ring
      _ = _ := by rw [stackLayerCharacter_cos,mul_assoc]

/-- The number of independent-chain spacings changed by a planar hop. -/
def restoringChainSpacings (v : Site) : ℕ := (v.1+v.2).natAbs

/-- Apply the four planar bonds, retaining their original phases and
splitting the translated input once per chain spacing. -/
def restoringLayerStackApply (α C D x y : ℝ) (F : ℤ → Plane) (j : ℤ) : Plane :=
  pairedHop α x (1,0) (restoringLayerSplits (restoringChainSpacings (1,0)) F j) +
  pairedHop α y (0,1) (restoringLayerSplits (restoringChainSpacings (0,1)) F j) +
  pairedHop α C (1,-1) (restoringLayerSplits (restoringChainSpacings (1,-1)) F j) +
  pairedHop α D (1,1) (restoringLayerSplits (restoringChainSpacings (1,1)) F j)

theorem restoringLayerStack_character (α C D x y κ : ℝ) (f : Plane) (j : ℤ) :
    restoringLayerStackApply α C D x y (fun i => stackLayerCharacter κ i • f) j =
      stackLayerCharacter κ j • (hamiltonian α (restoringHops C D x y (Real.cos κ)) f) := by
  simp only [restoringLayerStackApply,restoringLayerSplits_character,
    show restoringChainSpacings (1,0) = 1 by decide,
    show restoringChainSpacings (0,1) = 1 by decide,
    show restoringChainSpacings (1,-1) = 0 by decide,
    show restoringChainSpacings (1,1) = 2 by decide,
    map_smul,hamiltonian,restoringHops,pairedHop,add_apply,smul_apply,
    Complex.ofReal_mul,Complex.ofReal_pow,smul_smul,smul_add,pow_zero,pow_one,mul_one]
  congr 3 <;> ring_nf

#print axioms restoringLayerStack_character
end ExtendedHarper
