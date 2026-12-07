import ExtendedHarper.RestoringParameters

/-! The layer stack of §2.2. It realises the restoring powers by splitting equally up
and down for each chain spacing crossed. The bounded stacked Hamiltonian has this layer
action on `ℓ²`; the character calculation identifies its symbol. -/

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

/-- Apply the four planar bonds with their phases, splitting the translated input once
per chain spacing. -/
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

/-- A physical layered lattice: the second coordinate is the layer index. -/
abbrev RestoringStackSite := Site × ℤ
abbrev RestoringStack := lp (fun _ : RestoringStackSite => ℂ) 2
abbrev RestoringStackOperator := RestoringStack →L[ℂ] RestoringStack

private def stackTranslate (v : Site) (k : ℤ) : RestoringStackSite ≃ RestoringStackSite where
  toFun p := p + (v,k)
  invFun p := p - (v,k)
  left_inv p := add_sub_cancel_right p _
  right_inv p := sub_add_cancel p _

private theorem stackSquareExponent : (2 : ENNReal).toReal = 2 := by norm_num

private def stackHopLinear (α : ℝ) (v : Site) (k : ℤ) : RestoringStack →ₗ[ℂ] RestoringStack where
  toFun f := ⟨fun p => straightPhase α v p.1 * f (stackTranslate v k p), by
    have hp : 0 < (2 : ENNReal).toReal := by rw [stackSquareExponent]; norm_num
    apply (memℓp_gen_iff hp).2
    simpa only [norm_mul, norm_straightPhase, one_mul, Function.comp_def] using
      (stackTranslate v k).summable_iff.mpr ((memℓp_gen_iff hp).1 (lp.memℓp f))⟩
  map_add' f g := by
    ext p
    exact mul_add _ _ _
  map_smul' z f := by
    ext p
    change straightPhase α v p.1 * (z * f (stackTranslate v k p)) =
      z * (straightPhase α v p.1 * f (stackTranslate v k p))
    ring

private theorem stackHopLinear_norm (α : ℝ) (v : Site) (k : ℤ) (f : RestoringStack) :
    ‖stackHopLinear α v k f‖ = ‖f‖ := by
  have hp : 0 < (2 : ENNReal).toReal := by rw [stackSquareExponent]; norm_num
  have h : ‖stackHopLinear α v k f‖ ^ (2 : ENNReal).toReal =
      ‖f‖ ^ (2 : ENNReal).toReal := by
    rw [lp.norm_rpow_eq_tsum hp, lp.norm_rpow_eq_tsum hp]
    change (∑' p, ‖straightPhase α v p.1 * f (stackTranslate v k p)‖ ^
      (2 : ENNReal).toReal) = _
    simp only [norm_mul, norm_straightPhase, one_mul]
    exact (stackTranslate v k).tsum_eq (fun p => ‖f p‖ ^ (2 : ENNReal).toReal)
  rw [stackSquareExponent, Real.rpow_two, Real.rpow_two] at h
  simpa only [abs_norm] using (sq_eq_sq_iff_abs_eq_abs _ _).mp h

/-- The planar magnetic hop lifted by an integer number of layers. -/
def restoringStackHop (α : ℝ) (v : Site) (k : ℤ) : RestoringStackOperator :=
  (stackHopLinear α v k).mkContinuous 1 (by intro f; rw [stackHopLinear_norm, one_mul])

@[simp] theorem restoringStackHop_apply (α : ℝ) (v : Site) (k : ℤ)
    (f : RestoringStack) (p : Site) (j : ℤ) :
    restoringStackHop α v k f (p,j) = straightPhase α v p * f (p+v,j+k) := rfl

private theorem stackPhase_inverse (α : ℝ) (v p : Site) :
    straightPhase α v p * straightPhase α (-v) (p+v) = 1 := by
  have h : determinant (p+v) (-v) = -determinant p v := by
    simp only [determinant, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg]
    ring
  unfold straightPhase
  rw [← Complex.exp_add, h, Int.cast_neg]
  rw [show (Real.pi : ℂ) * (α : ℂ) * (determinant p v : ℂ) * Complex.I +
      (Real.pi : ℂ) * (α : ℂ) * -(determinant p v : ℂ) * Complex.I = 0 by ring,
    Complex.exp_zero]

theorem restoringStackHop_adjoint (α : ℝ) (v : Site) (k : ℤ) :
    star (restoringStackHop α v k) = restoringStackHop α (-v) (-k) := by
  let A := restoringStackHop α v k
  let B := restoringStackHop α (-v) (-k)
  have hAB : A * B = 1 := by
    ext f ⟨p,j⟩
    change A (B f) (p,j) = f (p,j)
    simp only [A, B, restoringStackHop_apply, add_neg_cancel_right, ← mul_assoc,
      stackPhase_inverse, one_mul]
  have hA : star A * A = 1 :=
    (ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).1
      (by intro f; exact stackHopLinear_norm α v k f)
  change star A = B
  calc
    star A = star A * (A * B) := by rw [hAB, mul_one]
    _ = B := by rw [← mul_assoc, hA, one_mul]

private theorem stackStar_add (A B : RestoringStackOperator) :
    star (A+B) = star A + star B := by
  simp only [ContinuousLinearMap.star_eq_adjoint, map_add]

private def stackSplitHop (α : ℝ) (v : Site) (k : ℤ) : RestoringStackOperator :=
  (1/2 : ℂ) • (restoringStackHop α v k + restoringStackHop α v (-k))

private def stackPair (t : ℝ) (A : RestoringStackOperator) : RestoringStackOperator :=
  (t : ℂ) • (A + star A)

private theorem stackPair_selfAdjoint (t : ℝ) (A : RestoringStackOperator) :
    IsSelfAdjoint (stackPair t A) :=
  (show IsSelfAdjoint (t : ℂ) by simp [isSelfAdjoint_iff]).smul (IsSelfAdjoint.add_star_self A)

/-- The stack preserves the planar phases. The two-spacing hop is split
twice, giving weights 1/4, 1/2, 1/4 at layer offsets 2, 0, -2. -/
def restoringStackHamiltonian (α C D x y : ℝ) : RestoringStackOperator :=
  stackPair x (stackSplitHop α (1,0) 1) +
  stackPair y (stackSplitHop α (0,1) 1) +
  stackPair C (restoringStackHop α (1,-1) 0) +
  stackPair D ((1/2 : ℂ) • (stackSplitHop α (1,1) 2 + restoringStackHop α (1,1) 0))

theorem restoringStackHamiltonian_selfAdjoint (α C D x y : ℝ) :
    IsSelfAdjoint (restoringStackHamiltonian α C D x y) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  simp only [restoringStackHamiltonian, map_add,
    ContinuousLinearMap.isSelfAdjoint_iff'.mp (stackPair_selfAdjoint x _),
    ContinuousLinearMap.isSelfAdjoint_iff'.mp (stackPair_selfAdjoint y _),
    ContinuousLinearMap.isSelfAdjoint_iff'.mp (stackPair_selfAdjoint C _),
    ContinuousLinearMap.isSelfAdjoint_iff'.mp (stackPair_selfAdjoint D _)]

/-- Restrict a square-summable stacked state to a fixed layer. -/
def restoringStackSlice (f : RestoringStack) (j : ℤ) : Plane :=
  ⟨fun p => f (p,j), by
    have hp : 0 < (2 : ENNReal).toReal := by rw [stackSquareExponent]; norm_num
    apply (memℓp_gen_iff hp).2
    exact ((memℓp_gen_iff hp).1 (lp.memℓp f)).comp_injective
      (fun _ _ h => congrArg Prod.fst h)⟩

@[simp] theorem restoringStackSlice_apply (f : RestoringStack) (j : ℤ) (p : Site) :
    restoringStackSlice f j p = f (p,j) := rfl

/-- On square-summable lattice states, the bounded stack acts by the
same layer rule used in the character calculation. -/
theorem restoringStackHamiltonian_slice (α C D x y : ℝ) (f : RestoringStack) (j : ℤ) :
    restoringStackSlice (restoringStackHamiltonian α C D x y f) j =
      restoringLayerStackApply α C D x y (restoringStackSlice f) j := by
  ext p
  simp only [restoringStackHamiltonian, stackPair, restoringStackHop_adjoint,
    star_smul, stackStar_add, Complex.star_def, map_div₀, map_one, map_ofNat, neg_zero,
    stackSplitHop, restoringStackSlice_apply,
    restoringLayerStackApply, restoringLayerSplits, restoringLayerSplit,
    show restoringChainSpacings (1,0) = 1 by decide,
    show restoringChainSpacings (0,1) = 1 by decide,
    show restoringChainSpacings (1,-1) = 0 by decide,
    show restoringChainSpacings (1,1) = 2 by decide,
    pairedHop, magneticHop_adjoint, add_apply, smul_apply,
    lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, restoringStackHop_apply,
    magneticHop_apply, sub_eq_add_neg, add_zero,
    show (1 : ℤ) + 1 = 2 by decide, show (-1 : ℤ) + -1 = -2 by decide, add_assoc]
  ring_nf

end ExtendedHarper
