import ExtendedHarper.JacobiPeriodicGrowth

/-! The Floquet matrix of a real periodic Jacobi row, also for a
nonzero complex wrap. Boundary shifts use the same cell coordinates
as the rational magnetic blocks. -/

noncomputable section
namespace ExtendedHarper
open scoped Matrix

def twistedSequence (q : ℕ) (hq : 0 < q) (w : ℂ) (f : Fin q → ℂ) (j : ℤ) : ℂ :=
  w^longitudinalCell q j * f (blockIndex q hq j)

theorem longitudinalCell_cast {q : ℕ} (_hq : 0 < q) (j : Fin q) :
    longitudinalCell q (j.val : ℤ) = 0 := by
  apply Int.ediv_eq_zero_of_lt (by positivity)
  exact_mod_cast j.isLt

theorem twistedSequence_cast {q : ℕ} (hq : 0 < q) (w : ℂ) (f : Fin q → ℂ) (j : Fin q) :
    twistedSequence q hq w f (j.val : ℤ) = f j := by
  rw [twistedSequence,longitudinalCell_cast hq,blockIndex_cast,zpow_zero,one_mul]

def firstCellSite (q : ℕ) (hq : 0 < q) : Fin q := ⟨0,hq⟩
def lastCellSite (q : ℕ) (hq : 0 < q) : Fin q := ⟨q-1,by omega⟩

theorem twistedSequence_q {q : ℕ} (hq : 0 < q) (w : ℂ) (f : Fin q → ℂ) :
    twistedSequence q hq w f (q : ℤ) = w * f (firstCellSite q hq) := by
  have he : (q : ℤ) = ((firstCellSite q hq).val : ℤ)+1*(q : ℤ) := by simp [firstCellSite]
  conv_lhs => rw [he]
  rw [twistedSequence,longitudinalCell_add_period q hq,longitudinalCell_cast hq,
    blockIndex_add_period,blockIndex_cast,zero_add,zpow_one]

theorem twistedSequence_neg_one {q : ℕ} (hq : 0 < q) (w : ℂ) (f : Fin q → ℂ) :
    twistedSequence q hq w f (-1 : ℤ) = w⁻¹ * f (lastCellSite q hq) := by
  have he : (-1 : ℤ) = ((lastCellSite q hq).val : ℤ)+(-1)*(q : ℤ) := by
    unfold lastCellSite
    dsimp
    omega
  conv_lhs => rw [he]
  rw [twistedSequence,longitudinalCell_add_period q hq,longitudinalCell_cast hq,
    blockIndex_add_period,blockIndex_cast,zero_add,zpow_neg_one]

def twistedCellShift (q : ℕ) (hq : 0 < q) (w : ℂ) (u : ℤ) : Matrix (Fin q) (Fin q) ℂ :=
  fun j k => if blockIndex q hq ((j.val : ℤ)+u) = k then
    w^longitudinalCell q ((j.val : ℤ)+u) else 0

theorem twistedCellShift_apply (q : ℕ) (hq : 0 < q) (w : ℂ) (u : ℤ) (f : Fin q → ℂ) (j : Fin q) :
    (twistedCellShift q hq w u *ᵥ f) j = twistedSequence q hq w f ((j.val : ℤ)+u) := by
  rw [twistedSequence]
  simp only [twistedCellShift,Matrix.mulVec,dotProduct,ite_mul,zero_mul]
  rw [Finset.sum_eq_single_of_mem (blockIndex q hq ((j.val : ℤ)+u)) (Finset.mem_univ _)]
  · simp
  · intro k _ hk
    simp [Ne.symm hk]

def realJacobiTwist (q : ℕ) (hq : 0 < q) (r V : ℤ → ℝ) (w : ℂ) : Matrix (Fin q) (Fin q) ℂ :=
  Matrix.diagonal (fun j => (V (j.val : ℤ) : ℂ)) +
    Matrix.diagonal (fun j => (r (j.val : ℤ) : ℂ))*twistedCellShift q hq w 1 +
    Matrix.diagonal (fun j => (r ((j.val : ℤ)-1) : ℂ))*twistedCellShift q hq w (-1)

theorem realJacobiTwist_apply (q : ℕ) (hq : 0 < q) (r V : ℤ → ℝ) (w : ℂ)
    (f : Fin q → ℂ) (j : Fin q) :
    (realJacobiTwist q hq r V w *ᵥ f) j =
      (V (j.val : ℤ) : ℂ)*f j +
      (r (j.val : ℤ) : ℂ)*twistedSequence q hq w f ((j.val : ℤ)+1) +
      (r ((j.val : ℤ)-1) : ℂ)*twistedSequence q hq w f ((j.val : ℤ)-1) := by
  simp only [realJacobiTwist,Matrix.add_mulVec,Pi.add_apply,← Matrix.mulVec_mulVec,
    Matrix.mulVec_diagonal,twistedCellShift_apply,sub_eq_add_neg]

/-- The canonical weighted pair (u_j,r_{j-1}u_{j-1}) is advanced by
the undivided transfer divided by the current bond r_j. -/
def weightedJacobiStep (r V : ℤ → ℝ) (z : ℂ) (j : ℤ) : TransferMatrix :=
  !![(z-(V j : ℂ))/(r j : ℂ),-(r j : ℂ)⁻¹; (r j : ℂ),0]

theorem weightedJacobiStep_det (r V : ℤ → ℝ) (z : ℂ) (j : ℤ) (hr : r j ≠ 0) :
    (weightedJacobiStep r V z j).det = 1 := by
  simp [weightedJacobiStep,Matrix.det_fin_two,show (r j : ℂ) ≠ 0 by exact_mod_cast hr]

def weightedJacobiPeriod (r V : ℤ → ℝ) (z : ℂ) : ℕ → TransferMatrix
  | 0 => 1
  | n+1 => weightedJacobiStep r V z (n : ℤ) * weightedJacobiPeriod r V z n

theorem weightedJacobiPeriod_det (r V : ℤ → ℝ) (z : ℂ) (hr : ∀ j, r j ≠ 0) (n : ℕ) :
    (weightedJacobiPeriod r V z n).det = 1 := by
  induction n with
  | zero => simp [weightedJacobiPeriod]
  | succ n ih =>
    rw [weightedJacobiPeriod,Matrix.det_mul,weightedJacobiStep_det _ _ _ _ (hr _),ih,mul_one]

private def weightedState (r V : ℤ → ℝ) (z : ℂ) (v : Fin 2 → ℂ) (n : ℕ) : Fin 2 → ℂ :=
  weightedJacobiPeriod r V z n *ᵥ v

private theorem weightedState_zero (r V : ℤ → ℝ) (z : ℂ) (v : Fin 2 → ℂ) :
    weightedState r V z v 0 = v := by simp [weightedState,weightedJacobiPeriod]

private theorem weightedState_succ_first (r V : ℤ → ℝ) (z : ℂ) (v : Fin 2 → ℂ) (n : ℕ)
    (hr : r (n : ℤ) ≠ 0) :
    (r (n : ℤ) : ℂ)*weightedState r V z v (n+1) 0 +
      (V (n : ℤ) : ℂ)*weightedState r V z v n 0+weightedState r V z v n 1 =
      z*weightedState r V z v n 0 := by
  have hh : weightedState r V z v (n+1) = weightedJacobiStep r V z (n : ℤ) *ᵥ weightedState r V z v n := by
    rw [weightedState,weightedJacobiPeriod,← Matrix.mulVec_mulVec]
    rfl
  rw [hh]
  simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  change (r (n : ℤ) : ℂ)*(((z-(V (n : ℤ) : ℂ))/(r (n : ℤ) : ℂ))*weightedState r V z v n 0+
    (-(r (n : ℤ) : ℂ)⁻¹)*weightedState r V z v n 1) +
      (V (n : ℤ) : ℂ)*weightedState r V z v n 0+weightedState r V z v n 1 =
      z*weightedState r V z v n 0
  have hr' : (r (n : ℤ) : ℂ) ≠ 0 := by exact_mod_cast hr
  field_simp
  ring

private theorem weightedState_succ_second (r V : ℤ → ℝ) (z : ℂ) (v : Fin 2 → ℂ) (n : ℕ) :
    weightedState r V z v (n+1) 1 = (r (n : ℤ) : ℂ)*weightedState r V z v n 0 := by
  have hh : weightedState r V z v (n+1) = weightedJacobiStep r V z (n : ℤ) *ᵥ weightedState r V z v n := by
    rw [weightedState,weightedJacobiPeriod,← Matrix.mulVec_mulVec]
    rfl
  rw [hh]
  simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  change (r (n : ℤ) : ℂ)*weightedState r V z v n 0 + 0*weightedState r V z v n 1 = _
  simp

/-- A period-matrix eigenwrap is a zero of the finite quasi-periodic
Jacobi determinant. No positive-dimensional cell assumption beyond
q > 0 is used, so the one- and two-site periods are included. -/
theorem realJacobiTwist_det_zero_of_eigenwrap (q : ℕ) (hq : 0 < q) (r V : ℤ → ℝ) (z w : ℂ)
    (hr : ∀ j, r j ≠ 0) (hper : r ((q : ℤ)-1) = r (-1))
    (hw : w ≠ 0) (v : Fin 2 → ℂ) (hv : v ≠ 0)
    (he : weightedJacobiPeriod r V z q *ᵥ v = w • v) :
    (((z : ℂ) • 1-realJacobiTwist q hq r V w)).det = 0 := by
  let f (j : Fin q) := weightedState r V z v j.val 0
  have fst_end : weightedState r V z v q 0 = w * v 0 :=
    congrFun he 0
  have snd_end : weightedState r V z v q 1 = w * v 1 :=
    congrFun he 1
  have f0 : f (firstCellSite q hq) = v 0 := by
    unfold f firstCellSite
    rw [weightedState_zero]
  have flast : (r (-1) : ℂ)*f (lastCellSite q hq) = w*v 1 := by
    have hh := weightedState_succ_second r V z v (q-1)
    have hh' : q-1+1 = q := by omega
    rw [hh',snd_end] at hh
    change (r (-1) : ℂ)*weightedState r V z v (q-1) 0 = _
    rw [← hper,show ((q : ℤ)-1) = ((q-1 : ℕ) : ℤ) by omega]
    exact hh.symm
  have hfwd (j : Fin q) :
      twistedSequence q hq w f ((j.val : ℤ)+1) = weightedState r V z v (j.val+1) 0 := by
    by_cases hj : j.val+1 < q
    · have ht := twistedSequence_cast hq w f (⟨j.val+1,hj⟩ : Fin q)
      simpa [f] using ht
    · have he : j.val+1 = q := by omega
      rw [show ((j.val : ℤ)+1) = (q : ℤ) by exact_mod_cast he,he,twistedSequence_q hq,f0,fst_end]
  have hbwd (j : Fin q) :
      (r ((j.val : ℤ)-1) : ℂ)*twistedSequence q hq w f ((j.val : ℤ)-1) =
        weightedState r V z v j.val 1 := by
    by_cases hj : j.val = 0
    · rw [hj]
      change (r (-1) : ℂ)*twistedSequence q hq w f (-1) = weightedState r V z v 0 1
      rw [twistedSequence_neg_one,weightedState_zero,mul_left_comm,flast,← mul_assoc,
        inv_mul_cancel₀ hw,one_mul]
    · have hlt : j.val-1 < q := by omega
      have ht := twistedSequence_cast hq w f (⟨j.val-1,hlt⟩ : Fin q)
      rw [show (j.val : ℤ)-1 = ((j.val-1 : ℕ) : ℤ) by omega,ht]
      change (r ((j.val-1 : ℕ) : ℤ) : ℂ)*weightedState r V z v (j.val-1) 0 =
        weightedState r V z v j.val 1
      have he : j.val-1+1 = j.val := by omega
      rw [← weightedState_succ_second,he]
  have hfn : f ≠ 0 := by
    intro hzero
    have hz0 : v 0 = 0 := by simpa [f0] using congrFun hzero (firstCellSite q hq)
    have hz1 : weightedState r V z v 1 0 = 0 := by
      by_cases hq1 : 1 < q
      · exact congrFun hzero (⟨1,hq1⟩ : Fin q)
      · have hq' : q = 1 := by omega
        simpa only [hq',hz0,mul_zero] using fst_end
    have hrec := weightedState_succ_first r V z v 0 (hr 0)
    rw [weightedState_zero,hz0,hz1] at hrec
    simp at hrec
    apply hv
    funext i
    fin_cases i <;> assumption
  let B := (z : ℂ) • 1-realJacobiTwist q hq r V w
  have hker : B *ᵥ f = 0 := by
    funext j
    simp only [B,Matrix.sub_mulVec,Matrix.smul_mulVec,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
      Matrix.one_mulVec,realJacobiTwist_apply,hfwd,hbwd,Pi.zero_apply]
    change z*weightedState r V z v j.val 0 -
      ((V (j.val : ℤ) : ℂ)*weightedState r V z v j.val 0 +
        (r (j.val : ℤ) : ℂ)*weightedState r V z v (j.val+1) 0 +
        weightedState r V z v j.val 1) = 0
    linear_combination -(weightedState_succ_first r V z v j.val (hr _))
  by_contra hn
  exact hfn (Matrix.eq_zero_of_mulVec_eq_zero hn hker)

#print axioms realJacobiTwist_det_zero_of_eigenwrap

end ExtendedHarper
