import ExtendedHarper.RationalBlockWraps

/-! Longitudinal cell coordinates and the gauge from the ordinary
Floquet boundary wrap to the manuscript's distributed wrap. -/

noncomputable section
namespace ExtendedHarper

def longitudinalCell (q : ℕ) (j : ℤ) : ℤ := j/(q : ℤ)

theorem longitudinalCell_decompose (q : ℕ) (hq : 0 < q) (j : ℤ) :
    j = ((blockIndex q hq j).val : ℤ) + longitudinalCell q j*(q : ℤ) := by
  rw [blockIndex_val,longitudinalCell,mul_comm]
  exact (Int.emod_add_mul_ediv _ _).symm

theorem longitudinalCell_add_period (q : ℕ) (hq : 0 < q) (j d : ℤ) :
    longitudinalCell q (j+d*(q : ℤ)) = longitudinalCell q j+d := by
  unfold longitudinalCell
  rw [Int.add_mul_ediv_right j d (by omega)]

def rationalCellEquiv (q : ℕ) (hq : 0 < q) : ℤ ≃ ℤ × Fin q where
  toFun j := (longitudinalCell q j,blockIndex q hq j)
  invFun a := (a.2.val : ℤ)+a.1*(q : ℤ)
  left_inv j := (longitudinalCell_decompose q hq j).symm
  right_inv a := by
    apply Prod.ext
    · show longitudinalCell q ((a.2.val : ℤ)+a.1*(q : ℤ)) = a.1
      rw [longitudinalCell_add_period q hq]
      have he : longitudinalCell q (a.2.val : ℤ) = 0 := by
        apply Int.ediv_eq_zero_of_lt (by positivity)
        exact_mod_cast a.2.isLt
      simp [he]
    · show blockIndex q hq ((a.2.val : ℤ)+a.1*(q : ℤ)) = a.2
      rw [blockIndex_add_period,blockIndex_cast]

theorem rationalCellEquiv_shift (q : ℕ) (hq : 0 < q) (a : ℤ) (j : Fin q) (u : ℤ) :
    rationalCellEquiv q hq ((rationalCellEquiv q hq).symm (a,j)+u) =
      (a+longitudinalCell q ((j.val : ℤ)+u),blockIndex q hq ((j.val : ℤ)+u)) := by
  change (longitudinalCell q ((j.val : ℤ)+a*(q : ℤ)+u),
        blockIndex q hq ((j.val : ℤ)+a*(q : ℤ)+u)) = _
  rw [show (j.val : ℤ)+a*(q : ℤ)+u = ((j.val : ℤ)+u)+a*(q : ℤ) by ring,
    longitudinalCell_add_period q hq,blockIndex_add_period,add_comm (longitudinalCell q _)]

def rationalBoundaryHop (p : ℤ) (q : ℕ) (hq : 0 < q) (ψ φ : ℝ) (v : Site) :
    Matrix (Fin q) (Fin q) ℂ := fun j l =>
  if blockIndex q hq ((j.val : ℤ)+v.1) = l then
    Reflection.phase ((longitudinalCell q ((j.val : ℤ)+v.1) : ℝ)*ψ) *
      blockHopPhase (rationalFlux p q) 0 φ (j.val : ℤ) v
  else 0

def rationalCellGauge (q : ℕ) (θ : ℝ) (j : Fin q) : ℂ :=
  Reflection.phase ((j.val : ℝ)*θ)

/-- The standard boundary wrap is exp(i q θ). The site rephasing by
exp(i j θ) turns it into one phase increment on each east-going step. -/
theorem rationalBoundaryHop_distribute (p : ℤ) (q : ℕ) (hq : 0 < q)
    (θ φ : ℝ) (v : Site) (j l : Fin q) :
    rationalBlockHop p q hq θ φ v j l =
      (rationalCellGauge q θ j)⁻¹ * rationalBoundaryHop p q hq ((q : ℝ)*θ) φ v j l *
        rationalCellGauge q θ l := by
  unfold rationalBlockHop rationalBoundaryHop
  by_cases h : blockIndex q hq ((j.val : ℤ)+v.1) = l
  · rw [ite_eq_left h,ite_eq_left h]
    have hcell := longitudinalCell_decompose q hq ((j.val : ℤ)+v.1)
    rw [h] at hcell
    have he : (j.val : ℝ)+(v.1 : ℝ) =
        (l.val : ℝ)+(longitudinalCell q ((j.val : ℤ)+v.1) : ℝ)*(q : ℝ) := by exact_mod_cast hcell
    unfold rationalCellGauge blockHopPhase
    rw [Reflection.phase_inv,← Reflection.phase_add,← Reflection.phase_add,← Reflection.phase_add]
    congr 1
    push_cast
    linear_combination θ*he
  · rw [ite_eq_right h,ite_eq_right h,mul_zero,zero_mul]

#print axioms rationalCellEquiv_shift
#print axioms rationalBoundaryHop_distribute

end ExtendedHarper
