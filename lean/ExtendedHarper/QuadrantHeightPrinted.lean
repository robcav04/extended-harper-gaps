import ExtendedHarper.GapCriticalBranch

/-! Manuscript §5, the quadrant identity: the printed lattice sums underlying the
inner-product form of the gap-height derivative. -/

noncomputable section
open scoped InnerProductSpace
namespace ExtendedHarper

/-- The printed weight is one in the open northeast and southwest
quadrants, one half on the nonorigin axes, and zero elsewhere. -/
def printedQuadrantWeight (p : Site) : ℝ :=
  if (0 < p.1 ∧ 0 < p.2) ∨ (p.1 < 0 ∧ p.2 < 0) then 1
  else if p ≠ 0 ∧ (p.1 = 0 ∨ p.2 = 0) then 1/2 else 0

theorem printedQuadrantWeight_eq (p : Site) : printedQuadrantWeight p = quadrantWeight p := by
  by_cases hp : p = 0
  · subst p
    simp [printedQuadrantWeight,quadrantWeight]
  by_cases ha : p.1 = 0 ∨ p.2 = 0
  · have hq : ¬ ((0 < p.1 ∧ 0 < p.2) ∨ (p.1 < 0 ∧ p.2 < 0)) := by omega
    simp [printedQuadrantWeight,quadrantWeight,hp,ha,hq]
  · have hq : ((0 < p.1 ∧ 0 < p.2) ∨ (p.1 < 0 ∧ p.2 < 0)) ↔ (0 < p.1 ↔ 0 < p.2) := by
      omega
    simp [printedQuadrantWeight,quadrantWeight,hp,ha,hq]

theorem quadrantHeight_hasSum_unweighted (v : Plane) :
    HasSum (fun p : Site => ‖v p‖^2) (‖v‖^2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    lp.hasSum_norm (show 0 < (2 : ENNReal).toReal by norm_num) v

private theorem quadrantHeight_inner_site (v : Plane) (p : Site) :
    (inner ℂ (quadrantSiteOperator v p) (v p)).re = printedQuadrantWeight p * ‖v p‖^2 := by
  rw [quadrantSiteOperator_apply,printedQuadrantWeight_eq,← smul_eq_mul,
    inner_smul_left,inner_self_eq_norm_sq_to_K]
  simp [← Complex.ofReal_pow,← Complex.ofReal_mul]

theorem quadrantHeight_hasSum_weighted (v : Plane) :
    HasSum (fun p : Site => printedQuadrantWeight p * ‖v p‖^2)
      (inner ℂ (quadrantSiteOperator v) v).re := by
  simpa only [Function.comp_apply,Complex.reCLM_apply,quadrantHeight_inner_site] using
    (lp.hasSum_inner (quadrantSiteOperator v) v).mapL Complex.reCLM

/-- Both lattice sums in the numerator and denominator converge absolutely. -/
theorem quadrantHeight_summable_abs (v : Plane) :
    Summable (fun p : Site => |printedQuadrantWeight p * ‖v p‖^2|) ∧
      Summable (fun p : Site => |‖v p‖^2|) := by
  have hw (p : Site) : 0 ≤ printedQuadrantWeight p := by
    rw [printedQuadrantWeight_eq]
    exact (quadrantWeight_bounds p).1
  simp only [abs_mul,abs_of_nonneg (hw _),abs_pow,abs_norm]
  exact ⟨(quadrantHeight_hasSum_weighted v).summable,(quadrantHeight_hasSum_unweighted v).summable⟩

theorem quadrantHeight_ratio_eq_sums (v : Plane) :
    2*(inner ℂ (quadrantSiteOperator v) v).re/‖v‖^2 =
      2 * ((∑' p : Site, printedQuadrantWeight p * ‖v p‖^2) / (∑' p : Site, ‖v p‖^2)) := by
  rw [(quadrantHeight_hasSum_weighted v).tsum_eq,(quadrantHeight_hasSum_unweighted v).tsum_eq,mul_div_assoc]

/-- A unit-force response gives a strictly positive denominator. -/
theorem quadrantHeight_response_denominator_pos {H : PlaneOperator} {E : ℂ}
    (hE : E ∉ spectrum ℂ H) :
    0 < ∑' p : Site, ‖resolvent H E origin p‖^2 := by
  rw [(quadrantHeight_hasSum_unweighted (resolvent H E origin)).tsum_eq]
  exact sq_pos_of_pos (norm_pos_iff.mpr (planeResolvent_origin_ne_zero hE))

/-- The derivative with respect to log restoring strength, in exactly the
weighted-over-unweighted lattice sum notation of §5. -/
theorem restoringGap_height_derivative_printed {α : ℝ} (hα : Irrational α)
    (C D x y : ℝ) {s : ℝ} {F : ℝ → ℝ} {F' : ℝ} (hF : HasDerivAt F F' s)
    (hE : (F s : ℂ) ∉ spectrum ℂ (hamiltonian α (restoringHops C D x y (Real.exp s))))
    (hG : planeRealGreen (hamiltonian α (restoringHops C D x y (Real.exp s))) (F s) = 0) :
    let v := resolvent (hamiltonian α (restoringHops C D x y (Real.exp s))) (F s : ℂ) origin
    HasDerivAt (fun t =>
      gapLogPotential (hamiltonian α (restoringHops C D x y (Real.exp t)))
        (hamiltonian_selfAdjoint α _) (F t) - Real.log C)
      (2 * ((∑' p : Site, printedQuadrantWeight p * ‖v p‖^2) / (∑' p : Site, ‖v p‖^2))) s := by
  intro v
  rw [← quadrantHeight_ratio_eq_sums]
  exact restoringGap_height_derivative hα C D x y hF hE hG

#print axioms quadrantHeight_summable_abs
#print axioms quadrantHeight_ratio_eq_sums
#print axioms restoringGap_height_derivative_printed
end ExtendedHarper
