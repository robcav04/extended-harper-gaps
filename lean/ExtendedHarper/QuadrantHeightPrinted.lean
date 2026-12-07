import ExtendedHarper.GapCriticalBranch

/-! The quadrant identity (5.2) of Proposition 5.1: the lattice sums behind the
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

theorem quadrantHeight_ratio_eq_sums (v : Plane) :
    2*(inner ℂ (quadrantSiteOperator v) v).re/‖v‖^2 =
      2 * ((∑' p : Site, printedQuadrantWeight p * ‖v p‖^2) / (∑' p : Site, ‖v p‖^2)) := by
  rw [(quadrantHeight_hasSum_weighted v).tsum_eq,(quadrantHeight_hasSum_unweighted v).tsum_eq,mul_div_assoc]

end ExtendedHarper
