import ExtendedHarper.GapTest
import ExtendedHarper.RestoringSymmetries

/-! The restoring path with the chosen maximal entry as explicit data.
This keeps the original choice of row even in a tie. -/

noncomputable section
namespace ExtendedHarper

/-- Orient the selected axis east when necessary, exchange it with the diagonal sum, and
correct the sign of the resulting east strength. -/
def chosenAxials (t : Hoppings) : MarkAxis → ℝ × ℝ
  | .east => (markSign t.east * (t.southeast+t.northeast), t.north)
  | .north => (markSign t.north * (t.southeast+t.northeast), t.east)
  | .diagonal => (markSign (t.southeast+t.northeast) * t.east, t.north)

/-- The physical restoring path for that exact row choice. -/
def chosenRestoringHops (t : Hoppings) (axis : MarkAxis) (s : ℝ) : Hoppings :=
  restoringHops (restoringC t) (restoringD t) (chosenAxials t axis).1
    (chosenAxials t axis).2 s

private theorem chosenSign_abs (r : ℝ) : |markSign r| = 1 := by
  unfold markSign
  split_ifs <;> norm_num

private theorem chosenSign_sq (r : ℝ) : markSign r ^ 2 = 1 := by
  rw [← sq_abs,chosenSign_abs,one_pow]

private theorem chosenNormalizeDiagonal (t q : Hoppings) (r : ℝ)
    (hr : q.southeast+q.northeast = r) (hM : |r| = magnitude t)
    (hprod : q.southeast*q.northeast = t.southeast*t.northeast) (α : ℝ) :
    siteEnergyMeasure (hamiltonian α q) (hamiltonian_selfAdjoint α q) =
      siteEnergyMeasure
        (hamiltonian α (restoringHops (restoringC t) (restoringD t) (markSign r*q.east) q.north 1))
        (hamiltonian_selfAdjoint α
          (restoringHops (restoringC t) (restoringD t) (markSign r*q.east) q.north 1)) := by
  let U := restoringHops (restoringC t) (restoringD t) (markSign r*q.east) q.north 1
  have hU₁ : U.east = markSign r*q.east := one_mul _
  have hU₂ : U.north = q.north := one_mul _
  have hSum : U.southeast+U.northeast = magnitude t := by
    simpa only [U,restoringHops,one_pow,one_mul] using restoringC_add_D t
  have hU₃ : U.southeast+U.northeast = |r| := hSum.trans hM.symm
  have hU₄ : U.southeast*U.northeast = q.southeast*q.northeast := by
    dsimp only [U,restoringHops]
    rw [one_pow,one_mul,restoringC_mul_D,← hprod]
  change _ = siteEnergyMeasure (hamiltonian α U) (hamiltonian_selfAdjoint α U)
  by_cases hn : r < 0
  · have ha : U.east = (alternateHops q).east := by
      rw [hU₁]
      change markSign r*q.east = -q.east
      simp only [markSign,ite_eq_left hn,neg_one_mul]
    have hb : U.north = (alternateHops q).north := hU₂
    have hc : U.southeast+U.northeast = (alternateHops q).southeast+(alternateHops q).northeast := by
      rw [hU₃,abs_of_neg hn,← hr]
      change -(q.southeast+q.northeast) = -q.southeast + -q.northeast
      ring
    have hd : U.southeast*U.northeast = (alternateHops q).southeast*(alternateHops q).northeast := by
      rw [hU₄]
      change q.southeast*q.northeast = -q.southeast * -q.northeast
      ring
    exact (siteEnergyMeasure_alternateHops α q).trans
      (siteEnergyMeasure_diagonal_invariants α (alternateHops q) U ha hb hc hd)
  · have ha : U.east = q.east := by rw [hU₁,markSign,ite_eq_right hn,one_mul]
    have hc : U.southeast+U.northeast = q.southeast+q.northeast := by
      rw [hU₃,abs_of_nonneg (le_of_not_gt hn),hr]
    exact siteEnergyMeasure_diagonal_invariants α q U ha hU₂ hc hU₄

private theorem chosenEastHops (t q : Hoppings)
    (hM : |q.east| = magnitude t)
    (hprod : q.southeast*q.northeast = t.southeast*t.northeast) (α : ℝ) :
    siteEnergyMeasure (hamiltonian α q) (hamiltonian_selfAdjoint α q) =
      siteEnergyMeasure
        (hamiltonian α (restoringHops (restoringC t) (restoringD t)
          (markSign q.east*(q.southeast+q.northeast)) q.north 1))
        (hamiltonian_selfAdjoint α (restoringHops (restoringC t) (restoringD t)
          (markSign q.east*(q.southeast+q.northeast)) q.north 1)) := by
  let r := Real.sqrt (magnitude t ^ 2-4*t.southeast*t.northeast)
  let c := (q.east+r)/2
  let d := q.east-c
  let u : Hoppings := ⟨q.southeast+q.northeast,q.north,c,d⟩
  have hs : u.southeast+u.northeast = q.east := by dsimp [u,d]; ring
  have hr : r^2 = magnitude t ^ 2-4*t.southeast*t.northeast := by
    apply Real.sq_sqrt
    simpa only [mul_assoc] using restoring_discriminant_nonneg t
  have hM' : q.east^2 = magnitude t ^ 2 := by rw [← hM,sq_abs]
  have hp : u.southeast*u.northeast = q.southeast*q.northeast := by
    dsimp [u,c,d]
    nlinarith only [hr,hM',hprod]
  exact (siteEnergyMeasure_eastward_exchange α q u rfl hs hp rfl).trans
    (chosenNormalizeDiagonal t u q.east hs hM (hp.trans hprod) α)

/-- Exact equality of the physical plane site probabilities at full
strength, for each selected maximal entry and every field. -/
theorem chosenRestoringPath_siteMeasure (t : Hoppings) (axis : MarkAxis)
    (hmax : |(markEntries t axis).1| = magnitude t) (α : ℝ) :
    siteEnergyMeasure (hamiltonian α t) (hamiltonian_selfAdjoint α t) =
      siteEnergyMeasure (hamiltonian α (chosenRestoringHops t axis 1))
        (hamiltonian_selfAdjoint α (chosenRestoringHops t axis 1)) := by
  cases axis with
  | east =>
    exact chosenEastHops t t hmax rfl α
  | north =>
    exact (siteEnergyMeasure_transposeHops α t).trans
      (chosenEastHops t (transposeHops t) hmax rfl α)
  | diagonal =>
    exact chosenNormalizeDiagonal t t (t.southeast+t.northeast) rfl hmax rfl α

/-- Proposition 2.1 for a chosen largest entry `r₀` (also in a tie): `C + D = |r₀|`,
`|D| ≤ C`, `C D = c d`, `|x|, |y| ≤ C + D`, `x² + y² = r₁² + r₂²` and `x y = η r₁ r₂`.
-/
theorem chosenRestoringPath_parameters (t : Hoppings) (axis : MarkAxis)
    (hmax : |(markEntries t axis).1| = magnitude t) :
    let r := (markEntries t axis).1
    let r₁ := (markEntries t axis).2.1
    let r₂ := (markEntries t axis).2.2
    let x := (chosenAxials t axis).1
    let y := (chosenAxials t axis).2
    let C := restoringC t
    let D := restoringD t
    C+D = |r| ∧ |D| ≤ C ∧ C*D = t.southeast*t.northeast ∧
    |x| ≤ C+D ∧ |y| ≤ C+D ∧ x^2+y^2 = r₁^2+r₂^2 ∧ x*y = markSign r*r₁*r₂ := by
  dsimp only
  rw [restoringC_add_D t]
  refine ⟨hmax.symm,restoringC_ge_abs t,restoringC_mul_D t,?_,?_,?_,?_⟩
  · cases axis <;> simp only [chosenAxials,abs_mul,chosenSign_abs,one_mul]
    · exact (le_max_right _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
    · exact le_max_left _ _
  · cases axis <;> dsimp only [chosenAxials]
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
  · cases axis <;> simp only [chosenAxials,markEntries,mul_pow,chosenSign_sq,one_mul]
    all_goals ring
  · cases axis <;> dsimp only [chosenAxials,markEntries] <;> ring

end ExtendedHarper
