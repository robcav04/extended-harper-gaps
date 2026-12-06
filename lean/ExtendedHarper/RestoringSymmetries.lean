import ExtendedHarper.JacobiExchange
import ExtendedHarper.RestoringParameters

/-! Axis transposition with complex conjugation and the alternating
eastward site sign used to normalize the restoring path in §2.2. -/

noncomputable section

namespace ExtendedHarper

open scoped ComplexConjugate

def transposeHops (t : Hoppings) : Hoppings :=
  ⟨t.north,t.east,t.southeast,t.northeast⟩

def alternateHops (t : Hoppings) : Hoppings :=
  ⟨-t.east,t.north,-t.southeast,-t.northeast⟩

private abbrev transposeSite : Site ≃ Site := Equiv.prodComm ℤ ℤ

private def transposeConj (f : Plane) : Plane :=
  twistedShiftLinear transposeSite (fun _ => 1) (by simp) (star f)

@[simp] private theorem transposeConj_apply (f : Plane) (p : Site) :
    transposeConj f p = conj (f p.swap) := by
  change 1 * (star f : Plane) p.swap = _
  rw [one_mul, lp.star_apply]
  rfl

private theorem transpose_det (p v : Site) : determinant p.swap v = -determinant p v.swap := by
  simp only [determinant, Prod.fst_swap, Prod.snd_swap]
  ring

private theorem transpose_phase (α : ℝ) (p v : Site) :
    conj (straightPhase α v p.swap) = straightPhase α v.swap p := by
  rw [straightPhase, straightPhase, ← Complex.exp_conj, transpose_det]
  push_cast
  simp

private theorem transposeConj_magneticHop (α : ℝ) (v : Site) (f : Plane) (p : Site) :
    transposeConj (magneticHop α v f) p =
      magneticHop α v.swap (transposeConj f) p := by
  simp [magneticHop_apply, transpose_phase, Prod.swap_add]

private theorem transposeConj_pairedHop (α r : ℝ) (v : Site) (f : Plane) (p : Site) :
    transposeConj (pairedHop α r v f) p =
      pairedHop α r v.swap (transposeConj f) p := by
  simp only [pairedHop, magneticHop_adjoint, smul_apply, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul, add_apply, lp.coeFn_add, Pi.add_apply, transposeConj_apply, map_mul,
    map_add, Complex.conj_ofReal]
  rw [← transposeConj_apply, transposeConj_magneticHop,
    ← transposeConj_apply, transposeConj_magneticHop, Prod.swap_neg]

private theorem pairedHop_neg (α r : ℝ) (v : Site) : pairedHop α r (-v) = pairedHop α r v := by
  simp [pairedHop, magneticHop_adjoint, add_comm]

private theorem transposeConj_hamiltonian (α : ℝ) (t : Hoppings) (f : Plane) :
    transposeConj (hamiltonian α t f) = hamiltonian α (transposeHops t) (transposeConj f) := by
  ext p
  simp only [hamiltonian, add_apply, lp.coeFn_add, Pi.add_apply, transposeConj_apply, map_add,
    transposeHops]
  have hh (r : ℝ) (v : Site) :
      conj (pairedHop α r v f p.swap) = pairedHop α r v.swap (transposeConj f) p := by
    rw [← transposeConj_apply, transposeConj_pairedHop]
  rw [hh,hh,hh,hh]
  rw [show ((1,-1) : Site).swap = -((1,-1) : Site) by rfl, pairedHop_neg]
  simp only [Prod.swap_prod_mk]
  ring

private def altSign (j : ℤ) : ℂ := (-1 : ℂ) ^ j

private theorem altSign_norm (j : ℤ) : ‖altSign j‖ = 1 := by
  simp [altSign, norm_zpow]

private def alternateSites (f : Plane) : Plane :=
  twistedShiftLinear (Equiv.refl Site) (fun p => altSign p.1) (fun p => altSign_norm p.1) f

@[simp] private theorem alternateSites_apply (f : Plane) (p : Site) :
    alternateSites f p = altSign p.1 * f p := rfl

private theorem altSign_add (j k : ℤ) : altSign (j+k) = altSign j * altSign k := by
  unfold altSign
  rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]

private theorem altSign_one : altSign 1 = -1 := by simp [altSign]
private theorem altSign_neg_one : altSign (-1) = -1 := by norm_num [altSign]
private theorem altSign_zero : altSign 0 = 1 := by simp [altSign]

private theorem alternateSites_hamiltonian (α : ℝ) (t : Hoppings) (f : Plane) :
    alternateSites (hamiltonian α t f) = hamiltonian α (alternateHops t) (alternateSites f) := by
  ext p
  rw [alternateSites_apply, hamiltonian_apply, hamiltonian_apply]
  simp only [alternateHops, alternateSites_apply, Prod.fst_add, Prod.fst_neg, altSign_add,
    sub_eq_add_neg, neg_zero, altSign_zero, altSign_one, altSign_neg_one, Complex.ofReal_neg]
  ring

private theorem transposeConj_origin : transposeConj origin = origin := by
  classical
  ext p
  by_cases h : p = (0,0)
  · subst p
    simp [origin]
  · have hs : p.swap ≠ (0,0) := fun hh => h (by simpa using congrArg Prod.swap hh)
    simp [origin, h, hs]

private theorem alternateSites_origin : alternateSites origin = origin := by
  classical
  ext p
  by_cases h : p = (0,0)
  · subst p
    simp [origin, altSign_zero]
  · simp [origin, h]

private theorem power_intertwine (F : Plane → Plane) (A B : PlaneOperator)
    (h : ∀ f, F (A f) = B (F f)) (n : ℕ) (f : Plane) :
    F ((A^n) f) = (B^n) (F f) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' A, pow_succ' B]
    change F (A ((A^n) f)) = B ((B^n) (F f))
    rw [h, ih]

theorem siteEnergyMeasure_transposeHops (α : ℝ) (t : Hoppings) :
    siteEnergyMeasure (hamiltonian α t) (hamiltonian_selfAdjoint α t) =
      siteEnergyMeasure (hamiltonian α (transposeHops t)) (hamiltonian_selfAdjoint α (transposeHops t)) := by
  apply planeSiteMeasure_eq_of_moments
  intro n
  have h := power_intertwine transposeConj _ _ (transposeConj_hamiltonian α t) n origin
  rw [transposeConj_origin] at h
  have hh := congrArg (fun f : Plane => (f (0,0)).re) h
  simpa [Complex.conj_re] using hh

theorem siteEnergyMeasure_alternateHops (α : ℝ) (t : Hoppings) :
    siteEnergyMeasure (hamiltonian α t) (hamiltonian_selfAdjoint α t) =
      siteEnergyMeasure (hamiltonian α (alternateHops t)) (hamiltonian_selfAdjoint α (alternateHops t)) := by
  apply planeSiteMeasure_eq_of_moments
  intro n
  have h := power_intertwine alternateSites _ _ (alternateSites_hamiltonian α t) n origin
  rw [alternateSites_origin] at h
  have hh := congrArg (fun f : Plane => (f (0,0)).re) h
  simpa [altSign_zero] using hh

#print axioms siteEnergyMeasure_transposeHops
#print axioms siteEnergyMeasure_alternateHops

open MeasureTheory

private def sameSiteProbability (t u : Hoppings) : Prop :=
  ∀ α : ℝ, siteEnergyMeasure (hamiltonian α t) (hamiltonian_selfAdjoint α t) =
    siteEnergyMeasure (hamiltonian α u) (hamiltonian_selfAdjoint α u)

private def diagonalSum (t : Hoppings) := t.southeast + t.northeast
private def diagonalProduct (t : Hoppings) := t.southeast * t.northeast
private def threeSquares (t : Hoppings) := t.east^2 + t.north^2 + (diagonalSum t)^2
private def threeProduct (t : Hoppings) := t.east * t.north * diagonalSum t

private theorem sameSiteProbability.trans {t u v : Hoppings} (h : sameSiteProbability t u)
    (h' : sameSiteProbability u v) : sameSiteProbability t v := fun α => (h α).trans (h' α)

private theorem orientEast (t : Hoppings) (M : ℝ)
    (he : |t.east| = M) (hq : 0 ≤ M^2 - 4*diagonalProduct t) :
    ∃ u, sameSiteProbability t u ∧ u.east = diagonalSum t ∧ u.north = t.north ∧
      diagonalSum u = t.east ∧ diagonalProduct u = diagonalProduct t := by
  let r := Real.sqrt (M^2 - 4*diagonalProduct t)
  let c := (t.east+r)/2
  let d := t.east-c
  let u : Hoppings := ⟨diagonalSum t,t.north,c,d⟩
  have hs : diagonalSum u = t.east := by dsimp [diagonalSum,u,d]; ring
  have hp : diagonalProduct u = diagonalProduct t := by
    have hr : r^2 = M^2 - 4*diagonalProduct t := Real.sq_sqrt hq
    have hM : t.east^2 = M^2 := by rw [← he, sq_abs]
    dsimp [diagonalProduct,u,d,c] at *
    nlinarith only [hr,hM]
  exact ⟨u, fun α => siteEnergyMeasure_eastward_exchange α t u rfl hs hp rfl,
    rfl,rfl,hs,hp⟩

private theorem chooseDiagonalMajor (t : Hoppings) :
    ∃ u, sameSiteProbability t u ∧ |diagonalSum u| = magnitude t ∧
      |u.east| ≤ magnitude t ∧ |u.north| ≤ magnitude t ∧
      threeSquares u = threeSquares t ∧ threeProduct u = threeProduct t ∧
      diagonalProduct u = diagonalProduct t := by
  have ha : |t.east| ≤ magnitude t := le_max_left _ _
  have hb : |t.north| ≤ magnitude t := (le_max_left _ _).trans (le_max_right _ _)
  have hcd : |diagonalSum t| ≤ magnitude t := (le_max_right _ _).trans (le_max_right _ _)
  rcases max_choice |t.east| (max |t.north| |diagonalSum t|) with h | h
  · obtain ⟨u,hμ,hu₁,hu₂,hu₃,hu₄⟩ :=
      orientEast t (magnitude t) h.symm (by simpa only [diagonalProduct, mul_assoc] using restoring_discriminant_nonneg t)
    refine ⟨u,hμ,by rw [hu₃]; exact h.symm, by rw [hu₁]; exact hcd, by rw [hu₂]; exact hb,?_,?_,hu₄⟩
    · unfold threeSquares
      rw [hu₁,hu₂,hu₃]
      ring
    · unfold threeProduct
      rw [hu₁,hu₂,hu₃]
      ring
  · rcases max_choice |t.north| |diagonalSum t| with h' | h'
    · let s := transposeHops t
      have hs : |s.east| = magnitude t := (h.trans h').symm
      obtain ⟨u,hμ,hu₁,hu₂,hu₃,hu₄⟩ :=
        orientEast s (magnitude t) hs (by simpa only [s, transposeHops, diagonalProduct, mul_assoc] using restoring_discriminant_nonneg t)
      refine ⟨u, (sameSiteProbability.trans (fun α => siteEnergyMeasure_transposeHops α t) hμ),
        by rw [hu₃]; exact hs, by rw [hu₁]; exact hcd, by rw [hu₂]; exact ha, ?_, ?_, hu₄⟩
      · unfold threeSquares
        rw [hu₁,hu₂,hu₃]
        simp [s, transposeHops, diagonalSum]
        ring
      · unfold threeProduct
        rw [hu₁,hu₂,hu₃]
        simp [s, transposeHops, diagonalSum]
        ring
    · exact ⟨t, fun _ => rfl, (h.trans h').symm,ha,hb,rfl,rfl,rfl⟩

private theorem normalizeDiagonalMajor (t : Hoppings) :
    ∃ u, sameSiteProbability t u ∧ diagonalSum u = magnitude t ∧
      |u.east| ≤ magnitude t ∧ |u.north| ≤ magnitude t ∧
      threeSquares u = threeSquares t ∧ threeProduct u = threeProduct t ∧
      diagonalProduct u = diagonalProduct t := by
  obtain ⟨s, hμ, hM, hx, hy, hS, hT, hp⟩ := chooseDiagonalMajor t
  by_cases h : 0 ≤ diagonalSum s
  · exact ⟨s,hμ,(abs_of_nonneg h).symm.trans hM,hx,hy,hS,hT,hp⟩
  · let u := alternateHops s
    have hu : diagonalSum u = -diagonalSum s := by dsimp [u,alternateHops,diagonalSum]; ring
    refine ⟨u, hμ.trans (fun α => siteEnergyMeasure_alternateHops α s),
      hu.trans ((abs_of_neg (lt_of_not_ge h)).symm.trans hM),?_,hy,?_,?_,?_⟩
    · simpa [u,alternateHops] using hx
    · rw [← hS]
      unfold threeSquares
      rw [hu]
      simp [u,alternateHops]
    · rw [← hT]
      unfold threeProduct
      rw [hu]
      simp [u,alternateHops]
    · rw [← hp]; simp [diagonalProduct,u,alternateHops]

/-- Proposition 2.1: choosing the largest axial/diagonal entry, performing
the row exchange if necessary, and correcting its sign recovers the site
probability at the endpoint of the prescribed restoring path. The
choice of coordinates does not depend on the flux. -/
theorem restoring_endpoint (t : Hoppings) :
    ∃ x y : ℝ, |x| ≤ magnitude t ∧ |y| ≤ magnitude t ∧
      x^2+y^2 = t.east^2 + t.north^2 + (t.southeast+t.northeast)^2 - (magnitude t)^2 ∧
      x*y = (t.east*t.north*(t.southeast+t.northeast)) / magnitude t ∧
      ∀ α : ℝ, siteEnergyMeasure (hamiltonian α t) (hamiltonian_selfAdjoint α t) =
        siteEnergyMeasure (hamiltonian α (restoringHops (restoringC t) (restoringD t) x y 1))
          (hamiltonian_selfAdjoint α (restoringHops (restoringC t) (restoringD t) x y 1)) := by
  obtain ⟨u,hμ,hM,hx,hy,hS,hT,hp⟩ := normalizeDiagonalMajor t
  refine ⟨u.east,u.north,hx,hy,?_,?_,?_⟩
  · unfold threeSquares at hS
    rw [hM] at hS
    unfold diagonalSum at hS
    linarith only [hS]
  · unfold threeProduct at hT
    rw [hM] at hT
    by_cases h : magnitude t = 0
    · have he : u.east = 0 := abs_eq_zero.mp (le_antisymm (h ▸ hx) (abs_nonneg _))
      simp [h,he]
    · exact (eq_div_iff h).2 hT
  · intro α
    apply (hμ α).trans
    apply siteEnergyMeasure_diagonal_invariants
    · simp [restoringHops]
    · simp [restoringHops]
    · simpa [restoringHops, diagonalSum] using (restoringC_add_D t).trans hM.symm
    · simpa [restoringHops, diagonalProduct] using (restoringC_mul_D t).trans hp.symm

/-- The marking polynomial keeps its printed coefficients after restoring. -/
theorem mark_eq_restored (t : Hoppings) (x y θ : ℝ)
    (hS : x^2+y^2 = t.east^2 + t.north^2 + (t.southeast+t.northeast)^2 - (magnitude t)^2)
    (hT : x*y = (t.east*t.north*(t.southeast+t.northeast)) / magnitude t) :
    mark t θ = x^2+y^2 + 2*(x*y)*Real.cos θ -
      4*(restoringC t * restoringD t)*(Real.sin θ)^2 := by
  unfold mark
  rw [← hS, ← hT, restoringC_mul_D]
  ring

#print axioms restoring_endpoint

end ExtendedHarper
