import Mathlib.Data.Int.Interval
import Mathlib.Analysis.SpecificLimits.Basic
import ExtendedHarper.Covariance

/-! The same-square compression and the weighted closed-walk comparison
underlying the normalized moment limit. -/

noncomputable section

namespace ExtendedHarper

open Set Filter Topology

/-- The square of lattice sites with both coordinates in `[0,L)`. -/
def latticeSquare (L : ℕ) : Set Site :=
  {p | 0 ≤ p.1 ∧ p.1 < (L : ℤ) ∧ 0 ≤ p.2 ∧ p.2 < (L : ℤ)}

/-- Sites at which any walk of at most `k` steps stays in the square. -/
def squareInterior (L k : ℕ) : Set Site :=
  {p | (k : ℤ) ≤ p.1 ∧ p.1 + k < (L : ℤ) ∧ (k : ℤ) ≤ p.2 ∧ p.2 + k < (L : ℤ)}

private theorem squareInterior_subset {L k : ℕ} : squareInterior L k ⊆ latticeSquare L := by
  intro p hp
  rcases (show (k : ℤ) ≤ p.1 ∧ p.1 + k < (L : ℤ) ∧ (k : ℤ) ≤ p.2 ∧ p.2 + k < (L : ℤ) from hp)
    with ⟨hx,hX,hy,hY⟩
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem squareInterior_move {L k : ℕ} {p q : Site}
    (hp : p ∈ squareInterior L (k + 1)) (hx : |q.1 - p.1| ≤ 1)
    (hy : |q.2 - p.2| ≤ 1) : q ∈ squareInterior L k := by
  rcases (show ((k+1 : ℕ) : ℤ) ≤ p.1 ∧ p.1 + (k+1 : ℕ) < (L : ℤ) ∧
      ((k+1 : ℕ) : ℤ) ≤ p.2 ∧ p.2 + (k+1 : ℕ) < (L : ℤ) from hp) with ⟨hx',hX,hy',hY⟩
  obtain ⟨hlx, hux⟩ := abs_le.mp hx
  obtain ⟨hly, huy⟩ := abs_le.mp hy
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem two_toReal_square : (2 : ENNReal).toReal = 2 := by norm_num

/-- Keep the values on the square and impose zero boundary conditions outside. -/
def squareMask (L : ℕ) (f : Plane) : Plane := by
  classical
  refine ⟨(latticeSquare L).indicator f, ?_⟩
  apply (memℓp_gen_iff (by rw [two_toReal_square]; norm_num)).2
  apply Summable.of_nonneg_of_le (fun p => by positivity) ?_
    ((memℓp_gen_iff (by rw [two_toReal_square]; norm_num)).1 (lp.memℓp f))
  intro p
  by_cases hp : p ∈ latticeSquare L
  · simp [Set.indicator_of_mem hp]
  · simp [Set.indicator_of_notMem hp]

@[simp] theorem squareMask_apply_of_mem {L : ℕ} (f : Plane) {p : Site}
    (hp : p ∈ latticeSquare L) : squareMask L f p = f p := by
  classical
  exact Set.indicator_of_mem hp _

@[simp] theorem squareMask_apply_of_notMem {L : ℕ} (f : Plane) {p : Site}
    (hp : p ∉ latticeSquare L) : squareMask L f p = 0 := by
  classical
  exact Set.indicator_of_notMem hp _

theorem norm_squareMask_le (L : ℕ) (f : Plane) : ‖squareMask L f‖ ≤ ‖f‖ := by
  apply nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _)
  have hp : 0 < (2 : ENNReal).toReal := by rw [two_toReal_square]; norm_num
  rw [← pow_two, ← pow_two, ← Real.rpow_two, ← Real.rpow_two, ← two_toReal_square]
  rw [lp.norm_rpow_eq_tsum hp, lp.norm_rpow_eq_tsum hp]
  apply Summable.tsum_le_tsum
  · intro p
    by_cases h : p ∈ latticeSquare L
    · rw [squareMask_apply_of_mem _ h]
    · simp [squareMask_apply_of_notMem _ h]
  · exact (memℓp_gen_iff hp).1 (lp.memℓp _)
  · exact (memℓp_gen_iff hp).1 (lp.memℓp _)

/-- Contractive projection implementing the same finite square for every
choice of hopping strengths. -/
def squareProjection (L : ℕ) : PlaneOperator :=
  ({ toFun := squareMask L
     map_add' := fun f g => by
       ext p
       change squareMask L (f+g) p = squareMask L f p + squareMask L g p
       by_cases h : p ∈ latticeSquare L <;> simp [h]
     map_smul' := fun z f => by
       ext p
       change squareMask L (z • f) p = z * squareMask L f p
       by_cases h : p ∈ latticeSquare L <;> simp [h] } : Plane →ₗ[ℂ] Plane).mkContinuous 1
    (fun f => by simpa using norm_squareMask_le L f)

@[simp] theorem squareProjection_apply (L : ℕ) (f : Plane) : squareProjection L f = squareMask L f :=
  rfl

/-- Compression, extended by zero outside the square. -/
def squareCompression (L : ℕ) (H : PlaneOperator) : PlaneOperator :=
  squareProjection L * H * squareProjection L

theorem norm_squareProjection_le (L : ℕ) : ‖squareProjection L‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro f
  simpa using norm_squareMask_le L f

theorem norm_squareCompression_le (L : ℕ) (H : PlaneOperator) :
    ‖squareCompression L H‖ ≤ ‖H‖ := by
  let P := squareProjection L
  change ‖P * H * P‖ ≤ ‖H‖
  calc
    _ ≤ ‖P * H‖ * ‖P‖ := norm_mul_le _ _
    _ ≤ ‖P‖ * ‖H‖ * ‖P‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ 1 * ‖H‖ * 1 := by
      gcongr <;> exact norm_squareProjection_le L
    _ = _ := by simp

open scoped BigOperators
section WeightedWalks

attribute [local instance] Classical.propDecidable

/-- The eight oriented lattice steps that occur in the Hamiltonian. -/
def planeWalkStep : Fin 8 → Site :=
  ![(1,0), -(1,0), (0,1), -(0,1), (1,-1), -(1,-1), (1,1), -(1,1)]

/-- The hopping coefficient times the straight-bond magnetic phase. -/
def planeWalkStepWeight (α : ℝ) (t : Hoppings) (p : Site) (i : Fin 8) : ℂ :=
  ((![(t.east : ℂ), t.east, t.north, t.north, t.southeast, t.southeast,
      t.northeast, t.northeast] : Fin 8 → ℂ) i) * straightPhase α (planeWalkStep i) p

/-- A length-indexed word in the eight possible hops. -/
def PlaneWalk : ℕ → Type
  | 0 => PUnit
  | k+1 => Fin 8 × PlaneWalk k

instance (k : ℕ) : Fintype (PlaneWalk k) := by
  induction k with
  | zero => exact inferInstanceAs (Fintype PUnit)
  | succ k ih =>
    let _ : Fintype (PlaneWalk k) := ih
    exact inferInstanceAs (Fintype (Fin 8 × PlaneWalk k))

def planeWalkEndpoint : {k : ℕ} → Site → PlaneWalk k → Site
  | 0, p, _ => p
  | _+1, p, w => planeWalkEndpoint (p + planeWalkStep w.1) w.2

/-- All visited vertices, including the initial and terminal vertices. -/
def planeWalkVertices : {k : ℕ} → Site → PlaneWalk k → List Site
  | 0, p, _ => [p]
  | _+1, p, w => p :: planeWalkVertices (p + planeWalkStep w.1) w.2

def planeWalkWeight (α : ℝ) (t : Hoppings) : {k : ℕ} → Site → PlaneWalk k → ℂ
  | 0, _, _ => 1
  | _+1, p, w =>
      planeWalkStepWeight α t p w.1 * planeWalkWeight α t (p + planeWalkStep w.1) w.2

def planeWalkInSquare {k : ℕ} (L : ℕ) (p : Site) (w : PlaneWalk k) : Prop :=
  ∀ q ∈ planeWalkVertices p w, q ∈ latticeSquare L

private theorem planeWalkInSquare_nil (L : ℕ) (p : Site) (w : PlaneWalk 0) :
    planeWalkInSquare L p w ↔ p ∈ latticeSquare L := by
  simp [planeWalkInSquare, planeWalkVertices]

private theorem planeWalkInSquare_cons {k L : ℕ} (p : Site) (i : Fin 8) (w : PlaneWalk k) :
    planeWalkInSquare L p (show PlaneWalk (k+1) from (i,w)) ↔
      p ∈ latticeSquare L ∧ planeWalkInSquare L (p + planeWalkStep i) w := by
  unfold planeWalkInSquare
  simp [planeWalkVertices]

private theorem planeWalkInSquare_start {k L : ℕ} {p : Site} {w : PlaneWalk k}
    (h : planeWalkInSquare L p w) : p ∈ latticeSquare L := by
  cases k with
  | zero => exact (planeWalkInSquare_nil L p w).mp h
  | succ k =>
    change Fin 8 × PlaneWalk k at w
    exact ((planeWalkInSquare_cons p w.1 w.2).mp h).1

theorem hamiltonian_apply_sum_planeWalkStep (α : ℝ) (t : Hoppings) (f : Plane) (p : Site) :
    hamiltonian α t f p =
      ∑ i : Fin 8, planeWalkStepWeight α t p i * f (p + planeWalkStep i) := by
  rw [hamiltonian_apply]
  simp [Fin.sum_univ_succ, planeWalkStepWeight, planeWalkStep, sub_eq_add_neg]
  ring

/-- Iterating the Hamiltonian gives its weighted finite walk expansion. -/
theorem hamiltonian_pow_apply_weighted_walks (α : ℝ) (t : Hoppings) (k : ℕ)
    (f : Plane) (p : Site) :
    ((hamiltonian α t)^k) f p =
      ∑ w : PlaneWalk k, planeWalkWeight α t p w * f (planeWalkEndpoint p w) := by
  induction k generalizing p with
  | zero =>
    change ((hamiltonian α t)^0) f p = ∑ _ : PUnit, 1 * f p
    simp
  | succ k ih =>
    rw [pow_succ']
    change hamiltonian α t (((hamiltonian α t)^k) f) p = _
    rw [hamiltonian_apply_sum_planeWalkStep]
    change _ = ∑ w : Fin 8 × PlaneWalk k, _
    rw [Fintype.sum_prod_type]
    simp_rw [ih, Finset.mul_sum, planeWalkWeight, planeWalkEndpoint, mul_assoc]

/-- Compression removes precisely the path contributions that touch a
vertex outside the square. Interior path weights and endpoints are unchanged. -/
theorem squareCompression_pow_apply_surviving_walks (α : ℝ) (t : Hoppings) (L k : ℕ)
    (f : Plane) (p : Site) (hp : p ∈ latticeSquare L) :
    ((squareCompression L (hamiltonian α t))^k) f p =
      ∑ w : PlaneWalk k, if planeWalkInSquare L p w then
        planeWalkWeight α t p w * f (planeWalkEndpoint p w) else 0 := by
  classical
  induction k generalizing p with
  | zero =>
    simp_rw [show ∀ w : PlaneWalk 0, planeWalkInSquare L p w from
      fun w => (planeWalkInSquare_nil L p w).2 hp, ite_true]
    change ((squareCompression L (hamiltonian α t))^0) f p = ∑ _ : PUnit, 1 * f p
    simp
  | succ k ih =>
    rw [pow_succ']
    change squareMask L (hamiltonian α t
      (squareMask L (((squareCompression L (hamiltonian α t))^k) f))) p = _
    rw [squareMask_apply_of_mem _ hp, hamiltonian_apply_sum_planeWalkStep]
    change _ = ∑ w : Fin 8 × PlaneWalk k, _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    simp only [planeWalkInSquare_cons, hp, true_and, planeWalkWeight, planeWalkEndpoint]
    let q := p + planeWalkStep i
    by_cases hq : q ∈ latticeSquare L
    · rw [squareMask_apply_of_mem _ hq, ih q hq, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w _
      by_cases hw : planeWalkInSquare L q w <;> simp [q] at hw ⊢ <;> simp [hw, mul_assoc]
    · rw [squareMask_apply_of_notMem _ hq, mul_zero]
      symm
      apply Finset.sum_eq_zero
      intro w _
      have hw : ¬ planeWalkInSquare L q w := fun h => hq (planeWalkInSquare_start h)
      simp [q] at hw ⊢
      simp [hw]

/-- A walk from a site at depth at least its length stays in the square. -/
theorem planeWalk_mem_square_of_interior {L k : ℕ} {p : Site}
    (hp : p ∈ squareInterior L k) (w : PlaneWalk k) : planeWalkInSquare L p w := by
  induction k generalizing p with
  | zero => exact (planeWalkInSquare_nil L p w).mpr (squareInterior_subset hp)
  | succ k ih =>
    change Fin 8 × PlaneWalk k at w
    refine (planeWalkInSquare_cons p w.1 w.2).2 ⟨squareInterior_subset hp, ih ?_ _⟩
    apply squareInterior_move hp
    · simp only [Prod.fst_add, add_sub_cancel_left]
      generalize w.1 = i
      fin_cases i <;> decide
    · simp only [Prod.snd_add, add_sub_cancel_left]
      generalize w.1 = i
      fin_cases i <;> decide

/-- The $(p,p)$ entry consists of the weighted words returning to $p$. -/
theorem plane_pow_diagonal_closed_walks (α : ℝ) (t : Hoppings) (k : ℕ) (p : Site) :
    ((hamiltonian α t)^k) (siteVector p) p =
      ∑ w ∈ Finset.univ.filter (fun w : PlaneWalk k => planeWalkEndpoint p w = p),
        planeWalkWeight α t p w := by
  classical
  rw [hamiltonian_pow_apply_weighted_walks, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro w _
  by_cases hw : planeWalkEndpoint p w = p <;> simp [siteVector, lp.single_apply, hw]

/-- The $(p,p)$ entry after deleting boundary bonds contains the same closed
walk contributions, but only when every visited vertex remains in the square. -/
theorem squareCompression_pow_diagonal_closed_walks
    (α : ℝ) (t : Hoppings) (L k : ℕ) (p : Site) (hp : p ∈ latticeSquare L) :
    ((squareCompression L (hamiltonian α t))^k) (siteVector p) p =
      ∑ w ∈ Finset.univ.filter (fun w : PlaneWalk k =>
        planeWalkEndpoint p w = p ∧ planeWalkInSquare L p w), planeWalkWeight α t p w := by
  classical
  rw [squareCompression_pow_apply_surviving_walks α t L k _ p hp, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro w _
  by_cases he : planeWalkEndpoint p w = p <;> by_cases hw : planeWalkInSquare L p w <;>
    simp [siteVector, lp.single_apply, he, hw]

/-- Interior diagonal entries agree term by term: no closed walk starting
here can meet an omitted bond in its allotted number of steps. -/
theorem squareCompression_pow_diagonal_of_interior (α : ℝ) (t : Hoppings)
    (L k : ℕ) (p : Site) (hp : p ∈ squareInterior L k) :
    ((squareCompression L (hamiltonian α t))^k) (siteVector p) p =
      ((hamiltonian α t)^k) (siteVector p) p := by
  classical
  rw [squareCompression_pow_diagonal_closed_walks α t L k p (squareInterior_subset hp),
    plane_pow_diagonal_closed_walks]
  simp_rw [planeWalk_mem_square_of_interior hp, and_true]

end WeightedWalks

/-- The diagonal of a plane power is constant, by its commutation with the
opposite-field translation sending the origin to the specified site. -/
theorem diagonal_plane_pow_eq_trace (α : ℝ) (t : Hoppings) (k : ℕ) (p : Site) :
    ((hamiltonian α t)^k) (siteVector p) p = originTrace ((hamiltonian α t)^k) := by
  let A := (hamiltonian α t)^k
  let V := magneticHop (-α) (-p)
  have h : A * V = V * A := ((hamiltonian_opposite_commute α t (-p)).pow_left k).eq
  have hdiag := congrArg (fun B : PlaneOperator => B origin p) h
  change A (V origin) p = V (A origin) p at hdiag
  change A (siteVector p) p = _
  rw [← opposite_hop_origin α p]
  change A (V origin) p = _
  have hd : determinant p (-p) = 0 := by
    simp only [determinant, Prod.fst_neg, Prod.snd_neg]
    ring
  rw [hdiag]
  change magneticHop (-α) (-p) (A origin) p = originTrace A
  simp [straightPhase, hd, originTrace_apply]
  rfl

open scoped BigOperators

/-- Enumerate the same finite square used in the compression. -/
def squareSites (L : ℕ) : Finset Site :=
  (Finset.Ico (0 : ℤ) (L : ℤ)) ×ˢ (Finset.Ico (0 : ℤ) (L : ℤ))

def squareInteriorSites (L k : ℕ) : Finset Site :=
  (Finset.Ico (k : ℤ) ((L : ℤ)-k)) ×ˢ (Finset.Ico (k : ℤ) ((L : ℤ)-k))

@[simp] theorem mem_squareSites {L : ℕ} {p : Site} :
    p ∈ squareSites L ↔ p ∈ latticeSquare L := by
  simp [squareSites, latticeSquare, and_assoc]

@[simp] theorem mem_squareInteriorSites {L k : ℕ} {p : Site} :
    p ∈ squareInteriorSites L k ↔ p ∈ squareInterior L k := by
  simp [squareInteriorSites, squareInterior, lt_sub_iff_add_lt, and_assoc]

@[simp] theorem card_squareSites (L : ℕ) : (squareSites L).card = L^2 := by
  simp [squareSites, Int.card_Ico, pow_two]

@[simp] theorem card_squareInteriorSites (L k : ℕ) :
    (squareInteriorSites L k).card = (L - 2*k)^2 := by
  have h : ((L : ℤ) - k - k).toNat = L - 2*k := by omega
  simp [squareInteriorSites, Int.card_Ico, h, pow_two]

theorem card_squareBoundary (L k : ℕ) :
    (squareSites L \ squareInteriorSites L k).card = L^2 - (L-2*k)^2 := by
  have hsub : squareInteriorSites L k ⊆ squareSites L :=
    fun _ hx => mem_squareSites.mpr (squareInterior_subset (mem_squareInteriorSites.mp hx))
  rw [Finset.card_sdiff_of_subset hsub, card_squareSites, card_squareInteriorSites]

private theorem diagonal_pow_norm_le (A : PlaneOperator) (k : ℕ) (p : Site) :
    ‖(A^k) (siteVector p) p‖ ≤ ‖A‖^k := by
  cases k with
  | zero => simp [siteVector]
  | succ k =>
    have hv : ‖siteVector p‖ = 1 := by
      rw [siteVector, lp.norm_single (by norm_num)]
      exact norm_one
    calc
      _ ≤ ‖(A^(k+1)) (siteVector p)‖ := lp.norm_apply_le_norm (by norm_num) _ _
      _ ≤ ‖A^(k+1)‖ * ‖siteVector p‖ := (A^(k+1)).le_opNorm _
      _ ≤ ‖A‖^(k+1) := by rw [hv, mul_one]; exact norm_pow_le' A (Nat.succ_pos k)

/-- Boundary estimate for the unnormalised diagonal sum of powers on a finite square:
only walks that start within `k` steps of the boundary can meet a removed bond (Appendix
A.3). -/
theorem square_power_diagonal_sum_bound (α : ℝ) (t : Hoppings) (L k : ℕ) :
    let H := hamiltonian α t
    let C := squareCompression L H
    ‖(∑ p ∈ squareSites L, (C^k) (siteVector p) p) -
      (L^2 : ℂ) * originTrace (H^k)‖ ≤
      (L^2 - (L - 2*k)^2 : ℕ) * (2 * ‖H‖^k) := by
  dsimp only
  let H := hamiltonian α t
  let C := squareCompression L H
  let S := squareSites L
  let I := squareInteriorSites L k
  let f : Site → ℂ := fun p => (C^k) (siteVector p) p - originTrace (H^k)
  have hconst : (∑ _p ∈ S, originTrace (H^k)) = (L^2 : ℂ) * originTrace (H^k) := by
    simp [S, nsmul_eq_mul]
  have hsum : ∑ p ∈ S, f p = ∑ p ∈ S \ I, f p := by
    symm
    apply Finset.sum_subset (Finset.sdiff_subset (s := S) (t := I))
    intro p hp hnp
    have hi : p ∈ I := by by_contra h; exact hnp (Finset.mem_sdiff.mpr ⟨hp,h⟩)
    change (C^k) (siteVector p) p - originTrace (H^k) = 0
    rw [squareCompression_pow_diagonal_of_interior α t L k p (mem_squareInteriorSites.mp hi),
      diagonal_plane_pow_eq_trace, sub_self]
  change ‖(∑ p ∈ S, (C^k) (siteVector p) p) - (L^2 : ℂ) * originTrace (H^k)‖ ≤ _
  rw [← hconst, ← Finset.sum_sub_distrib]
  change ‖∑ p ∈ S, f p‖ ≤ _
  rw [hsum]
  calc
    _ ≤ ∑ p ∈ S \ I, ‖f p‖ := norm_sum_le _ _
    _ ≤ ∑ _p ∈ S \ I, 2 * ‖H‖^k := by
      apply Finset.sum_le_sum
      intro p _
      have hC := diagonal_pow_norm_le C k p
      have hC' : ‖C‖^k ≤ ‖H‖^k := pow_le_pow_left₀ (norm_nonneg _) (norm_squareCompression_le L H) _
      have hH := diagonal_pow_norm_le H k p
      rw [show H = hamiltonian α t from rfl, diagonal_plane_pow_eq_trace] at hH
      calc
        ‖f p‖ ≤ ‖(C^k) (siteVector p) p‖ + ‖originTrace (H^k)‖ := norm_sub_le _ _
        _ ≤ 2 * ‖H‖^k := by linarith
    _ = _ := by simp [S, I, H, card_squareBoundary, nsmul_eq_mul]

/-- The normalised square traces of the powers `H^k` converge to the trace per site
`τ(H^k)` (Appendix A.3). -/
theorem tendsto_square_power_diagonal_average (α : ℝ) (t : Hoppings) (k : ℕ) :
    let H := hamiltonian α t
    Tendsto (fun L : ℕ =>
      (∑ p ∈ squareSites L, ((squareCompression L H)^k) (siteVector p) p) / (L^2 : ℂ))
      atTop (𝓝 (originTrace (H^k))) := by
  dsimp only
  let H := hamiltonian α t
  let B : ℝ := 2 * ‖H‖^k
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsmall : Tendsto (fun L : ℕ => (2 * (k : ℝ)) * (1 / (L : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 * (k : ℝ))
  have hbound : Tendsto (fun L : ℕ => (1 - (1 - (2 * (k : ℝ)) * (1 / (L : ℝ)))^2) * B)
      atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (((tendsto_const_nhds (x := (1 : ℝ))).sub hsmall).pow 2) |>.mul_const B
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ hbound
  filter_upwards [eventually_ge_atTop (max 1 (2*k))] with L hL
  have hL₁ : 1 ≤ L := (le_max_left ..).trans hL
  have hLk : 2*k ≤ L := (le_max_right ..).trans hL
  have hLr : 0 < (L : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hL₁)
  have hLr' : (L : ℝ) ≠ 0 := hLr.ne'
  have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hL₁).ne'
  let a : ℂ := ∑ p ∈ squareSites L, ((squareCompression L H)^k) (siteVector p) p
  let τ := originTrace (H^k)
  change ‖a / (L^2 : ℂ) - τ‖ ≤ (1 - (1 - (2 * (k : ℝ)) * (1 / (L : ℝ)))^2) * B
  have hq : a / (L^2 : ℂ) - τ = (a - (L^2 : ℂ) * τ) / (L^2 : ℂ) := by
    field_simp [hLc]
  have hnorm : ‖(L^2 : ℂ)‖ = (L : ℝ)^2 := by simp [norm_pow]
  rw [hq, norm_div, hnorm]
  have hb := square_power_diagonal_sum_bound α t L k
  have hn : ‖a - (L^2 : ℂ) * τ‖ ≤ ((L^2 - (L-2*k)^2 : ℕ) : ℝ) * B := hb
  refine (div_le_div_of_nonneg_right hn (by positivity)).trans ?_
  have hc : (((L^2 - (L-2*k)^2 : ℕ) : ℝ)) = (L : ℝ)^2 - ((L : ℝ) - 2*k)^2 := by
    rw [Nat.cast_sub (Nat.pow_le_pow_left (Nat.sub_le _ _) _), Nat.cast_pow, Nat.cast_pow,
      Nat.cast_sub hLk]
    push_cast
    rfl
  rw [hc]
  apply le_of_eq
  field_simp [hLr']

end ExtendedHarper
