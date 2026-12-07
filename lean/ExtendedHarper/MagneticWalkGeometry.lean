import ExtendedHarper.LandauGauge

/-! Straight hops in the Landau gauge and magnetic phases of walks (§2.1): the hop
`e^{-iwg₁g₂} U^{g₁} V^{g₂}`, the phase `e^{iw}` of a half triangle and `ω` of a unit
square, and cyclic invariance of closed walks. -/

noncomputable section
namespace ExtendedHarper

theorem landauHop_zero (α : ℝ) : landauHop α 0 = 1 := by
  ext f p
  change intMagneticPhase α (landauExponent 0 p) * f (p+0) = f p
  simp [landauExponent, intMagneticPhase]

theorem landauHop_mul (α : ℝ) (v u : Site) :
    landauHop α v * landauHop α u =
      intMagneticPhase α (determinant v u) • landauHop α (v+u) := by
  ext f p
  change intMagneticPhase α (landauExponent v p) *
    (intMagneticPhase α (landauExponent u (p+v)) * f ((p+v)+u)) =
    intMagneticPhase α (determinant v u) *
      (intMagneticPhase α (landauExponent (v+u) p) * f (p+(v+u)))
  rw [add_assoc, ← mul_assoc, ← mul_assoc, ← intMagneticPhase_add, ← intMagneticPhase_add]
  congr 2
  simp only [landauExponent, determinant, Prod.fst_add, Prod.snd_add]
  ring

def landauHopUnit (α : ℝ) (v : Site) : PlaneOperatorˣ where
  val := landauHop α v
  inv := landauHop α (-v)
  val_inv := by
    rw [landauHop_mul, add_neg_cancel, landauHop_zero]
    have h : determinant v (-v) = 0 := by simp only [determinant, Prod.fst_neg, Prod.snd_neg]; ring
    simp [h, intMagneticPhase]
  inv_val := by
    rw [landauHop_mul, neg_add_cancel, landauHop_zero]
    have h : determinant (-v) v = 0 := by simp only [determinant, Prod.fst_neg, Prod.snd_neg]; ring
    simp [h, intMagneticPhase]

def landauAxisUnits (α : ℝ) (east : Bool) : Multiplicative ℤ →* PlaneOperatorˣ where
  toFun k := landauHopUnit α (if east then (k.toAdd, 0) else (0, k.toAdd))
  map_one' := by
    apply Units.ext
    cases east <;> exact landauHop_zero α
  map_mul' a b := by
    apply Units.ext
    change landauHop α (if east then (a.toAdd+b.toAdd, 0) else (0,a.toAdd+b.toAdd)) =
      landauHop α (if east then (a.toAdd,0) else (0,a.toAdd)) *
        landauHop α (if east then (b.toAdd,0) else (0,b.toAdd))
    cases east <;> simp [landauHop_mul, determinant, intMagneticPhase]

/-- The straight Landau hop `e^{-iwg₁g₂} U^{g₁} V^{g₂}` of §2.1. -/
theorem landauHop_eq_axial_zpow (α : ℝ) (v : Site) :
    landauHop α v =
      intMagneticPhase α (-v.1*v.2) •
      ((((landauHopUnit α (1,0)) ^ v.1 : PlaneOperatorˣ) : PlaneOperator) *
        (((landauHopUnit α (0,1)) ^ v.2 : PlaneOperatorˣ) : PlaneOperator)) := by
  have he := (landauAxisUnits α true).map_zpow (Multiplicative.ofAdd 1) v.1
  have hn := (landauAxisUnits α false).map_zpow (Multiplicative.ofAdd 1) v.2
  change landauHopUnit α (v.1 • (1 : ℤ), 0) = landauHopUnit α (1,0) ^ v.1 at he
  change landauHopUnit α (0, v.2 • (1 : ℤ)) = landauHopUnit α (0,1) ^ v.2 at hn
  have he' : landauHopUnit α (v.1,0) = landauHopUnit α (1,0) ^ v.1 := by
    simpa [zsmul_eq_mul] using he
  have hn' : landauHopUnit α (0,v.2) = landauHopUnit α (0,1) ^ v.2 := by
    simpa [zsmul_eq_mul] using hn
  have he'' := congrArg (fun z : PlaneOperatorˣ => (z : PlaneOperator)) he'
  have hn'' := congrArg (fun z : PlaneOperatorˣ => (z : PlaneOperator)) hn'
  rw [← he'', ← hn'']
  change landauHop α v = _ • (landauHop α (v.1,0) * landauHop α (0,v.2))
  rw [landauHop_mul, smul_smul, ← intMagneticPhase_add]
  have hv : (v.1, (0 : ℤ)) + (0, v.2) = v := by ext <;> simp
  rw [hv]
  have hz : -v.1 * v.2 + determinant (v.1, 0) (0, v.2) = 0 := by
    simp only [determinant, mul_zero, sub_zero]; ring
  rw [hz]
  simp [intMagneticPhase]

/-- A directed path's integer shoelace sum: twice its signed area when closed. -/
def magneticWalkDoubleArea (p : Site) : List Site → ℤ
  | [] => 0
  | v :: vs => determinant p v + magneticWalkDoubleArea (p+v) vs

theorem magneticWalkDoubleArea_translate (p q : Site) (vs : List Site) :
    magneticWalkDoubleArea (p+q) vs =
      magneticWalkDoubleArea p vs + determinant q vs.sum := by
  induction vs generalizing p with
  | nil => simp [magneticWalkDoubleArea, determinant]
  | cons v vs ih =>
    simp only [magneticWalkDoubleArea, List.sum_cons]
    rw [show p+q+v = p+v+q by abel, ih]
    simp only [determinant, Prod.fst_add, Prod.snd_add]
    ring

theorem magneticWalkDoubleArea_append (p : Site) (xs ys : List Site) :
    magneticWalkDoubleArea p (xs++ys) =
      magneticWalkDoubleArea p xs + magneticWalkDoubleArea (p+xs.sum) ys := by
  induction xs generalizing p with
  | nil => simp [magneticWalkDoubleArea]
  | cons x xs ih =>
    simp only [List.cons_append, magneticWalkDoubleArea, List.sum_cons]
    rw [ih, add_assoc, add_assoc]

/-- A cyclic rotation of a closed walk changes neither its signed area nor phase. -/
theorem magneticWalkDoubleArea_rotate (p : Site) (xs ys : List Site)
    (h : (xs++ys).sum = 0) :
    magneticWalkDoubleArea p (xs++ys) = magneticWalkDoubleArea p (ys++xs) := by
  rw [List.sum_append] at h
  have hy : ys.sum = -xs.sum := by
    calc
      ys.sum = -xs.sum + (xs.sum + ys.sum) := by abel
      _ = -xs.sum := by rw [h, add_zero]
  rw [magneticWalkDoubleArea_append, magneticWalkDoubleArea_append,
    magneticWalkDoubleArea_translate, magneticWalkDoubleArea_translate]
  rw [hy]
  have hxy : determinant xs.sum (-xs.sum) = 0 := by
    simp only [determinant, Prod.fst_neg, Prod.snd_neg]; ring
  have hyx : determinant (-xs.sum) xs.sum = 0 := by
    simp only [determinant, Prod.fst_neg, Prod.snd_neg]; ring
  simp [hxy, hyx, add_comm]

/-- The phase on any list of straight hops is its shoelace phase. -/
theorem magneticWalk_apply (α : ℝ) (vs : List Site) (f : Plane) (p : Site) :
    (vs.map (magneticHop α)).prod f p =
      intMagneticPhase α (magneticWalkDoubleArea p vs) * f (p+vs.sum) := by
  induction vs generalizing p with
  | nil =>
    change f p = intMagneticPhase α 0 * f (p+0)
    simp [intMagneticPhase]
  | cons v vs ih =>
    change straightPhase α v p * ((vs.map (magneticHop α)).prod f (p+v)) =
      intMagneticPhase α (determinant p v + magneticWalkDoubleArea (p+v) vs) *
        f (p+(v+vs.sum))
    rw [ih, intMagneticPhase_add, add_assoc, mul_assoc]
    rfl

theorem magneticClosedWalk_eq_phase (α : ℝ) (vs : List Site) (h : vs.sum = 0) :
    (vs.map (magneticHop α)).prod =
      intMagneticPhase α (magneticWalkDoubleArea 0 vs) • (1 : PlaneOperator) := by
  ext f p
  rw [magneticWalk_apply]
  change _ = intMagneticPhase α (magneticWalkDoubleArea 0 vs) * f p
  have ht := magneticWalkDoubleArea_translate 0 p vs
  simp [h, determinant] at ht
  rw [h, add_zero, ht]

/-- Counterclockwise triangles of area one half have phase exp(i π α). -/
theorem magneticHalfTriangle_phase (α : ℝ) (u v : Site) (h : determinant u v = 1) :
    magneticHop α u * magneticHop α v * magneticHop α (-(u+v)) =
      intMagneticPhase α 1 • (1 : PlaneOperator) := by
  rw [magneticHop_mul]
  have hsm (z : ℂ) (A B : PlaneOperator) : (z • A) * B = z • (A * B) := by
    ext f p
    rfl
  rw [hsm, magneticHop_mul_neg]
  change intMagneticPhase α (determinant u v) • (1 : PlaneOperator) = _
  rw [h]

/-- The positively oriented unit square has phase exp(2 i π α). -/
theorem magneticUnitSquare_phase (α : ℝ) :
    ([((1 : ℤ), (0 : ℤ)), (0,1), (-1,0), (0,-1)].map (magneticHop α)).prod =
      intMagneticPhase α 2 • (1 : PlaneOperator) := by
  rw [magneticClosedWalk_eq_phase α _ (by norm_num [Prod.mk_add_mk])]
  norm_num [magneticWalkDoubleArea, determinant, Prod.mk_add_mk]

/-- Only closed walks contribute to the origin matrix entry, and their phase
is invariant under rotating the starting edge. -/
theorem magneticWalk_origin_cyclic (α : ℝ) (xs ys : List Site) :
    ((xs++ys).map (magneticHop α)).prod origin (0,0) =
      ((ys++xs).map (magneticHop α)).prod origin (0,0) := by
  rw [magneticWalk_apply, magneticWalk_apply]
  change _ * origin (0+(xs++ys).sum) = _ * origin (0+(ys++xs).sum)
  have hs : (ys++xs).sum = (xs++ys).sum := by simp [List.sum_append, add_comm]
  rw [hs, zero_add]
  by_cases h : (xs++ys).sum = 0
  · rw [magneticWalkDoubleArea_rotate (0,0) xs ys h]
  · have h0 : origin (xs++ys).sum = 0 := by
      change (xs++ys).sum ≠ ((0,0) : Site) at h
      exact lp.single_apply_ne 2 (0,0) _ h
    simp [h0]

end ExtendedHarper
