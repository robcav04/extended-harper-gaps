import ExtendedHarper.ContinuousCircleDFZPhase
import ExtendedHarper.EastwardSuspensionDrift

/-! The true DFZ suspension for a continuous circle Jacobi family. The
phase path is glued across its time-one seam, producing both a map on
the suspension torus and a real-valued lift on its covering plane. -/

noncomputable section
namespace ExtendedHarper
open Set Filter Topology Metric
local notation "𝕋" => AddCircle PhasePeriod
local notation "𝕋₁" => AddCircle (1 : ℝ)
set_option maxHeartbeats 1200000

private def dfzCircleHomeomorph : 𝕋₁ ≃ₜ Circle :=
  AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)

private theorem dfz_unitPhase_continuous : Continuous unitPhase :=
  (AddCircle.continuous_mk' PhasePeriod).comp (continuous_const.mul continuous_id)

private theorem dfz_unitPhase_periodic (x : ℝ) : unitPhase (x+1) = unitPhase x := by
  unfold unitPhase
  rw [mul_add,mul_one,AddCircle.coe_add_period]

private theorem dfz_unitPhase_rotate (α x : ℝ) :
    unitPhase (x+α) = unitPhase x+longitudinalRotation α 1 := by
  simp [unitPhase,mul_add,PhasePeriod,longitudinalRotation]

variable (α : ℝ) (a b : C(𝕋, ℝ)) (E : ℝ)
variable (ha : ∀ φ, 0 ≤ a φ)
variable (hE : ∀ φ, (E : ℂ) ∉ spectrum ℂ (continuousCircleJacobi α a b φ))

/-- The local projective value expressed in the additive unit circle. -/
def continuousCircleDFZStrip (z : ℝ × ℝ) : 𝕋₁ :=
  if h : z.2 ∈ Icc (0 : ℝ) 1 then
    dfzCircleHomeomorph.symm
      ⟨continuousCircleDFZLocalValue α a b E (unitPhase z.1,z.2),
        mem_sphere_zero_iff_norm.mpr (continuousCircleDFZLocalValue_norm α a b E ha hE _ h)⟩
  else 0

theorem continuousCircleDFZStrip_continuous :
    ContinuousOn (continuousCircleDFZStrip α a b E ha hE) (Set.univ ×ˢ Icc (0 : ℝ) 1) := by
  let G := fun z : ℝ × ℝ => (unitPhase z.1,z.2)
  let S : Set (ℝ × ℝ) := Set.univ ×ˢ Icc (0 : ℝ) 1
  have hG : Continuous G := (dfz_unitPhase_continuous.comp continuous_fst).prodMk continuous_snd
  have hmap : MapsTo G S (Set.univ ×ˢ Icc (0 : ℝ) 1) := fun z hz => ⟨mem_univ _,hz.2⟩
  have hV := (continuousCircleDFZLocalValue_continuous α a b E ha hE).comp hG.continuousOn hmap
  let P : S → Circle := fun z =>
    ⟨continuousCircleDFZLocalValue α a b E (G z),
      mem_sphere_zero_iff_norm.mpr (continuousCircleDFZLocalValue_norm α a b E ha hE _ z.property.2)⟩
  have hp : Continuous P := continuousOn_iff_continuous_domRestrict.mp hV |>.subtype_mk _
  apply continuousOn_iff_continuous_domRestrict.mpr
  have hH := dfzCircleHomeomorph.symm.continuous.comp hp
  convert hH using 1
  funext z
  simp only [Set.domRestrict_apply,continuousCircleDFZStrip,dite_eq_left z.property.2,P,G]
  rfl

theorem continuousCircleDFZStrip_seam (x : ℝ) :
    continuousCircleDFZStrip α a b E ha hE (x,1) =
      continuousCircleDFZStrip α a b E ha hE (x+α,0) := by
  simp only [continuousCircleDFZStrip,dite_eq_left (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩),
    dite_eq_left (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩),dfz_unitPhase_rotate]
  congr 1
  exact Subtype.ext (continuousCircleDFZLocalValue_at_one α a b E hE (unitPhase x))

theorem continuousCircleDFZStrip_periodic (x u : ℝ) :
    continuousCircleDFZStrip α a b E ha hE (x+1,u) =
      continuousCircleDFZStrip α a b E ha hE (x,u) := by
  by_cases h : u ∈ Icc (0 : ℝ) 1 <;> simp [continuousCircleDFZStrip,h,dfz_unitPhase_periodic]

/-- Circle-valued DFZ map on the covering plane in suspension
coordinates. It is invariant under the two deck translations. -/
def continuousCircleDFZSuspend : ℝ × ℝ → 𝕋₁ :=
  circleSuspensionExtend α (continuousCircleDFZStrip α a b E ha hE)

theorem continuousCircleDFZSuspend_continuous :
    Continuous (continuousCircleDFZSuspend α a b E ha hE) :=
  circleSuspensionExtend_continuous α _ (continuousCircleDFZStrip_continuous α a b E ha hE)
    (continuousCircleDFZStrip_seam α a b E ha hE)

theorem continuousCircleDFZSuspend_periodic (x t : ℝ) :
    continuousCircleDFZSuspend α a b E ha hE (x+1,t) =
      continuousCircleDFZSuspend α a b E ha hE (x,t) :=
  circleSuspensionExtend_periodic α _ (continuousCircleDFZStrip_periodic α a b E ha hE) x t

theorem continuousCircleDFZSuspend_flow (x t : ℝ) :
    continuousCircleDFZSuspend α a b E ha hE (x,t+1) =
      continuousCircleDFZSuspend α a b E ha hE (x+α,t) :=
  circleSuspensionExtend_flow α _ x t

theorem continuousCircleDFZSuspend_on_strip (x : ℝ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    continuousCircleDFZSuspend α a b E ha hE (x,u) =
      continuousCircleDFZStrip α a b E ha hE (x,u) := by
  unfold continuousCircleDFZSuspend
  have hh : u ∈ Icc ((0 : ℤ) : ℝ) (((0 : ℤ) : ℝ)+1) := by simpa using hu
  simpa only [Int.cast_zero,zero_mul,add_zero,sub_zero] using
    circleSuspensionExtend_on_strip α _ (continuousCircleDFZStrip_seam α a b E ha hE) 0 (x,u) hh

/-- The global suspension map in complex unit-circle coordinates. -/
def continuousCircleDFZLambda (z : ℝ × ℝ) : ℂ :=
  dfzCircleHomeomorph (continuousCircleDFZSuspend α a b E ha hE z)

theorem continuousCircleDFZLambda_continuous :
    Continuous (continuousCircleDFZLambda α a b E ha hE) :=
  continuous_subtype_val.comp (dfzCircleHomeomorph.continuous.comp
    (continuousCircleDFZSuspend_continuous α a b E ha hE))

theorem continuousCircleDFZLambda_norm (z : ℝ × ℝ) :
    ‖continuousCircleDFZLambda α a b E ha hE z‖ = 1 :=
  Circle.norm_coe _

theorem continuousCircleDFZLambda_on_phase (x : ℝ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    continuousCircleDFZLambda α a b E ha hE (x,u) =
      continuousCircleDFZLocalValue α a b E (unitPhase x,u) := by
  unfold continuousCircleDFZLambda
  rw [continuousCircleDFZSuspend_on_strip α a b E ha hE x hu]
  simp only [continuousCircleDFZStrip,dite_eq_left hu]
  exact congrArg (fun c : Circle => (c : ℂ)) (dfzCircleHomeomorph.apply_symm_apply _)

theorem fourier_continuousCircleDFZStrip (x : ℝ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    fourier 1 (continuousCircleDFZStrip α a b E ha hE (x,u)) =
      continuousCircleDFZLocalValue α a b E (unitPhase x,u) := by
  unfold continuousCircleDFZStrip
  rw [dite_eq_left hu, fourier_apply,one_zsmul,← AddCircle.homeomorphCircle_apply
    (one_ne_zero : (1 : ℝ) ≠ 0)]
  exact congrArg (fun y : Circle => (y : ℂ)) (dfzCircleHomeomorph.apply_symm_apply _)

theorem dfz_unitPhase_longitudinal (x : ℝ) (j : ℤ) :
    unitPhase (x+(j : ℝ)*α) = unitPhase x+longitudinalRotation α j := by
  unfold unitPhase longitudinalRotation PhasePeriod
  rw [← AddCircle.coe_add]
  congr 1
  ring

/-- At any integer time, the glued suspension path is the projective
interpolation computed from the coefficients and unstable data at the
corresponding index in the original Jacobi row. -/
theorem fourier_continuousCircleDFZSuspend_strip (x : ℝ) (j : ℤ) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) :
    let φ := unitPhase x
    let A := continuousCircleSample α a φ
    let B := continuousCircleSample α b φ
    let W := rowUnstableData (continuousCircleJacobi α a b φ) E j
    fourier 1 (continuousCircleDFZSuspend α a b E ha hE (x,(j : ℝ)+u)) =
      realProjectiveValue ((jacobiSuspensionMatrix E (B j) (A (j-1)) (A j) u).mulVec W) := by
  dsimp only
  unfold continuousCircleDFZSuspend
  rw [circleSuspensionExtend_on_strip α _ (continuousCircleDFZStrip_seam α a b E ha hE) j _
    (show (j : ℝ)+u ∈ Icc (j : ℝ) ((j : ℝ)+1) from by
      exact ⟨by linarith [hu.1],by linarith [hu.2]⟩)]
  simp only [add_sub_cancel_left]
  rw [fourier_continuousCircleDFZStrip α a b E ha hE _ hu,dfz_unitPhase_longitudinal]
  have hshift := rowUnstableData_shift (hE (unitPhase x)) (hE (unitPhase x+longitudinalRotation α j)) j
    (continuousCircleJacobi_rotate_apply α a b (unitPhase x) j) 0
  simp only [continuousCircleDFZLocalValue,continuousCircleDFZMatrix,continuousCircleSample_rotate,hshift,
    zero_add,show -1+j = j-1 by ring]

/-- The global real-valued lift has the integer-time winding
(n+malpha), with a uniform bounded error. -/
theorem continuousCircleDFZSuspend_drift :
    ∃ g : ℝ × ℝ → ℝ, Continuous g ∧
      (∀ z, (g z : 𝕋₁) = continuousCircleDFZSuspend α a b E ha hE z) ∧
      ∃ n m : ℤ, ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, ∀ N : ℕ,
        |g (x,N)-g (x,0)-(N : ℝ)*((n : ℝ)+(m : ℝ)*α)| ≤ B :=
  circleSuspension_drift α _ (continuousCircleDFZSuspend_continuous α a b E ha hE)
    (continuousCircleDFZSuspend_periodic α a b E ha hE)
    (continuousCircleDFZSuspend_flow α a b E ha hE)

/-- Express the cover map in rectangular torus coordinates rather
than suspension coordinates. -/
private def dfzTorusPlane (x t : ℝ) : 𝕋₁ :=
  continuousCircleDFZSuspend α a b E ha hE (x-t*α,t)

private theorem dfzTorusPlane_periodic_x (t : ℝ) :
    Function.Periodic (fun x => dfzTorusPlane α a b E ha hE x t) 1 := by
  intro x
  simp only [dfzTorusPlane,show x+1-t*α = (x-t*α)+1 by ring]
  exact continuousCircleDFZSuspend_periodic α a b E ha hE (x-t*α) t

private theorem dfzTorusPlane_periodic_t (x : ℝ) :
    Function.Periodic (dfzTorusPlane α a b E ha hE x) 1 := by
  intro t
  simp only [dfzTorusPlane,continuousCircleDFZSuspend_flow]
  rw [show x-(t+1)*α+α = x-t*α by ring]

private theorem dfzTorusPlane_lift_periodic (x : 𝕋₁) :
    Function.Periodic (fun t => (dfzTorusPlane_periodic_x α a b E ha hE t).lift x) 1 := by
  obtain ⟨s,rfl⟩ := QuotientAddGroup.mk_surjective x
  intro t
  simpa only [Function.Periodic.lift_coe] using dfzTorusPlane_periodic_t α a b E ha hE s t

/-- The DFZ angle map descends to the actual torus after shearing by
the rotation number. This statement does not replace the singular seams
with a nonvanishing approximation. -/
def continuousCircleDFZTorus (z : 𝕋₁ × 𝕋₁) : 𝕋₁ :=
  (dfzTorusPlane_lift_periodic α a b E ha hE z.1).lift z.2

theorem continuousCircleDFZTorus_repr (x t : ℝ) :
    continuousCircleDFZTorus α a b E ha hE ((x : 𝕋₁),(t : 𝕋₁)) =
      continuousCircleDFZSuspend α a b E ha hE (x-t*α,t) := by
  simp only [continuousCircleDFZTorus,Function.Periodic.lift_coe,dfzTorusPlane]

theorem continuousCircleDFZTorus_continuous :
    Continuous (continuousCircleDFZTorus α a b E ha hE) := by
  have hquot : IsOpenQuotientMap ((↑) : ℝ → 𝕋₁) :=
    ⟨QuotientAddGroup.mk_surjective, AddCircle.continuous_mk' 1,
      QuotientAddGroup.isOpenMap_coe⟩
  apply (hquot.prodMap hquot).isQuotientMap.continuous_iff.mpr
  have hmap : Continuous (fun z : ℝ × ℝ => (z.1-z.2*α,z.2)) := by fun_prop
  have hc := (continuousCircleDFZSuspend_continuous α a b E ha hE).comp hmap
  simpa only [Function.comp_def, Prod.map,continuousCircleDFZTorus_repr] using hc

/-- The two constructions agree exactly on the Harper specialization,
including the chosen value in the complementary part of the cover strip. -/
theorem continuousCircleDFZStrip_eastward (α : ℝ) (hα : Irrational α)
    (t : Hoppings) (E : ℝ) (hE : (E : ℂ) ∉ spectrum ℂ (hamiltonian α t))
    (z : ℝ × ℝ) :
    continuousCircleDFZStrip α (eastwardCircleBondSample α t) (eastwardCircleSiteSample α t) E
      (fun φ => show 0 ≤ ‖eastwardBond α t φ 0‖ from norm_nonneg _) (fun φ => by
        rw [continuousCircleJacobi_eastward,eastwardModulusRow_spectrum α hα]
        exact hE) z =
      dfzStripTest α hα t E hE z := by
  unfold continuousCircleDFZStrip dfzStripTest
  split_ifs with hz
  · unfold dfzCircleHomeomorph
    congr 1
    exact Subtype.ext (continuousCircleDFZLocalValue_eastward α t E _)
  · rfl

#print axioms continuousCircleDFZSuspend_drift
#print axioms continuousCircleDFZLambda_on_phase
#print axioms continuousCircleDFZTorus_continuous
end ExtendedHarper
