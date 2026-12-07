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

end ExtendedHarper
