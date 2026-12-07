import ExtendedHarper.JacobiSiteMeasure
import ExtendedHarper.RestoringParameters
import ExtendedHarper.IrrationalReflection

/-! Removing the axial signs (Theorem 4.1, Step 3, case i) without changing either
diagonal. The site gauge is `η_y^n η_x^m` and the energy sign is `η_x η_y`. -/

noncomputable section

namespace ExtendedHarper
open MeasureTheory Set

/-- The sign convention is positive at zero. -/
def axialSign (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

private theorem axialSign_sq (x : ℝ) : axialSign x * axialSign x = 1 := by
  unfold axialSign
  split <;> norm_num

private theorem axialSign_norm (x : ℝ) : ‖(axialSign x : ℂ)‖ = 1 := by
  unfold axialSign
  split <;> norm_num

private theorem axialSign_mul_abs (x : ℝ) : axialSign x * |x| = x := by
  by_cases h : 0 ≤ x
  · simp [axialSign, h, abs_of_nonneg h]
  · have hn := le_of_not_ge h
    simp [axialSign, h, abs_of_nonpos hn]

private theorem axialSign_ne_zero (x : ℝ) : (axialSign x : ℂ) ≠ 0 := by
  exact norm_ne_zero_iff.mp (by rw [axialSign_norm]; exact one_ne_zero)

/-- The scalar sign by which the operator and energy must be multiplied. -/
def axialEnergySign (t : Hoppings) : ℝ := axialSign t.east * axialSign t.north

def axialPositiveHops (t : Hoppings) : Hoppings :=
  ⟨|t.east|, |t.north|, t.southeast, t.northeast⟩

private def axialSitePhase (t : Hoppings) (p : Site) : ℂ :=
  (axialSign t.north : ℂ)^p.1 * (axialSign t.east : ℂ)^p.2

private theorem axialSitePhase_norm (t : Hoppings) (p : Site) :
    ‖axialSitePhase t p‖ = 1 := by
  rw [axialSitePhase, Complex.norm_mul, norm_zpow, norm_zpow,
    axialSign_norm, axialSign_norm, one_zpow, one_zpow, one_mul]

private theorem axialSitePhase_add (t : Hoppings) (p v : Site) :
    axialSitePhase t (p+v) = axialSitePhase t p * axialSitePhase t v := by
  simp only [axialSitePhase, Prod.fst_add, Prod.snd_add,
    zpow_add₀ (axialSign_ne_zero t.north), zpow_add₀ (axialSign_ne_zero t.east)]
  ring

private theorem axialSitePhase_zero (t : Hoppings) : axialSitePhase t 0 = 1 := by
  simp [axialSitePhase]

private theorem axialSitePhase_sq (t : Hoppings) (p : Site) :
    axialSitePhase t p * axialSitePhase t p = 1 := by
  have hx : (axialSign t.east : ℂ)*(axialSign t.east : ℂ) = 1 := by
    exact_mod_cast axialSign_sq t.east
  have hy : (axialSign t.north : ℂ)*(axialSign t.north : ℂ) = 1 := by
    exact_mod_cast axialSign_sq t.north
  unfold axialSitePhase
  rw [mul_mul_mul_comm, ← mul_zpow, ← mul_zpow, hx, hy, one_zpow, one_zpow, one_mul]

private theorem axialSitePhase_neg (t : Hoppings) (p : Site) :
    axialSitePhase t (-p) = axialSitePhase t p := by
  have h := axialSitePhase_add t (-p) p
  rw [neg_add_cancel, axialSitePhase_zero] at h
  calc
    _ = axialSitePhase t (-p) *
          (axialSitePhase t p * axialSitePhase t p) := by
      rw [axialSitePhase_sq, mul_one]
    _ = axialSitePhase t p := by rw [← mul_assoc, ← h, one_mul]

/-- The precise diagonal site gauge at fixed flux; it is an involution. -/
def axialGauge (t : Hoppings) : Plane →ₗ[ℂ] Plane :=
  twistedShiftLinear (Equiv.refl Site) (axialSitePhase t) (axialSitePhase_norm t)

@[simp] theorem axialGauge_apply (t : Hoppings) (f : Plane) (p : Site) :
    axialGauge t f p = axialSitePhase t p * f p := rfl

theorem axialGauge_origin (t : Hoppings) : axialGauge t origin = origin := by
  ext p
  by_cases h : p = (0,0)
  · subst p
    simp [origin, axialSitePhase]
  · simp [origin, h]

/-- Exact plane Hamiltonian intertwining: the reflection sign changes the
energy, while both diagonals are preserved in the target hopping tuple. -/
theorem axialGauge_hamiltonian (α : ℝ) (t : Hoppings) (f : Plane) :
    axialGauge t (((axialEnergySign t : ℝ) : ℂ) • hamiltonian α t f) =
      hamiltonian α (axialPositiveHops t) (axialGauge t f) := by
  ext p
  change axialSitePhase t p * ((axialEnergySign t : ℂ) * hamiltonian α t f p) =
    hamiltonian α (axialPositiveHops t) (axialGauge t f) p
  rw [hamiltonian_apply, hamiltonian_apply]
  simp only [axialPositiveHops, axialGauge_apply, sub_eq_add_neg,
    axialSitePhase_add, axialSitePhase_neg]
  have hx : axialSitePhase t (1,0) = (axialSign t.north : ℂ) := by
    simp [axialSitePhase]
  have hy : axialSitePhase t (0,1) = (axialSign t.east : ℂ) := by
    simp [axialSitePhase]
  have hc : axialSitePhase t (1,-1) = (axialEnergySign t : ℂ) := by
    have hz : (axialSign t.east : ℂ)⁻¹ = (axialSign t.east : ℂ) := by
      unfold axialSign
      split <;> norm_num
    simp [axialSitePhase, axialEnergySign, hz, mul_comm]
  have hd : axialSitePhase t (1,1) = (axialEnergySign t : ℂ) := by
    simp [axialSitePhase, axialEnergySign, mul_comm]
  rw [hx,hy,hc,hd]
  simp only [axialEnergySign, Complex.ofReal_mul]
  have hex : (axialSign t.east : ℂ) * (|t.east| : ℝ) = (t.east : ℂ) := by
    exact_mod_cast axialSign_mul_abs t.east
  have hny : (axialSign t.north : ℂ) * (|t.north| : ℝ) = (t.north : ℂ) := by
    exact_mod_cast axialSign_mul_abs t.north
  rw [← hex, ← hny]
  have hx' : (axialSign t.east : ℂ) ^ 2 = 1 := by
    rw [pow_two]
    exact_mod_cast axialSign_sq t.east
  have hy' : (axialSign t.north : ℂ) ^ 2 = 1 := by
    rw [pow_two]
    exact_mod_cast axialSign_sq t.north
  ring_nf
  simp [hx',hy']

/-- Scaling a bounded self-adjoint plane operator scales its site spectral
probability by the same factor. This includes a negative energy reflection. -/
theorem siteEnergyMeasure_smul (A : PlaneOperator) (hA : IsSelfAdjoint A)
    (q : ℝ) (hB : IsSelfAdjoint (q • A)) :
    siteEnergyMeasure (q • A) hB = Measure.map (fun e : ℝ => q*e) (siteEnergyMeasure A hA) := by
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  let g : ℝ → ℝ := f
  have hg : Continuous g := f.continuous
  change (∫ e, g e ∂siteEnergyMeasure (q • A) hB) =
    ∫ e, g e ∂Measure.map (fun e : ℝ => q*e) (siteEnergyMeasure A hA)
  have hq : Continuous (fun e : ℝ => q*e) := continuous_const.mul continuous_id
  rw [MeasureTheory.integral_map hq.measurable.aemeasurable (f := g) hg.aestronglyMeasurable,
    integral_siteEnergyMeasure_continuous _ hB g hg]
  change siteMeanReal (cfc g (q • A)) =
    ∫ e, (g ∘ fun e : ℝ => q*e) e ∂siteEnergyMeasure A hA
  rw [integral_siteEnergyMeasure_continuous _ hA _ (hg.comp hq)]
  exact congrArg siteMeanReal (cfc_comp_const_mul q g A hg.continuousOn hA).symm

private theorem axialGauge_operator (α : ℝ) (t : Hoppings) (f : Plane) :
    axialGauge t ((axialEnergySign t • hamiltonian α t) f) =
      hamiltonian α (axialPositiveHops t) (axialGauge t f) :=
  axialGauge_hamiltonian α t f

private theorem axialGauge_power (α : ℝ) (t : Hoppings) (n : ℕ) (f : Plane) :
    axialGauge t (((axialEnergySign t • hamiltonian α t)^n) f) =
      ((hamiltonian α (axialPositiveHops t))^n) (axialGauge t f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ']
    change axialGauge t ((axialEnergySign t • hamiltonian α t)
      (((axialEnergySign t • hamiltonian α t)^n) f)) =
      hamiltonian α (axialPositiveHops t)
        (((hamiltonian α (axialPositiveHops t))^n) (axialGauge t f))
    rw [axialGauge_operator, ih]

/-- The sign-normalized lattice has the energy-reflected site probability
of the original lattice, and not in general the same unreflected measure. -/
theorem axialGauge_siteEnergyMeasure (α : ℝ) (t : Hoppings) :
    siteEnergyMeasure (hamiltonian α (axialPositiveHops t))
      (hamiltonian_selfAdjoint α (axialPositiveHops t)) =
    Measure.map (fun E : ℝ => axialEnergySign t * E)
      (siteEnergyMeasure (hamiltonian α t) (hamiltonian_selfAdjoint α t)) := by
  have hA : IsSelfAdjoint (axialEnergySign t • hamiltonian α t) := by
    change IsSelfAdjoint ((axialEnergySign t : ℂ) • hamiltonian α t)
    exact (show IsSelfAdjoint (axialEnergySign t : ℂ) by simp [isSelfAdjoint_iff]).smul
      (hamiltonian_selfAdjoint α t)
  rw [← siteEnergyMeasure_smul _ (hamiltonian_selfAdjoint α t) _ hA]
  apply planeSiteMeasure_eq_of_moments
  intro n
  have h := congrArg (fun v : Plane => (v (0,0)).re) (axialGauge_power α t n origin)
  have h0 : axialSitePhase t (0,0) = 1 := axialSitePhase_zero t
  simpa only [originTrace_apply, axialGauge_apply, h0, one_mul,
    axialGauge_origin] using h.symm

theorem axialEnergySign_mul_self (t : Hoppings) :
    axialEnergySign t * axialEnergySign t = 1 := by
  rw [axialEnergySign, mul_mul_mul_comm, axialSign_sq, axialSign_sq, one_mul]

/-- The surviving north hop fixes the energy unit. The north coefficient is
then one, and the displayed three Jacobi bond coefficients are normalized
using the same positive denominator. -/
def axialUnitHops (t : Hoppings) : Hoppings :=
  ⟨|t.east|/|t.north|, |t.north|/|t.north|, t.southeast/|t.north|, t.northeast/|t.north|⟩

theorem axialUnitHops_hamiltonian (α : ℝ) (t : Hoppings) :
    hamiltonian α (axialUnitHops t) =
      (|t.north|)⁻¹ • hamiltonian α (axialPositiveHops t) := by
  ext f p
  rw [hamiltonian_apply]
  change _ = (((|t.north| : ℝ)⁻¹ : ℝ) : ℂ) * hamiltonian α (axialPositiveHops t) f p
  rw [Complex.ofReal_inv, hamiltonian_apply]
  simp only [axialUnitHops, axialPositiveHops, div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_inv]
  ring

theorem axialUnitHops_siteEnergyMeasure (α : ℝ) (t : Hoppings) :
    siteEnergyMeasure (hamiltonian α (axialUnitHops t))
      (hamiltonian_selfAdjoint α (axialUnitHops t)) =
    Measure.map (fun E : ℝ => (axialEnergySign t * E)/|t.north|)
      (siteEnergyMeasure (hamiltonian α t) (hamiltonian_selfAdjoint α t)) := by
  have hB : IsSelfAdjoint ((|t.north|)⁻¹ • hamiltonian α (axialPositiveHops t)) :=
    (axialUnitHops_hamiltonian α t) ▸ hamiltonian_selfAdjoint α (axialUnitHops t)
  have ht : ∀ (A B : PlaneOperator) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B),
      A = B → siteEnergyMeasure A hA = siteEnergyMeasure B hB := by
    intro A B hA hB h
    subst B
    rfl
  rw [ht _ _ (hamiltonian_selfAdjoint α _) hB (axialUnitHops_hamiltonian α t),
    siteEnergyMeasure_smul _ (hamiltonian_selfAdjoint α _) _ hB,
    axialGauge_siteEnergyMeasure, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext E
  simp [div_eq_mul_inv, mul_comm]

end ExtendedHarper
