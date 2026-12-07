import Mathlib.Topology.Instances.Irrational
import ExtendedHarper.QuadrantResponse
import ExtendedHarper.FluxSiteContinuity
import ExtendedHarper.GapCriticalBranch

/-! Proposition 5.1, Step 3: the two-energy pairing, and the axis balance for powers at
every real flux by continuity of the finite walk coefficients. -/

noncomputable section
namespace ExtendedHarper

open scoped InnerProductSpace Polynomial
open Filter Set Topology

private theorem axisMagneticPhase_distinct {α : ℝ} (hα : Irrational α) {k : ℤ} (hk : k ≠ 0) :
    axisMagneticPhase α k ≠ axisMagneticPhase (-α) k := by
  intro he
  have h := congrArg Complex.im he
  unfold axisMagneticPhase at h
  rw [Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im,
    show Real.pi * (-α) * (k : ℝ) = -(Real.pi * α * (k : ℝ)) by ring, Real.sin_neg] at h
  have hs : Real.sin (Real.pi * α * (k : ℝ)) = 0 := by linarith
  obtain ⟨a, ha⟩ := Real.sin_eq_zero_iff.mp hs
  apply hα
  refine ⟨(a : ℚ) / (k : ℚ), ?_⟩
  rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast]
  apply (div_eq_iff (Int.cast_ne_zero.mpr hk)).mpr
  apply (mul_right_cancel₀ Real.pi_ne_zero)
  linarith only [ha, show α * (k : ℝ) * Real.pi = Real.pi * α * (k : ℝ) by ring]

theorem reverseField_power_response (α : ℝ) (t : Hoppings) (n : ℕ) :
    hamiltonian (-α) t (((hamiltonian α t) ^ n) origin) =
      hamiltonian α t (((hamiltonian α t) ^ n) origin) := by
  simpa only [pow_succ',mul_apply_eq_comp,(reverseField_power_origin_real α t n).1] using
    (reverseField_power_origin_real α t (n+1)).1

private theorem axis_power_cancel {α : ℝ} (hα : Irrational α) {k : ℤ} (hk : k ≠ 0)
    (z p q : ℂ)
    (he : z + axisMagneticPhase (-α) k * p + axisMagneticPhase α k * q =
      z + axisMagneticPhase α k * p + axisMagneticPhase (-α) k * q) : p = q := by
  have hz : (axisMagneticPhase α k - axisMagneticPhase (-α) k) * (p - q) = 0 := by
    linear_combination -he
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left
    (sub_ne_zero.mpr (axisMagneticPhase_distinct hα hk)))

theorem horizontal_axis_balance_power (α : ℝ) (t : Hoppings) (n : ℕ) {k : ℤ} (hk : k ≠ 0) :
    let f := ((hamiltonian α t) ^ n) origin
    aboveAxisForce t f k = belowAxisForce t f k := by
  let f (a : ℝ) := ((hamiltonian a t) ^ n) origin
  have ha : Continuous (fun a => aboveAxisForce t (f a) k) :=
    ((continuous_const.mul (continuous_flux_pow_apply t n _)).add
      (continuous_const.mul (continuous_flux_pow_apply t n _))).add
      (continuous_const.mul (continuous_flux_pow_apply t n _))
  have hb : Continuous (fun a => belowAxisForce t (f a) k) :=
    ((continuous_const.mul (continuous_flux_pow_apply t n _)).add
      (continuous_const.mul (continuous_flux_pow_apply t n _))).add
      (continuous_const.mul (continuous_flux_pow_apply t n _))
  refine congrFun (Continuous.ext_on dense_irrational ha hb ?_) α
  intro a ha
  have he := congrArg (fun v : Plane => v (k, 0)) (reverseField_power_response a t n)
  change hamiltonian (-a) t (f a) (k, 0) = hamiltonian a t (f a) (k, 0) at he
  rw [hamiltonian_horizontal_axis, hamiltonian_horizontal_axis, neg_neg] at he
  exact axis_power_cancel ha hk _ _ _ he

theorem vertical_axis_balance_power (α : ℝ) (t : Hoppings) (n : ℕ) {k : ℤ} (hk : k ≠ 0) :
    let f := ((hamiltonian α t) ^ n) origin
    leftAxisForce t f k = rightAxisForce t f k := by
  let f (a : ℝ) := ((hamiltonian a t) ^ n) origin
  have ha : Continuous (fun a => leftAxisForce t (f a) k) :=
    ((continuous_const.mul (continuous_flux_pow_apply t n _)).add
      (continuous_const.mul (continuous_flux_pow_apply t n _))).add
      (continuous_const.mul (continuous_flux_pow_apply t n _))
  have hb : Continuous (fun a => rightAxisForce t (f a) k) :=
    ((continuous_const.mul (continuous_flux_pow_apply t n _)).add
      (continuous_const.mul (continuous_flux_pow_apply t n _))).add
      (continuous_const.mul (continuous_flux_pow_apply t n _))
  refine congrFun (Continuous.ext_on dense_irrational ha hb ?_) α
  intro a ha
  have he := congrArg (fun v : Plane => v (0, k)) (reverseField_power_response a t n)
  change hamiltonian (-a) t (f a) (0, k) = hamiltonian a t (f a) (0, k) at he
  rw [hamiltonian_vertical_axis, hamiltonian_vertical_axis, neg_neg] at he
  exact axis_power_cancel ha hk _ _ _ he

private theorem linear_maps_agree_on_site_resolvent {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (H : PlaneOperator) (hH : IsSelfAdjoint H)
    (F G : Plane →L[ℝ] V)
    (hpow : ∀ n : ℕ, F ((H ^ n) origin) = G ((H ^ n) origin))
    {E : ℝ} (hE : (E : ℂ) ∉ spectrum ℂ H) :
    F (resolvent H (E : ℂ) origin) = G (resolvent H (E : ℂ) origin) := by
  let S := spectrum ℝ H
  let pfun := Polynomial.toContinuousMapOnAlgHom S
  have hd : Dense (Set.range pfun) := by
    intro f
    rw [show Set.range pfun = (polynomialFunctions S : Set C(S, ℝ)) from
      (polynomialFunctions_coe S).symm]
    change f ∈ (polynomialFunctions S).topologicalClosure
    rw [polynomialFunctions.topologicalClosure]
    trivial
  have ha : (cfcHom hH).toAlgHom.comp pfun = Polynomial.aeval H := by
    apply Polynomial.algHom_ext
    change cfcHom hH (Polynomial.X.toContinuousMapOn S) = _
    rw [Polynomial.toContinuousMapOn_X_eq_restrict_id, cfcHom_id, Polynomial.aeval_X]
  have hco (P : ℝ[X]) : cfcHom hH (pfun P) = Polynomial.aeval H P :=
    DFunLike.congr_fun ha P
  have hp : Set.EqOn (fun f : C(S, ℝ) => F (cfcHom hH f origin))
      (fun f : C(S, ℝ) => G (cfcHom hH f origin)) (Set.range pfun) := by
    rintro _ ⟨P, rfl⟩
    change F (cfcHom hH (pfun P) origin) = G (cfcHom hH (pfun P) origin)
    rw [hco, Polynomial.aeval_eq_sum_range, sum_apply, map_sum, map_sum]
    refine Finset.sum_congr rfl ?_
    intro n hn
    have hsm : (P.coeff n • H ^ n) origin = P.coeff n • (H ^ n) origin := rfl
    rw [hsm, map_smul, map_smul, hpow]
  have hF : Continuous (fun f : C(S, ℝ) => F (cfcHom hH f origin)) :=
    F.continuous.comp ((cfcHom_continuous (ha := hH)).clm_apply continuous_const)
  have hG : Continuous (fun f : C(S, ℝ) => G (cfcHom hH f origin)) :=
    G.continuous.comp ((cfcHom_continuous (ha := hH)).clm_apply continuous_const)
  let g : C(S, ℝ) := ⟨fun t => (E - (t : ℝ))⁻¹,
    (continuous_const.sub continuous_subtype_val).inv₀ (fun t => sub_ne_zero.mpr
      (fun h => real_not_mem_spectrum_of_complex hE (by rw [show E = (t : ℝ) from h]; exact t.property)))⟩
  have he := congrFun (Continuous.ext_on hd hF hG hp) g
  change F (cfcHom hH g origin) = G (cfcHom hH g origin) at he
  have hg : cfcHom hH g = resolvent H (E : ℂ) := cfcHom_gap_inverse H hH hE
  simpa only [hg] using he

private def axisEval (p : Site) : Plane →L[ℂ] ℂ := lp.evalCLM ℂ (fun _ : Site => ℂ) 2 p

theorem horizontal_axis_balance_resolvent_all_flux (α : ℝ) (t : Hoppings) {E : ℝ}
    (hE : (E : ℂ) ∉ spectrum ℂ (hamiltonian α t)) {k : ℤ} (hk : k ≠ 0) :
    let f := resolvent (hamiltonian α t) (E : ℂ) origin
    aboveAxisForce t f k = belowAxisForce t f k := by
  let F := (t.north : ℂ) • axisEval (k, 1) + (t.southeast : ℂ) • axisEval (k-1, 1) +
    (t.northeast : ℂ) • axisEval (k+1, 1)
  let G := (t.north : ℂ) • axisEval (k, -1) + (t.southeast : ℂ) • axisEval (k+1, -1) +
    (t.northeast : ℂ) • axisEval (k-1, -1)
  exact linear_maps_agree_on_site_resolvent (hamiltonian α t) (hamiltonian_selfAdjoint α t)
    (F.restrictScalars ℝ) (G.restrictScalars ℝ) (fun n => horizontal_axis_balance_power α t n hk) hE

theorem vertical_axis_balance_resolvent_all_flux (α : ℝ) (t : Hoppings) {E : ℝ}
    (hE : (E : ℂ) ∉ spectrum ℂ (hamiltonian α t)) {k : ℤ} (hk : k ≠ 0) :
    let f := resolvent (hamiltonian α t) (E : ℂ) origin
    leftAxisForce t f k = rightAxisForce t f k := by
  let F := (t.east : ℂ) • axisEval (-1, k) + (t.southeast : ℂ) • axisEval (-1, k+1) +
    (t.northeast : ℂ) • axisEval (-1, k-1)
  let G := (t.east : ℂ) • axisEval (1, k) + (t.southeast : ℂ) • axisEval (1, k-1) +
    (t.northeast : ℂ) • axisEval (1, k+1)
  exact linear_maps_agree_on_site_resolvent (hamiltonian α t) (hamiltonian_selfAdjoint α t)
    (F.restrictScalars ℝ) (G.restrictScalars ℝ) (fun n => vertical_axis_balance_power α t n hk) hE

theorem quadrantSource_twoEnergy_pair (K Q : PlaneOperator) (hK : IsSelfAdjoint K)
    (hQ : IsSelfAdjoint Q) (E e : ℝ) {u v : Plane} {B b : ℂ}
    (hu : K u - (E : ℂ) • Q u = B • origin)
    (hv : K v - (e : ℂ) • Q v = b • origin) (hzero : inner ℂ origin v = 0) :
    b * inner ℂ u origin = (↑(E - e) : ℂ) * inner ℂ (Q u) v := by
  have hk := ContinuousLinearMap.adjoint_inner_left K v u
  have hq := ContinuousLinearMap.adjoint_inner_left Q v u
  rw [ContinuousLinearMap.isSelfAdjoint_iff'.mp hK] at hk
  rw [ContinuousLinearMap.isSelfAdjoint_iff'.mp hQ] at hq
  have h₁ := congrArg (fun z : Plane => inner ℂ z v) hu
  change inner ℂ (K u - (E : ℂ) • Q u) v = inner ℂ (B • origin) v at h₁
  rw [inner_sub_left, inner_smul_left, inner_smul_left, hzero, mul_zero, sub_eq_zero,
    Complex.conj_ofReal] at h₁
  have h₂ := congrArg (fun z : Plane => inner ℂ u z) hv
  change inner ℂ u (K v - (e : ℂ) • Q v) = inner ℂ u (b • origin) at h₂
  rw [inner_sub_right, inner_smul_right, inner_smul_right, ← hk, ← hq, h₁] at h₂
  push_cast
  linear_combination -h₂

/-- A nonzero coefficient at a nonorigin vertical-axis site is counted with
weight one half in both the numerator and its complement. -/
theorem quadrantHeight_strict_of_vertical_coefficient (v : Plane) {k : ℤ} (hk : k ≠ 0)
    (hv : v (0, k) ≠ 0) :
    let rate := 2 * ((∑' p : Site, quadrantWeight p * ‖v p‖^2) /
      (∑' p : Site, ‖v p‖^2))
    0 < rate ∧ rate < 2 := by
  intro rate
  let a (p : Site) := quadrantWeight p * ‖v p‖^2
  let b (p : Site) := ‖v p‖^2
  have hw (p : Site) : 0 ≤ quadrantWeight p ∧ quadrantWeight p ≤ 1 := quadrantWeight_bounds p
  have haxis : quadrantWeight (0, k) = 1/2 := by
    simp [quadrantWeight, hk]
  have hpos : 0 < b (0, k) := sq_pos_of_pos (norm_pos_iff.mpr hv)
  have hhalf : a (0, k) = (1/2) * b (0, k) := by simp [a, b, haxis]
  have hb : Summable b := by
    simpa only [b, ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.hasSum_norm (show 0 < (2 : ENNReal).toReal by norm_num) v).summable
  have hnonneg (p : Site) : 0 ≤ a p := mul_nonneg (hw p).1 (sq_nonneg _)
  have hle (p : Site) : a p ≤ b p := mul_le_of_le_one_left (sq_nonneg _) (hw p).2
  have ha : Summable a := Summable.of_nonneg_of_le hnonneg hle hb
  have ha' : 0 < ∑' p : Site, a p := ha.tsum_pos hnonneg
    (0,k) (by linarith)
  have hab : (∑' p : Site, a p) < ∑' p : Site, b p := by
    exact Summable.tsum_lt_tsum hle (i := (0,k)) (by linarith) ha hb
  refine ⟨mul_pos two_pos (div_pos ha' (ha'.trans hab)), ?_⟩
  have hx : (∑' p : Site, a p) / (∑' p : Site, b p) < 1 :=
    (div_lt_one (ha'.trans hab)).mpr hab
  simpa only [mul_one] using (mul_lt_mul_of_pos_left hx (show (0 : ℝ) < 2 by norm_num))

end ExtendedHarper
