import ExtendedHarper.RotationSmallDivisors
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! Geometric part of the near-rational good phase argument. Instead of
enumerating intervals, remove balls about all possible sign changes. -/

noncomputable section
namespace ExtendedHarper
open Set Metric MeasureTheory
local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)
local notation "𝕋" => AddCircle PhasePeriod
set_option maxHeartbeats 900000

def phaseEndpointBalls (S : Finset 𝕋) (δ : ℝ) : Set 𝕋 :=
  ⋃ x ∈ S, closedBall x δ

theorem phaseEndpointBalls_measurable (S : Finset 𝕋) (δ : ℝ) :
    MeasurableSet (phaseEndpointBalls S δ) :=
  MeasurableSet.biUnion S.finite_toSet.countable (fun _ _ => isClosed_closedBall.measurableSet)

theorem phaseEndpointBalls_measure (S : Finset 𝕋) {δ : ℝ} (hδ : 0 ≤ δ) :
    (μ₀).real (phaseEndpointBalls S δ) ≤ (S.card : ℝ)*(2*δ/PhasePeriod) := by
  let : Fact (0 < PhasePeriod) := phasePeriod_pos
  have hsv (x : 𝕋) : (μ₀).real (closedBall x δ) ≤ 2*δ/PhasePeriod := by
    have hV := AddCircle.volume_closedBall (T := PhasePeriod) (x := x) δ
    rw [AddCircle.volume_eq_smul_haarAddCircle, Measure.smul_apply, smul_eq_mul] at hV
    have he := congrArg ENNReal.toReal hV
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal phasePeriod_pos.out.le,
      ENNReal.toReal_ofReal (le_min phasePeriod_pos.out.le (by positivity))] at he
    apply (le_div_iff₀ phasePeriod_pos.out).mpr
    change ((μ₀) (closedBall x δ)).toReal * PhasePeriod ≤ 2*δ
    rw [mul_comm,he]
    exact min_le_right _ _
  refine (measureReal_biUnion_finset_le S (fun x => closedBall x δ)).trans ?_
  exact (Finset.sum_le_sum fun x _ => hsv x).trans_eq (by simp [nsmul_eq_mul])

theorem nonneg_along_short_phase_shift {F : 𝕋 → ℝ} (hf : Continuous F)
    {S : Finset 𝕋} (hS : ∀ x, F x = 0 → x ∈ S) {φ : 𝕋} {u δ : ℝ}
    (hφ : φ ∉ phaseEndpointBalls S δ) (h₀ : 0 ≤ F φ) (hu : |u| ≤ δ) :
    0 ≤ F (φ+(u : 𝕋)) := by
  by_contra hh
  let g := fun t : ℝ => F (φ+((t*u : ℝ) : 𝕋))
  have hg : Continuous g :=
    hf.comp (continuous_const.add ((AddCircle.continuous_mk' PhasePeriod).comp (continuous_id.mul continuous_const)))
  have hg₀ : 0 ≤ g 0 := by simpa [g] using h₀
  have hg₁ : g 1 ≤ 0 := by simpa [g] using le_of_lt (lt_of_not_ge hh)
  obtain ⟨t,ht,hzero⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1)
    hg.continuousOn (show (0 : ℝ) ∈ Icc (g 1) (g 0) from ⟨hg₁,hg₀⟩)
  apply hφ
  refine mem_iUnion₂.mpr ⟨φ+((t*u : ℝ) : 𝕋), hS _ hzero, ?_⟩
  rw [mem_closedBall,dist_eq_norm,sub_add_eq_sub_sub,sub_self,zero_sub,norm_neg]
  have hn : ‖((t*u : ℝ) : 𝕋)‖ ≤ |t*u| := QuotientAddGroup.norm_mk_le_norm (m := t*u)
  refine hn.trans ?_
  rw [abs_mul,abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (abs_nonneg u) ht.2).trans hu

theorem nearRational_phase_orbit (x : ℝ) {a : ℤ} {q N : ℕ} (hq : 0 < q) (hd : q ∣ N)
    (k : ℕ) (φ : 𝕋) :
    φ+(k*N) • (((PhasePeriod*x : ℝ)) : 𝕋) =
      φ+(((PhasePeriod*(k : ℝ)*(N : ℝ)*(x-(a : ℝ)/(q : ℝ)) : ℝ)) : 𝕋) := by
  obtain ⟨n,rfl⟩ := hd
  let z : ℤ := (k : ℤ)*(n : ℤ)*a
  have he : ((k*(q*n) : ℕ) : ℝ)*(PhasePeriod*x) =
      PhasePeriod*(k : ℝ)*((q*n : ℕ) : ℝ)*(x-(a : ℝ)/(q : ℝ))+(z : ℝ)*PhasePeriod := by
    dsimp [z]
    push_cast
    field_simp [Nat.cast_ne_zero.mpr hq.ne']
    <;> ring
  have hz : ((((z : ℝ)*PhasePeriod) : ℝ) : 𝕋) = 0 := by
    rw [← zsmul_eq_mul,AddCircle.coe_zsmul,AddCircle.coe_period,zsmul_zero]
  rw [← AddCircle.coe_nsmul,nsmul_eq_mul,he,QuotientAddGroup.mk_add,hz,add_zero]

/-- Good inequalities persist through the full chain. The loss of phase
measure is paid once, independently of the chain length. -/
theorem nearRational_chain_of_endpoints {ι : Type*}
    (F : ι → 𝕋 → ℝ) (hF : ∀ i, Continuous (F i))
    {S : Finset 𝕋} (hS : ∀ i, (∀ x, F i x = 0) ∨ (∀ x, F i x = 0 → x ∈ S))
    (x : ℝ) {a : ℤ} {q N M : ℕ} (hq : 0 < q) (hd : q ∣ N)
    {δ : ℝ} (hδ : PhasePeriod*(M : ℝ)*(N : ℝ)*|x-(a : ℝ)/(q : ℝ)| ≤ δ)
    {φ : 𝕋} (havoid : φ ∉ phaseEndpointBalls S δ)
    (hgood : ∀ i, 0 ≤ F i φ) :
    ∀ k ≤ M, ∀ i, 0 ≤ F i (φ+(k*N) • (((PhasePeriod*x : ℝ)) : 𝕋)) := by
  intro k hk i
  rcases hS i with hh | hh
  · simp [hh]
  · rw [nearRational_phase_orbit x hq hd k φ]
    apply nonneg_along_short_phase_shift (hF i) hh havoid (hgood i)
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ PhasePeriod*(k : ℝ)*(N : ℝ))]
    have hm : PhasePeriod*(k : ℝ) ≤ PhasePeriod*(M : ℝ) :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) phasePeriod_pos.out.le
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg _))
      (abs_nonneg _)).trans hδ

#print axioms phaseEndpointBalls_measure
#print axioms nonneg_along_short_phase_shift
#print axioms nearRational_chain_of_endpoints
end ExtendedHarper
