import ExtendedHarper.JacobiRealRow
import Mathlib.Analysis.Normed.Algebra.GelfandFormula

/-! Green columns used for the unstable direction in Alkorn–Zhang §4.3,
the resolvent input for the cited Jacobi gap-labeling theorem. -/

noncomputable section
open Set Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace ExtendedHarper
set_option maxHeartbeats 1500000

def rowSource (j : ℤ) : Row := lp.single 2 j 1

def rowGapColumn (J : RowOperator) (E : ℝ) (j : ℤ) : Row :=
  resolvent J (E : ℂ) (rowSource j)

private def rowGapUnit {J : RowOperator} {E : ℝ} (hE : (E : ℂ) ∉ spectrum ℂ J) : RowOperatorˣ :=
  (spectrum.notMem_iff.mp hE).unit

private theorem rowGapUnit_eval {J : RowOperator} {E : ℝ}
    (hE : (E : ℂ) ∉ spectrum ℂ J) (v : Row) :
    ((rowGapUnit hE : RowOperator) v) = (E : ℂ) • v - J v := by
  change ((spectrum.notMem_iff.mp hE).unit : RowOperator) v = _
  rw [IsUnit.unit_spec,Algebra.algebraMap_eq_smul_one]
  rfl

theorem rowGapColumn_source {J : RowOperator} {E : ℝ} (hE : (E : ℂ) ∉ spectrum ℂ J) (j : ℤ) :
    (E : ℂ) • rowGapColumn J E j - J (rowGapColumn J E j) = rowSource j := by
  rw [← rowGapUnit_eval hE,rowGapColumn,spectrum.resolvent_eq (spectrum.notMem_iff.mp hE)]
  change ((rowGapUnit hE : RowOperator)*(↑(rowGapUnit hE)⁻¹ : RowOperator)) (rowSource j) = _
  rw [Units.mul_inv,one_apply_eq_self]

theorem rowGapColumn_eval_eq {J : RowOperator} {E : ℝ}
    (hE : (E : ℂ) ∉ spectrum ℂ J) (j n : ℤ) :
    (E : ℂ)*rowGapColumn J E j n - J (rowGapColumn J E j) n = rowSource j n := by
  have he := congrArg (fun v : Row => v n) (rowGapColumn_source hE j)
  simpa only [lp.coeFn_sub,lp.coeFn_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] using he

theorem rowGapColumn_isReal {J : RowOperator} {E : ℝ} (hE : (E : ℂ) ∉ spectrum ℂ J)
    (hJ : ∀ v : Row, J (star v) = star (J v)) (j n : ℤ) :
    conj (rowGapColumn J E j n) = rowGapColumn J E j n := by
  let v := rowGapColumn J E j
  have hs : star (rowSource j) = rowSource j := by
    ext k
    rw [lp.coeFn_star]
    by_cases hk : k = j
    · subst k; simp [rowSource,Pi.star_apply]
    · simp [rowSource,Pi.star_apply,Pi.single_eq_of_ne hk]
  have he : (rowGapUnit hE : RowOperator) (star v) = (rowGapUnit hE : RowOperator) v := by
    rw [rowGapUnit_eval,rowGapUnit_eval,hJ]
    have hv := congrArg star (rowGapColumn_source hE j)
    rw [rowGapColumn_source hE j]
    simpa only [v,star_sub,star_smul,Complex.star_def,Complex.conj_ofReal,hs] using hv
  have h := congrArg (fun x : Row => (↑(rowGapUnit hE)⁻¹ : RowOperator) x) he
  change ((↑(rowGapUnit hE)⁻¹ : RowOperator) * (rowGapUnit hE : RowOperator)) (star v) = _ at h
  change _ = ((↑(rowGapUnit hE)⁻¹ : RowOperator) * (rowGapUnit hE : RowOperator)) v at h
  rw [Units.inv_mul,one_apply_eq_self,one_apply_eq_self] at h
  exact congrArg (fun w : Row => w n) h

theorem eastwardModulusRow_star (α : ℝ) (t : Hoppings) (φ : AddCircle PhasePeriod) (v : Row) :
    eastwardModulusRow α t φ (star v) = star (eastwardModulusRow α t φ v) := by
  ext k
  simp [eastwardModulusRow_apply]

theorem rowGapColumn_conj_symm {J : RowOperator} (hJ : IsSelfAdjoint J)
    (E : ℝ) (j k : ℤ) : conj (rowGapColumn J E j k) = rowGapColumn J E k j := by
  let R := resolvent J (E : ℂ)
  have hr : IsSelfAdjoint R := by
    apply IsSelfAdjoint.ringInverse
    rw [Algebra.algebraMap_eq_smul_one]
    exact ((show IsSelfAdjoint (E : ℂ) by simp [isSelfAdjoint_iff]).smul
      (IsSelfAdjoint.one RowOperator)).sub hJ
  have h := ContinuousLinearMap.adjoint_inner_right R (rowSource j) (rowSource k)
  rw [ContinuousLinearMap.isSelfAdjoint_iff'.mp hr] at h
  have h₁ : inner ℂ (rowSource k) (R (rowSource j)) = rowGapColumn J E j k := by
    rw [rowSource,lp.inner_single_left]
    simp [R,rowGapColumn,rowSource]
  have h₂ : inner ℂ (rowSource j) (R (rowSource k)) = rowGapColumn J E k j := by
    rw [rowSource,lp.inner_single_left]
    simp [R,rowGapColumn,rowSource]
  calc
    _ = conj (inner ℂ (rowSource k) (R (rowSource j))) := by rw [h₁]
    _ = inner ℂ (R (rowSource j)) (rowSource k) := inner_conj_symm _ _
    _ = _ := h.symm.trans h₂

theorem rowGapBoundary_pair_nonzero {J : RowOperator} {E : ℝ}
    (hE : (E : ℂ) ∉ spectrum ℂ J) (hJ : IsSelfAdjoint J)
    {a b : ℤ → ℝ}
    (hrow : ∀ f : Row, ∀ n, J f n = (a (n-1) : ℂ)*f (n-1)+(b n : ℂ)*f n+(a n : ℂ)*f (n+1))
    (j : ℤ) :
    (rowGapColumn J E j j,rowGapColumn J E j (j-1)) ≠ (0,0) ∨
      (rowGapColumn J E (j+1) j,rowGapColumn J E (j+1) (j-1)) ≠ (0,0) := by
  by_contra! hh
  have h₁ := congrArg Prod.fst hh.1
  have h₂ := congrArg Prod.snd hh.1
  have h₃ := congrArg Prod.fst hh.2
  have he := rowGapColumn_eval_eq hE j j
  change rowGapColumn J E j j = 0 at h₁
  change rowGapColumn J E j (j-1) = 0 at h₂
  change rowGapColumn J E (j+1) j = 0 at h₃
  rw [← rowGapColumn_conj_symm hJ] at h₃
  have h₄ := (map_eq_zero_iff _ (starRingEnd ℂ).injective).mp h₃
  simp [hrow,h₁,h₂,h₄,rowSource] at he

#print axioms rowGapBoundary_pair_nonzero

private theorem row_tendsto_cofinite (v : Row) : Tendsto (fun j : ℤ => v j) cofinite (𝓝 0) := by
  have hs := ((lp.memℓp v).summable (by norm_num)).tendsto_cofinite_zero
  simp only [ENNReal.toReal_ofNat,Real.rpow_two] at hs
  have h := Real.continuous_sqrt.continuousAt.tendsto.comp hs
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa [Function.comp_def,Real.sqrt_sq_eq_abs] using h

private theorem row_left_tail (v : Row) (b : ℤ) :
    Tendsto (fun n : ℕ => v (b-(n : ℤ))) atTop (𝓝 0) := by
  have h : Function.Injective (fun n : ℕ => b-(n : ℤ)) := by intro n m hnm; change b-(n : ℤ) = b-(m : ℤ) at hnm; omega
  exact (row_tendsto_cofinite v).comp (Nat.cofinite_eq_atTop ▸ h.tendsto_cofinite)

def rowWronskian (a : ℤ → ℝ) (u v : Row) (j : ℤ) : ℂ :=
  (a j : ℂ)*(u (j+1)*v j-v (j+1)*u j)

theorem rowWronskian_eq_at_predecessor {a b : ℤ → ℝ} {E : ℝ} (u v : Row) (j : ℤ)
    (hu : (a (j-1) : ℂ)*u (j-1)+(b j : ℂ)*u j+(a j : ℂ)*u (j+1)=(E : ℂ)*u j)
    (hv : (a (j-1) : ℂ)*v (j-1)+(b j : ℂ)*v j+(a j : ℂ)*v (j+1)=(E : ℂ)*v j) :
    rowWronskian a u v j = rowWronskian a u v (j-1) := by
  unfold rowWronskian
  rw [sub_add_cancel]
  linear_combination v j*hu-u j*hv

theorem rowWronskian_zero_left_of_sources {J : RowOperator} {E : ℝ} (hE : (E : ℂ) ∉ spectrum ℂ J)
    {a b : ℤ → ℝ}
    (hrow : ∀ f : Row, ∀ n, J f n = (a (n-1) : ℂ)*f (n-1)+(b n : ℂ)*f n+(a n : ℂ)*f (n+1))
    (M : ℝ) (hM : ∀ n, |a n| ≤ M) {j k l : ℤ} (hk : j ≤ k) (hl : j ≤ l) :
    rowWronskian a (rowGapColumn J E k) (rowGapColumn J E l) (j-1) = 0 := by
  let u := rowGapColumn J E k
  let v := rowGapColumn J E l
  let W := rowWronskian a u v
  have hu (n : ℤ) (hn : n < j) :
      (a (n-1) : ℂ)*u (n-1)+(b n : ℂ)*u n+(a n : ℂ)*u (n+1)=(E : ℂ)*u n := by
    have hh := rowGapColumn_eval_eq hE k n
    rw [hrow,rowSource,lp.single_apply_ne 2 k 1 (hn.trans_le hk).ne,sub_eq_zero] at hh
    exact hh.symm
  have hv (n : ℤ) (hn : n < j) :
      (a (n-1) : ℂ)*v (n-1)+(b n : ℂ)*v n+(a n : ℂ)*v (n+1)=(E : ℂ)*v n := by
    have hh := rowGapColumn_eval_eq hE l n
    rw [hrow,rowSource,lp.single_apply_ne 2 l 1 (hn.trans_le hl).ne,sub_eq_zero] at hh
    exact hh.symm
  have he (n : ℕ) : W (j-1-(n : ℤ)) = W (j-1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hh := rowWronskian_eq_at_predecessor u v _ (hu (j-1-(n : ℤ)) (by omega)) (hv _ (by omega))
      change W (j-1-(n : ℤ)) = W (j-1-(n : ℤ)-1) at hh
      rw [show j-1-((n+1 : ℕ) : ℤ) = j-1-(n : ℤ)-1 by omega,← hh,ih]
  have hP : Tendsto (fun n : ℕ => u (j-(n : ℤ))*v (j-1-(n : ℤ))-
        v (j-(n : ℤ))*u (j-1-(n : ℤ))) atTop (𝓝 0) := by
    simpa only [mul_zero,sub_zero] using ((row_left_tail u j).mul (row_left_tail v (j-1))).sub
      ((row_left_tail v j).mul (row_left_tail u (j-1)))
  have hQ : Tendsto (fun n : ℕ => M*‖u (j-(n : ℤ))*v (j-1-(n : ℤ))-
      v (j-(n : ℤ))*u (j-1-(n : ℤ))‖) atTop (𝓝 0) := by
    simpa only [norm_zero,mul_zero] using hP.norm.const_mul M
  have hw : Tendsto (fun n : ℕ => W (j-1-(n : ℤ))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hQ
    change ‖rowWronskian a u v (j-1-(n : ℤ))‖ ≤
        M*‖u (j-(n : ℤ))*v (j-1-(n : ℤ))-v (j-(n : ℤ))*u (j-1-(n : ℤ))‖
    rw [rowWronskian,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      show j-1-(n : ℤ)+1 = j-(n : ℤ) by omega]
    exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)
  have hc : Tendsto (fun n : ℕ => W (j-1-(n : ℤ))) atTop (𝓝 (W (j-1))) :=
    tendsto_const_nhds.congr (fun n => (he n).symm)
  exact tendsto_nhds_unique hc hw

#print axioms rowWronskian_zero_left_of_sources

private def truncateRowLeft (j : ℤ) (u : Row) : Row :=
  ⟨fun n => if n < j then u n else 0,(lp.memℓp u).mono' (fun n => by split_ifs <;> simp)⟩

/-- A Green column with source on or to the right of a cut vanishes on
the entire left half. This handles the degenerate Wronskian there. -/
theorem rowGapColumn_vanishes_across_cut {J : RowOperator} {E : ℝ}
    (hE : (E : ℂ) ∉ spectrum ℂ J) {a b : ℤ → ℝ}
    (hrow : ∀ f : Row, ∀ n, J f n = (a (n-1) : ℂ)*f (n-1)+(b n : ℂ)*f n+(a n : ℂ)*f (n+1))
    {j k : ℤ} (hcut : a (j-1) = 0) (hk : j ≤ k) {n : ℤ} (hn : n < j) :
    rowGapColumn J E k n = 0 := by
  let u := rowGapColumn J E k
  let v := truncateRowLeft j u
  have hv (m : ℤ) : v m = if m < j then u m else 0 := rfl
  have hzero : (rowGapUnit hE : RowOperator) v = 0 := by
    rw [rowGapUnit_eval]
    ext m
    simp only [lp.coeFn_sub,lp.coeFn_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
      lp.coeFn_zero,Pi.zero_apply,hrow,hv]
    by_cases hm : m < j
    · rw [ite_eq_left hm,ite_eq_left (by omega : m-1 < j)]
      have he := rowGapColumn_eval_eq hE k m
      rw [hrow,rowSource,lp.single_apply_ne 2 k 1 (hm.trans_le hk).ne] at he
      by_cases hright : m+1 < j
      · rw [ite_eq_left hright]
        exact he
      · have hm' : m = j-1 := by omega
        rw [ite_eq_right hright,hm',hcut,Complex.ofReal_zero,zero_mul]
        rw [hm',hcut,Complex.ofReal_zero,zero_mul] at he
        exact he
    · rw [ite_eq_right hm,ite_eq_right (by omega : ¬m+1 < j)]
      by_cases hleft : m-1 < j
      · rw [ite_eq_left hleft,show m-1 = j-1 by omega,hcut]
        simp
      · simp [hleft]
  have hz := congrArg (fun w : Row => (↑(rowGapUnit hE)⁻¹ : RowOperator) w) hzero
  change ((↑(rowGapUnit hE)⁻¹ : RowOperator) * (rowGapUnit hE : RowOperator)) v = _ at hz
  rw [Units.inv_mul,one_apply_eq_self,map_zero] at hz
  have he := congrArg (fun w : Row => w n) hz
  change v n = 0 at he
  rwa [hv,ite_eq_left hn] at he

/-- Rank-one left boundary data for the Green construction, also when
the preceding bond is zero. -/
theorem rowGapBoundary_collinear {J : RowOperator} {E : ℝ}
    (hE : (E : ℂ) ∉ spectrum ℂ J) {a b : ℤ → ℝ}
    (hrow : ∀ f : Row, ∀ n, J f n = (a (n-1) : ℂ)*f (n-1)+(b n : ℂ)*f n+(a n : ℂ)*f (n+1))
    (M : ℝ) (hM : ∀ n, |a n| ≤ M) {j k l : ℤ} (hk : j ≤ k) (hl : j ≤ l) :
    rowGapColumn J E k j * rowGapColumn J E l (j-1) -
      rowGapColumn J E l j * rowGapColumn J E k (j-1) = 0 := by
  by_cases hc : a (j-1) = 0
  · rw [rowGapColumn_vanishes_across_cut hE hrow hc hk (by omega : j-1 < j),
      rowGapColumn_vanishes_across_cut hE hrow hc hl (by omega : j-1 < j)]
    ring
  · have h := rowWronskian_zero_left_of_sources hE hrow M hM hk hl
    rw [rowWronskian,sub_add_cancel] at h
    exact (mul_eq_zero.mp h).resolve_left (Complex.ofReal_ne_zero.mpr hc)

#print axioms rowGapBoundary_collinear
end ExtendedHarper
