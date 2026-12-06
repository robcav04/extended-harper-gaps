import ExtendedHarper.JacobiGapColumns
import ExtendedHarper.JacobiSuspension

/-! The invariant unstable line needed in the DFZ suspension. Local
representatives are precisely the two Green-column boundary vectors of
Alkorn–Zhang §4.3. -/

noncomputable section
open Matrix Set Filter Topology
open scoped ComplexConjugate
namespace ExtendedHarper
set_option maxHeartbeats 1500000

def rowRealBoundary (J : RowOperator) (E : ℝ) (k j : ℤ) : Fin 2 → ℝ :=
  ![(rowGapColumn J E k j).re,(rowGapColumn J E k (j-1)).re]

def rowUnstableSource (J : RowOperator) (E : ℝ) (j : ℤ) : ℤ :=
  if rowRealBoundary J E j j = 0 then j+1 else j

def rowUnstableData (J : RowOperator) (E : ℝ) (j : ℤ) : Fin 2 → ℝ :=
  rowRealBoundary J E (rowUnstableSource J E j) j

theorem rowUnstableSource_ge (J : RowOperator) (E : ℝ) (j : ℤ) :
    j ≤ rowUnstableSource J E j := by
  unfold rowUnstableSource
  split_ifs <;> omega

private theorem realJacobi_star {J : RowOperator} {a b : ℤ → ℝ}
    (hrow : ∀ f : Row, ∀ n, J f n = (a (n-1) : ℂ)*f (n-1)+(b n : ℂ)*f n+(a n : ℂ)*f (n+1)) :
    ∀ v : Row, J (star v) = star (J v) := by
  intro v
  ext n
  simp [hrow]

private theorem rowGapColumn_ofReal_re {J : RowOperator} {E : ℝ}
    (hE : (E : ℂ) ∉ spectrum ℂ J) (hs : ∀ v : Row, J (star v) = star (J v)) (k j : ℤ) :
    ((rowGapColumn J E k j).re : ℂ) = rowGapColumn J E k j := by
  refine Complex.ext ?_ ?_
  · rfl
  have h := congrArg Complex.im (rowGapColumn_isReal hE hs k j)
  simpa only [Complex.ofReal_im] using (show 0 = (rowGapColumn J E k j).im by
    change -(rowGapColumn J E k j).im = (rowGapColumn J E k j).im at h
    linarith only [h])

private theorem realBoundary_ne_zero {J : RowOperator} {E : ℝ}
    (hE : (E : ℂ) ∉ spectrum ℂ J) (hs : ∀ v : Row, J (star v) = star (J v)) (k j : ℤ)
    (hv : (rowGapColumn J E k j,rowGapColumn J E k (j-1)) ≠ (0,0)) :
    rowRealBoundary J E k j ≠ 0 := by
  intro h
  have h₀ := congrFun h 0
  have h₁ := congrFun h 1
  change (rowGapColumn J E k j).re = 0 at h₀
  change (rowGapColumn J E k (j-1)).re = 0 at h₁
  apply hv
  rw [← rowGapColumn_ofReal_re hE hs k j,← rowGapColumn_ofReal_re hE hs k (j-1),h₀,h₁,Complex.ofReal_zero]

theorem rowUnstableData_ne_zero {J : RowOperator} {E : ℝ}
    (hE : (E : ℂ) ∉ spectrum ℂ J) (hJ : IsSelfAdjoint J) {a b : ℤ → ℝ}
    (hrow : ∀ f : Row, ∀ n, J f n = (a (n-1) : ℂ)*f (n-1)+(b n : ℂ)*f n+(a n : ℂ)*f (n+1))
    (j : ℤ) : rowUnstableData J E j ≠ 0 := by
  have hs := realJacobi_star hrow
  unfold rowUnstableData rowUnstableSource
  split_ifs with h
  · rcases rowGapBoundary_pair_nonzero hE hJ hrow j with hv|hv
    · exact (realBoundary_ne_zero hE hs j j hv h).elim
    · exact realBoundary_ne_zero hE hs (j+1) j hv
  · exact h

theorem realBoundary_det_eq_zero {J : RowOperator} {E : ℝ}
    (hE : (E : ℂ) ∉ spectrum ℂ J) {a b : ℤ → ℝ}
    (hrow : ∀ f : Row, ∀ n, J f n = (a (n-1) : ℂ)*f (n-1)+(b n : ℂ)*f n+(a n : ℂ)*f (n+1))
    (M : ℝ) (hM : ∀ n, |a n| ≤ M) {j k l : ℤ} (hk : j ≤ k) (hl : j ≤ l) :
    rowRealBoundary J E k j 0 * rowRealBoundary J E l j 1 -
      rowRealBoundary J E l j 0 * rowRealBoundary J E k j 1 = 0 := by
  have hs := realJacobi_star hrow
  apply Complex.ofReal_eq_zero.mp
  push_cast
  change ((rowGapColumn J E k j).re : ℂ)*((rowGapColumn J E l (j-1)).re : ℂ) -
      ((rowGapColumn J E l j).re : ℂ)*((rowGapColumn J E k (j-1)).re : ℂ) = 0
  simp only [rowGapColumn_ofReal_re hE hs]
  exact rowGapBoundary_collinear hE hrow M hM hk hl

theorem eq_nonzero_smul_of_det_zero {u v : Fin 2 → ℝ} (hu : u ≠ 0) (hv : v ≠ 0)
    (hd : u 0*v 1-v 0*u 1 = 0) : ∃ c : ℝ, c ≠ 0 ∧ u = c • v := by
  have h₂ (w : Fin 2 → ℝ) (hw : w ≠ 0) (hw₀ : w 0 = 0) : w 1 ≠ 0 := by
    intro hz
    apply hw
    funext i
    fin_cases i <;> assumption
  by_cases h₀ : v 0 = 0
  · have hv₁ := h₂ v hv h₀
    have hu₀ : u 0 = 0 := by
      rw [h₀,zero_mul,sub_zero] at hd
      exact (mul_eq_zero.mp hd).resolve_right hv₁
    refine ⟨u 1/v 1,div_ne_zero (h₂ u hu hu₀) hv₁,?_⟩
    funext i
    fin_cases i
    · simp [hu₀,h₀]
    · exact (div_mul_cancel₀ _ hv₁).symm
  · have hu₀ : u 0 ≠ 0 := by
      intro hh
      rw [hh,zero_mul,zero_sub,neg_eq_zero] at hd
      exact h₂ u hu hh ((mul_eq_zero.mp hd).resolve_left h₀)
    refine ⟨u 0/v 0,div_ne_zero hu₀ h₀,?_⟩
    funext i
    fin_cases i
    · exact (div_mul_cancel₀ _ h₀).symm
    · change u 1 = (u 0/v 0)*v 1
      rw [div_mul_eq_mul_div,eq_div_iff h₀]
      linarith only [hd,show u 1*v 0 = v 0*u 1 by ring]

private theorem realBoundary_transfer {J : RowOperator} {E : ℝ}
    (hE : (E : ℂ) ∉ spectrum ℂ J) {a b : ℤ → ℝ}
    (hrow : ∀ f : Row, ∀ n, J f n = (a (n-1) : ℂ)*f (n-1)+(b n : ℂ)*f n+(a n : ℂ)*f (n+1))
    {j k : ℤ} (hk : j < k) :
    (jacobiDFZTransfer E (b j) (a (j-1)) (a j)).mulVec (rowRealBoundary J E k j) =
      a j • rowRealBoundary J E k (j+1) := by
  have hh := rowGapColumn_eval_eq hE k j
  rw [hrow,rowSource,lp.single_apply_ne 2 k 1 hk.ne] at hh
  have hr := congrArg Complex.re hh
  simp only [Complex.sub_re,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
    sub_zero,Complex.zero_re,sub_eq_zero] at hr
  simpa [rowRealBoundary] using jacobiDFZTransfer_recurrence E (b j) (a (j-1)) (a j)
    (rowGapColumn J E k j).re (rowGapColumn J E k (j-1)).re (rowGapColumn J E k (j+1)).re hr.symm

theorem rowUnstableData_invariant {J : RowOperator} {E : ℝ}
    (hE : (E : ℂ) ∉ spectrum ℂ J) (hJ : IsSelfAdjoint J) {a b : ℤ → ℝ}
    (hrow : ∀ f : Row, ∀ n, J f n = (a (n-1) : ℂ)*f (n-1)+(b n : ℂ)*f n+(a n : ℂ)*f (n+1))
    (M : ℝ) (hM : ∀ n, |a n| ≤ M) (j : ℤ) :
    ∃ c : ℝ, c ≠ 0 ∧
      (jacobiDFZTransfer E (b j) (a (j-1)) (a j)).mulVec (rowUnstableData J E j) =
        c • rowUnstableData J E (j+1) := by
  let U := rowUnstableData J E
  let T := jacobiDFZTransfer E (b j) (a (j-1)) (a j)
  change ∃ c : ℝ, c ≠ 0 ∧ T.mulVec (U j) = c • U (j+1)
  have hU (i : ℤ) : U i ≠ 0 := rowUnstableData_ne_zero hE hJ hrow i
  by_cases ha : a j = 0
  · have he := rowGapColumn_eval_eq hE j j
    rw [hrow,ha,Complex.ofReal_zero,zero_mul,add_zero,rowSource,lp.single_apply_self] at he
    have hr := congrArg Complex.re he
    simp only [Complex.sub_re,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
      sub_zero,Complex.one_re] at hr
    have hw : T.mulVec (rowRealBoundary J E j j) = ![1,0] := by
      ext i
      fin_cases i <;> simp [T,jacobiDFZTransfer,rowRealBoundary,Matrix.mulVec,dotProduct,Fin.sum_univ_two,ha]
      linear_combination hr
    have hn : rowRealBoundary J E j j ≠ 0 := by
      intro hz
      rw [hz,Matrix.mulVec_zero] at hw
      have he := congrFun hw 0
      norm_num at he
    have hu : U j = rowRealBoundary J E j j := by simp [U,rowUnstableData,rowUnstableSource,hn]
    have hv : U (j+1) 1 = 0 := by
      change (rowGapColumn J E (rowUnstableSource J E (j+1)) (j+1-1)).re = 0
      have hc : a (j+1-1) = 0 := by simpa only [add_sub_cancel_right] using ha
      rw [rowGapColumn_vanishes_across_cut hE hrow hc (rowUnstableSource_ge J E (j+1)) (by omega)]
      rfl
    rw [hu,hw]
    have hn₀ : (![1,0] : Fin 2 → ℝ) ≠ 0 := by
      intro hh
      have he := congrFun hh 0
      norm_num at he
    exact eq_nonzero_smul_of_det_zero hn₀ (hU _) (by simp [hv])
  · let k := rowUnstableSource J E (j+1)
    have hk : j < k := (lt_add_one j).trans_le (rowUnstableSource_ge J E (j+1))
    have hT : T.mulVec (rowRealBoundary J E k j) = a j • U (j+1) :=
      realBoundary_transfer hE hrow hk
    have hn : rowRealBoundary J E k j ≠ 0 := by
      intro hz
      rw [hz,Matrix.mulVec_zero] at hT
      exact (smul_ne_zero ha (hU (j+1))) hT.symm
    have hd := realBoundary_det_eq_zero hE hrow M hM (rowUnstableSource_ge J E j) hk.le
    obtain ⟨c,hc,he⟩ := eq_nonzero_smul_of_det_zero (hU j) hn hd
    change U j = c • rowRealBoundary J E k j at he
    refine ⟨c*a j,mul_ne_zero hc ha,?_⟩
    rw [he,Matrix.mulVec_smul,hT,smul_smul]

#print axioms rowUnstableData_invariant
end ExtendedHarper
