import ExtendedHarper.JacobiZeroNodeLift
import ExtendedHarper.JacobiZeroNodeSturm

/-! Exact fixed-energy oscillation between two successive cuts, in the
suspension of Damanik–Fillman–Zhang §3, Case 2. The original last
interpolation, with a zero outgoing bond, is not regularized. Its lift
ends at an integer, with the correct side of the horizontal line. -/

noncomputable section
open Matrix Set Filter Topology
namespace ExtendedHarper
set_option maxHeartbeats 1800000

private theorem cutSuspension_mulVec_one (E b p₀ : ℝ) (v : Fin 2 → ℝ) :
    (jacobiSuspensionMatrix E b p₀ 0 1 *ᵥ v) 1 = 0 := by
  simp [jacobiDFZTransfer,mulVec,dotProduct,Fin.sum_univ_two]

private theorem cutSuspension_mulVec_zero (E b p₀ : ℝ) (v : Fin 2 → ℝ) :
    (jacobiSuspensionMatrix E b p₀ 0 1 *ᵥ v) 0 = (E-b)*v 0-p₀*v 1 := by
  simp [jacobiDFZTransfer,mulVec,dotProduct,Fin.sum_univ_two,sub_eq_add_neg]

private theorem cutStep_early_outgoing_irrelevant (E b p₀ p₁ p₂ : ℝ)
    (v : Fin 2 → ℝ) {t : ℝ} (ht : t ≤ 2/3) :
    jacobiStepLift E b p₀ p₁ v t = jacobiStepLift E b p₀ p₂ v t := by
  unfold jacobiStepLift jacobiSuspensionMatrix
  split_ifs <;> rfl

private theorem cutSuspension_early_outgoing_irrelevant (E b p₀ p₁ p₂ t : ℝ) (ht : t ≤ 2/3) :
    jacobiSuspensionMatrix E b p₀ p₁ t = jacobiSuspensionMatrix E b p₀ p₂ t := by
  unfold jacobiSuspensionMatrix
  split_ifs <;> rfl

private theorem cutSuspension_vertical_outgoing_irrelevant (E b p₀ p₁ p₂ t : ℝ)
    (v : Fin 2 → ℝ) (hv : v 0 = 0) :
    jacobiSuspensionMatrix E b p₀ p₁ t *ᵥ v =
      jacobiSuspensionMatrix E b p₀ p₂ t *ᵥ v := by
  unfold jacobiSuspensionMatrix
  split_ifs
  · rfl
  · rfl
  · funext i
    fin_cases i <;> simp [jacobiAngleBond,mulVec,dotProduct,Fin.sum_univ_two,hv]

/-- On a half-open last strip, the sign of the second coordinate is
preserved by the last triangular stage. -/
private theorem cutSuspension_halfplane_sign (E b p₀ : ℝ) {t : ℝ}
    (ht : 1/3 < t) (ht' : t < 1) (v : Fin 2 → ℝ) :
    ∃ d : ℝ, 0 < d ∧ (jacobiSuspensionMatrix E b p₀ 0 t *ᵥ v) 1 = d*v 0 := by
  unfold jacobiSuspensionMatrix
  rw [ite_eq_right (not_le.mpr ht)]
  split_ifs with h
  · exact ⟨1,zero_lt_one,by simp [jacobiAngleShear,mulVec,dotProduct,Fin.sum_univ_two]⟩
  · refine ⟨1-(3*t-2),by linarith,?_⟩
    simp [jacobiAngleBond,mulVec,dotProduct,Fin.sum_univ_two]

/-- The last lift has the one-sided value at the horizontal terminal
line. Approaching the negative side of the representative upper
half-plane adds one half-turn, not zero. -/
def jacobiCutTerminalLift (E b p₀ : ℝ) (v : Fin 2 → ℝ) (t : ℝ) : ℝ :=
  jacobiStepLift E b p₀ 0 v t +
    if t = 1 ∧ v 0 * ((E-b)*v 0-p₀*v 1) < 0 then 1 else 0

@[simp] theorem jacobiCutTerminalLift_zero (E b p₀ : ℝ) (v : Fin 2 → ℝ) :
    jacobiCutTerminalLift E b p₀ v 0 = principalProjectiveAngle v := by
  simp [jacobiCutTerminalLift]

theorem jacobiCutTerminalLift_one (E b p₀ : ℝ) (v : Fin 2 → ℝ) :
    jacobiCutTerminalLift E b p₀ v 1 =
      (⌊principalProjectiveAngle v+1/2⌋ : ℝ) +
        if v 0 * ((E-b)*v 0-p₀*v 1) < 0 then 1 else 0 := by
  rw [jacobiCutTerminalLift,jacobiStepLift_one,← jacobiSuspensionMatrix_one]
  have he : principalProjectiveAngle (jacobiSuspensionMatrix E b p₀ 0 1 *ᵥ v) = 0 := by
    rw [principalProjectiveAngle,ite_eq_left (cutSuspension_mulVec_one E b p₀ v)]
  simp only [he,add_zero,true_and]

private theorem cutTerminal_angle_arccos (E b p₀ : ℝ) (v : Fin 2 → ℝ)
    (hx : (E-b)*v 0-p₀*v 1 ≠ 0) (hv₀ : v 0 ≠ 0) :
    let w := fun t : ℝ => jacobiSuspensionMatrix E b p₀ 0 t *ᵥ v
    let c : ℝ := if v 0 < 0 then -1 else 1
    let A := fun t : ℝ => Real.arccos ((c*(w t) 0)/‖realPairComplex (w t)‖)/Real.pi
    ContinuousOn A (Icc (2/3 : ℝ) 1) ∧
    (∀ t ∈ Ico (2/3 : ℝ) 1, principalProjectiveAngle (w t) = A t) ∧
    A 1 = (if v 0*((E-b)*v 0-p₀*v 1) < 0 then 1 else 0) := by
  let w := fun t : ℝ => jacobiSuspensionMatrix E b p₀ 0 t *ᵥ v
  let c : ℝ := if v 0 < 0 then -1 else 1
  let A := fun t : ℝ => Real.arccos ((c*(w t) 0)/‖realPairComplex (w t)‖)/Real.pi
  have hw : Continuous w :=
    (jacobiSuspensionMatrix_continuous continuous_const continuous_const continuous_const
      continuous_const continuous_id).matrix_mulVec continuous_const
  have hz (t : ℝ) (ht : t ∈ Icc (2/3 : ℝ) 1) : realPairComplex (w t) ≠ 0 := by
    intro h
    by_cases h1 : t = 1
    · apply hx
      have hh := congrArg Complex.re h
      rw [realPairComplex_re,Complex.zero_re] at hh
      change (jacobiSuspensionMatrix E b p₀ 0 t *ᵥ v) 0 = 0 at hh
      rwa [h1,cutSuspension_mulVec_zero] at hh
    · obtain ⟨d,hd,he⟩ := cutSuspension_halfplane_sign E b p₀
        (by linarith [ht.1]) (lt_of_le_of_ne ht.2 h1) v
      have h0 : (w t) 1 = 0 := by simpa only [realPairComplex_im,Complex.zero_im] using congrArg Complex.im h
      exact (mul_ne_zero hd.ne' hv₀) (he.symm.trans h0)
  have hA : ContinuousOn A (Icc (2/3 : ℝ) 1) := by
    have hpair : Continuous realPairComplex := by unfold realPairComplex; fun_prop
    exact (Real.continuous_arccos.comp_continuousOn
      ((continuous_const.mul ((continuous_apply 0).comp hw)).continuousOn.div
        ((hpair.comp hw).norm.continuousOn) (fun t ht => norm_ne_zero_iff.mpr (hz t ht)))).div_const _
  refine ⟨hA,?_,?_⟩
  · intro t ht
    obtain ⟨d,hd,he⟩ := cutSuspension_halfplane_sign E b p₀ (by linarith [ht.1]) ht.2 v
    change (w t) 1 = d*v 0 at he
    have hn : (w t) 1 ≠ 0 := by rw [he]; exact mul_ne_zero hd.ne' hv₀
    have hσ : (w t) 1 < 0 ↔ v 0 < 0 := by
      rw [he]
      rw [mul_neg_iff]
      simp [hd,hd.not_gt]
    have him : 0 < (projectiveUpperRep (w t)).im := by
      unfold projectiveUpperRep
      split_ifs with h
      · simpa only [Complex.neg_im,realPairComplex_im,neg_pos] using h
      · rw [realPairComplex_im]
        exact lt_of_le_of_ne (le_of_not_gt h) hn.symm
    have hre : (projectiveUpperRep (w t)).re = c*(w t) 0 := by
      unfold projectiveUpperRep c
      by_cases h : v 0 < 0
      · simp [h,hσ.mpr h]
      · rw [ite_eq_right (mt hσ.mp h),ite_eq_right h,realPairComplex_re,one_mul]
    have hnorm : ‖projectiveUpperRep (w t)‖ = ‖realPairComplex (w t)‖ := by
      unfold projectiveUpperRep
      split_ifs <;> simp
    rw [principalProjectiveAngle,ite_eq_right hn,Complex.arg_of_im_pos him,hre,hnorm]
  · let x := (E-b)*v 0-p₀*v 1
    have h₀ : (w 1) 0 = x := cutSuspension_mulVec_zero E b p₀ v
    have h₁ : (w 1) 1 = 0 := cutSuspension_mulVec_one E b p₀ v
    have hz : realPairComplex (w 1) = (x : ℂ) := by
      apply Complex.ext <;> simp [h₀,h₁]
    change Real.arccos ((c*(w 1) 0)/‖realPairComplex (w 1)‖)/Real.pi = _
    rw [h₀,hz,Complex.norm_real,Real.norm_eq_abs]
    change Real.arccos ((c*x)/|x|)/Real.pi = if v 0*x < 0 then 1 else 0
    have hx' : x ≠ 0 := hx
    rcases lt_or_gt_of_ne hv₀ with hv | hv <;> rcases lt_or_gt_of_ne hx' with hx₁ | hx₁
    · simp [c,hv,abs_of_neg hx₁,neg_ne_zero.mpr hx',mul_pos_of_neg_of_neg hv hx₁ |>.not_gt]
    · simp [c,hv,abs_of_pos hx₁,hx',mul_neg_of_neg_of_pos hv hx₁,Real.pi_ne_zero]
    · have hn : x / -x = -1 := by rw [div_neg,div_self hx']
      simp [c,hv.not_gt,abs_of_neg hx₁,hn,mul_neg_of_pos_of_neg hv hx₁,Real.pi_ne_zero]
    · simp [c,hv.not_gt,abs_of_pos hx₁,hx',mul_pos hv hx₁ |>.not_gt]

theorem jacobiCutTerminalLift_continuousOn (E b p₀ : ℝ) (v : Fin 2 → ℝ)
    (hv : v ≠ 0) (hx : (E-b)*v 0-p₀*v 1 ≠ 0) :
    ContinuousOn (jacobiCutTerminalLift E b p₀ v) (Icc (0 : ℝ) 1) := by
  by_cases hv0 : v 0 = 0
  · have hEq : jacobiCutTerminalLift E b p₀ v = jacobiStepLift E b p₀ 1 v := by
      funext t
      simp only [jacobiCutTerminalLift,hv0,zero_mul,lt_irrefl,and_false,ite_false,add_zero,jacobiStepLift,
        cutSuspension_vertical_outgoing_irrelevant E b p₀ 0 1 t v hv0]
    rw [hEq]
    exact jacobiStepLift_continuousOn_all E b p₀ 1 zero_lt_one hv
  · have hsplit : Icc (0 : ℝ) 1 = Icc 0 (2/3) ∪ Icc (2/3) 1 := by
      ext t
      simp only [mem_Icc,mem_union]
      constructor
      · intro h
        by_cases hh : t ≤ 2/3
        · exact Or.inl ⟨h.1,hh⟩
        · exact Or.inr ⟨(lt_of_not_ge hh).le,h.2⟩
      · rintro (h|h) <;> constructor <;> linarith
    rw [hsplit]
    apply ContinuousOn.union_of_isClosed _ _ isClosed_Icc isClosed_Icc
    · refine ((jacobiStepLift_continuousOn E b p₀ 1 zero_lt_one hv0).mono ?_).congr ?_
      · exact fun _ ht => ⟨ht.1,by linarith [ht.2]⟩
      · intro t ht
        have ht' : t ≠ 1 := by linarith [ht.2]
        simp [jacobiCutTerminalLift,ht',cutStep_early_outgoing_irrelevant E b p₀ 0 1 v ht.2]
    · let w := fun t : ℝ => jacobiSuspensionMatrix E b p₀ 0 t *ᵥ v
      let c : ℝ := if v 0 < 0 then -1 else 1
      let A := fun t : ℝ => Real.arccos ((c*(w t) 0)/‖realPairComplex (w t)‖)/Real.pi
      obtain ⟨hA,hAeq,hA1⟩ := cutTerminal_angle_arccos E b p₀ v hx hv0
      have hAc : ContinuousOn A (Icc (2/3 : ℝ) 1) := hA
      have hK : ContinuousOn (fun t : ℝ => (⌊principalProjectiveAngle v+1/2⌋ : ℝ)+A t)
          (Icc (2/3 : ℝ) 1) := continuousOn_const.add hAc
      refine hK.congr ?_
      intro t ht
      by_cases h1 : t = 1
      · subst t
        exact (jacobiCutTerminalLift_one E b p₀ v).trans (congrArg _ hA1).symm
      · have h13 : ¬ t ≤ (1/3 : ℝ) := by linarith [ht.1]
        rw [jacobiCutTerminalLift,jacobiStepLift,ite_eq_right h13]
        simp only [h1,false_and,ite_false,add_zero]
        exact congrArg _ (hAeq t ⟨ht.1,lt_of_le_of_ne ht.2 h1⟩)

private theorem cut_integer_cast_eq_zero (k : ℤ) : ((k : ℝ) : AddCircle (1 : ℝ)) = 0 :=
  (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨k,by simp⟩

theorem jacobiCutTerminalLift_projects (E b p₀ : ℝ) (v : Fin 2 → ℝ)
    (hp₀ : 0 ≤ p₀) (hv : v ≠ 0) (hx : (E-b)*v 0-p₀*v 1 ≠ 0)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    fourier 1 (jacobiCutTerminalLift E b p₀ v t : AddCircle (1 : ℝ)) =
      realProjectiveValue (jacobiSuspensionMatrix E b p₀ 0 t *ᵥ v) := by
  by_cases h1 : t = 1
  · subst t
    let w := jacobiSuspensionMatrix E b p₀ 0 1 *ᵥ v
    have hw0 : w 0 ≠ 0 := by dsimp only [w]; rwa [cutSuspension_mulVec_zero]
    have hw : w ≠ 0 := fun h => hw0 (congrFun h 0)
    rw [jacobiCutTerminalLift_one,AddCircle.coe_add,cut_integer_cast_eq_zero,zero_add,
      ← fourier_principalProjectiveAngle hw]
    have h0 : principalProjectiveAngle w = 0 := by
      rw [principalProjectiveAngle,ite_eq_left (cutSuspension_mulVec_one E b p₀ v)]
    rw [h0]
    split_ifs
    · have hz : ((1 : ℝ) : AddCircle (1 : ℝ)) = 0 := by simpa only [Int.cast_one] using cut_integer_cast_eq_zero 1
      rw [hz]
      rfl
    · rfl
  · rw [jacobiCutTerminalLift,ite_eq_right (fun h => h1 h.1),add_zero]
    by_cases hv0 : v 0 = 0
    · have hp₀' : 0 < p₀ := by
        apply lt_of_le_of_ne hp₀
        intro h
        exact hx (by simp [hv0,← h])
      rw [show jacobiStepLift E b p₀ 0 v t = jacobiStepLift E b p₀ 1 v t by
        simp [jacobiStepLift,cutSuspension_vertical_outgoing_irrelevant E b p₀ 0 1 t v hv0],
        cutSuspension_vertical_outgoing_irrelevant E b p₀ 0 1 t v hv0]
      exact jacobiStepLift_projects_all E b p₀ 1 hp₀' zero_lt_one hv ht
    · by_cases h23 : t ≤ 2/3
      · rw [cutStep_early_outgoing_irrelevant E b p₀ 0 1 v h23,
          cutSuspension_early_outgoing_irrelevant E b p₀ 0 1 t h23]
        exact jacobiStepLift_projects E b p₀ 1 zero_lt_one hv0 ht
      · have h13 : 1/3 < t := by linarith [lt_of_not_ge h23]
        obtain ⟨d,hd,he⟩ :=
          cutSuspension_halfplane_sign E b p₀ h13 (lt_of_le_of_ne ht.2 h1) v
        have hw : jacobiSuspensionMatrix E b p₀ 0 t *ᵥ v ≠ 0 := by
          intro h
          exact mul_ne_zero hd.ne' hv0 (he.symm.trans (congrFun h 1))
        rw [jacobiStepLift,ite_eq_right (not_le.mpr h13),AddCircle.coe_add,
          cut_integer_cast_eq_zero,zero_add,fourier_principalProjectiveAngle hw]

#print axioms jacobiCutTerminalLift_continuousOn
#print axioms jacobiCutTerminalLift_projects

/-- Auxiliary positive coefficients only for the Dirichlet recurrence.
The original exit cut remains zero in the suspension itself. -/
def cutBlockAuxBond (a : ℤ → ℝ) (n : ℕ) (j : ℤ) : ℝ :=
  if 0 ≤ j ∧ j < (n : ℤ) then a j else 1

theorem cutBlockAuxBond_pos {a : ℤ → ℝ} {n : ℕ}
    (h : ∀ j : ℤ, 0 ≤ j → j < (n : ℤ) → 0 < a j) :
    ∀ j, 0 < cutBlockAuxBond a n j := by
  intro j
  unfold cutBlockAuxBond
  split_ifs with hj
  · exact h j hj.1 hj.2
  · exact zero_lt_one

private theorem cutBlockAuxBond_eq {a : ℤ → ℝ} {n : ℕ} {j : ℤ}
    (h₀ : 0 ≤ j) (h₁ : j < (n : ℤ)) :
    cutBlockAuxBond a n j = a j :=
  ite_eq_left ⟨h₀,h₁⟩

@[simp] theorem cutBlockAuxBond_terminal (a : ℤ → ℝ) (n : ℕ) :
    cutBlockAuxBond a n (n : ℤ) = 1 := by
  simp [cutBlockAuxBond]

private theorem cutSuspension_horizontal_incoming_irrelevant (E b p₀ p₂ p₁ t : ℝ)
    (v : Fin 2 → ℝ) (hv : v 1 = 0) :
    jacobiSuspensionMatrix E b p₀ p₁ t *ᵥ v =
      jacobiSuspensionMatrix E b p₂ p₁ t *ᵥ v := by
  unfold jacobiSuspensionMatrix
  split_ifs
  · rfl
  · rfl
  · funext i
    fin_cases i <;> simp [jacobiAngleBond,mulVec,dotProduct,Fin.sum_univ_two,hv]

private theorem cutBlockDirichlet_row_agrees (a b : ℤ → ℝ) (E : ℝ) {n j : ℕ} (hj : j ≤ n) :
    let A := cutBlockAuxBond a n
    (A ((j : ℤ)-1)) * dirichletPair A b E j 1 = a ((j : ℤ)-1)*dirichletPair A b E j 1 := by
  dsimp only
  by_cases h : j = 0
  · subst j
    have h0 : dirichletPair (cutBlockAuxBond a n) b E 0 1 = 0 := rfl
    simp only [h0,mul_zero]
  · have h₀ : (0 : ℤ) ≤ (j : ℤ)-1 := by omega
    have h₁ : (j : ℤ)-1 < (n : ℤ) := by omega
    rw [cutBlockAuxBond_eq h₀ h₁]

theorem cutBlockDirichlet_terminal_coord (a b : ℤ → ℝ) (E : ℝ) (n : ℕ)
    (ha : ∀ j : ℤ, 0 ≤ j → j < (n : ℤ) → 0 < a j) :
    let v := dirichletPair (cutBlockAuxBond a n) b E n
    (E-b n)*v 0-a ((n : ℤ)-1)*v 1 =
      dirichletPair (cutBlockAuxBond a n) b E (n+1) 0 := by
  let A := cutBlockAuxBond a n
  let v := dirichletPair A b E n
  have h := congrFun (dirichletPair_transfer A b E (fun j => (cutBlockAuxBond_pos ha j).ne') n) 0
  change (jacobiDFZTransfer E (b n) (A ((n : ℤ)-1)) (A n) *ᵥ v) 0 =
    (A n • dirichletPair A b E (n+1)) 0 at h
  rw [show A n = 1 from cutBlockAuxBond_terminal a n,one_smul] at h
  have hrow : (jacobiDFZTransfer E (b n) (A ((n : ℤ)-1)) 1 *ᵥ v) 0 =
      (E-b n)*v 0-A ((n : ℤ)-1)*v 1 := by
    simp [jacobiDFZTransfer,mulVec,dotProduct,Fin.sum_univ_two,sub_eq_add_neg]
  rw [hrow] at h
  have he : A ((n : ℤ)-1)*v 1 = a ((n : ℤ)-1)*v 1 :=
    cutBlockDirichlet_row_agrees a b E (show n ≤ n from le_rfl)
  rw [he] at h
  exact h

/-- Neither cut coefficient belongs to the finite Jacobi matrix. -/
theorem cutBlockAux_finiteMatrix_eq (a b : ℤ → ℝ) (n : ℕ) :
    realJacobiFiniteMatrix (fun j => cutBlockAuxBond a n (j : ℤ)) (fun j => b (j : ℤ)) (n+1) =
      realJacobiFiniteMatrix (fun j => a (j : ℤ)) (fun j => b (j : ℤ)) (n+1) := by
  ext i j
  simp only [realJacobiFiniteMatrix,Reflection.tilingMatrix,Matrix.of_apply,zero_add]
  split_ifs with hij hj₁ hj₂
  · rfl
  · rw [cutBlockAuxBond_eq (by positivity) (by omega)]
  · rw [cutBlockAuxBond_eq (by positivity) (by omega)]
  · rfl

private theorem cutBlockAux_eigenvalues_eq (a b : ℤ → ℝ) (n : ℕ) :
    jacobiFiniteEigenvalues (fun j => cutBlockAuxBond a n (j : ℤ)) (fun j => b (j : ℤ)) (n+1) =
      jacobiFiniteEigenvalues (fun j => a (j : ℤ)) (fun j => b (j : ℤ)) (n+1) := by
  have aux (M N : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (h : M = N)
      (hM : M.IsHermitian) (hN : N.IsHermitian) : hM.eigenvalues = hN.eigenvalues := by
    subst N
    rfl
  exact aux _ _ (cutBlockAux_finiteMatrix_eq a b n) _ _

theorem cutBlockDirichlet_terminal_ne_zero (a b : ℤ → ℝ) (E : ℝ) (n : ℕ)
    (ha : ∀ j : ℤ, 0 ≤ j → j < (n : ℤ) → 0 < a j)
    (hE : E ∉ spectrum ℝ
      (realJacobiFiniteMatrix (fun j => a (j : ℤ)) (fun j => b (j : ℤ)) (n+1))) :
    dirichletPair (cutBlockAuxBond a n) b E (n+1) 0 ≠ 0 := by
  let A := cutBlockAuxBond a n
  let M := realJacobiFiniteMatrix (fun j => a (j : ℤ)) (fun j => b (j : ℤ)) (n+1)
  intro h
  have hn := jacobiDirichletResponse_mul_bonds (fun j => A (j : ℤ)) (fun j => b (j : ℤ)) E
    (fun j => (cutBlockAuxBond_pos ha j).ne') (n+1)
  change jacobiDirichletResponse (fun j => A (j : ℤ)) (fun j => b (j : ℤ)) E (n+1) = 0 at h
  rw [h,zero_mul,jacobiLeadingMinor,cutBlockAux_finiteMatrix_eq,Matrix.eval_charpoly] at hn
  have he : IsUnit ((algebraMap ℝ (Matrix (Fin (n+1)) (Fin (n+1)) ℝ) E)-M) := by
    simpa only [spectrum.mem_iff,not_not] using hE
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp he
  have hscalar : (algebraMap ℝ (Matrix (Fin (n+1)) (Fin (n+1)) ℝ) E) =
      Matrix.scalar (Fin (n+1)) E := rfl
  rw [hscalar] at hu
  exact hu.ne_zero hn.symm

/-- The lift on a block of length n+1, using the actual original exit
cut on the last strip. -/
def jacobiCutBlockLift (a b : ℤ → ℝ) (E : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  let A := cutBlockAuxBond a n
  if t ≤ (n : ℝ) then dirichletGlobalLift A b E t
  else (dirichletLiftOffset A b E n : ℝ) +
    jacobiCutTerminalLift E (b n) (a ((n : ℤ)-1)) (dirichletPair A b E n) (t-n)

private theorem jacobiCutBlockLift_on_terminal (a b : ℤ → ℝ) (E : ℝ) (n : ℕ) {t : ℝ}
    (ht : (n : ℝ) ≤ t) :
    jacobiCutBlockLift a b E n t =
      (dirichletLiftOffset (cutBlockAuxBond a n) b E n : ℝ) +
        jacobiCutTerminalLift E (b n) (a ((n : ℤ)-1))
          (dirichletPair (cutBlockAuxBond a n) b E n) (t-n) := by
  unfold jacobiCutBlockLift
  split_ifs with h
  · have he : t = n := le_antisymm h ht
    subst t
    rw [dirichletGlobalLift,Nat.floor_natCast,sub_self,dirichletLiftStep,
      jacobiStepLift_zero,jacobiCutTerminalLift_zero]
  · rfl

theorem jacobiCutBlockLift_continuousOn (a b : ℤ → ℝ) (E : ℝ) (n : ℕ)
    (ha : ∀ j : ℤ, 0 ≤ j → j < (n : ℤ) → 0 < a j)
    (hE : E ∉ spectrum ℝ
      (realJacobiFiniteMatrix (fun j => a (j : ℤ)) (fun j => b (j : ℤ)) (n+1))) :
    ContinuousOn (jacobiCutBlockLift a b E n) (Icc 0 ((n : ℝ)+1)) := by
  let A := cutBlockAuxBond a n
  have hsplit : Icc 0 ((n : ℝ)+1) = Icc 0 (n : ℝ) ∪ Icc (n : ℝ) ((n : ℝ)+1) := by
    rw [Icc_union_Icc_eq_Icc (Nat.cast_nonneg n) (by linarith)]
  rw [hsplit]
  apply ContinuousOn.union_of_isClosed _ _ isClosed_Icc isClosed_Icc
  · refine ((dirichletGlobalLift_continuousOn_all A b E (cutBlockAuxBond_pos ha)).mono
        (fun t ht => ht.1)).congr ?_
    intro t ht
    rw [jacobiCutBlockLift,ite_eq_left ht.2]
  · have hx : (E-b n)*(dirichletPair A b E n) 0 - a ((n : ℤ)-1)*(dirichletPair A b E n) 1 ≠ 0 := by
      rw [cutBlockDirichlet_terminal_coord a b E n ha]
      exact cutBlockDirichlet_terminal_ne_zero a b E n ha hE
    have hv := dirichletPair_ne_zero A b E (cutBlockAuxBond_pos ha) n
    have hc := (jacobiCutTerminalLift_continuousOn E (b n) (a ((n : ℤ)-1))
      (dirichletPair A b E n) hv hx).comp
      (continuous_id.sub (continuous_const (y := (n : ℝ)))).continuousOn
      (show MapsTo (fun t : ℝ => t-(n : ℝ)) (Icc (n : ℝ) ((n : ℝ)+1)) (Icc 0 1) from
        fun t ht => ⟨sub_nonneg.mpr ht.1,by linarith [ht.2]⟩)
    have he : ContinuousOn (fun t : ℝ =>
        (dirichletLiftOffset A b E n : ℝ) +
          jacobiCutTerminalLift E (b n) (a ((n : ℤ)-1)) (dirichletPair A b E n) (t-n))
        (Icc (n : ℝ) ((n : ℝ)+1)) := continuousOn_const.add hc
    exact he.congr (fun _ ht => jacobiCutBlockLift_on_terminal a b E n ht.1)

private theorem cutBlockDirichlet_suspension_agrees (a b : ℤ → ℝ) (E : ℝ) {n j : ℕ} (hj : j < n)
    (t : ℝ) :
    let A := cutBlockAuxBond a n
    jacobiSuspensionMatrix E (b j) (A ((j : ℤ)-1)) (A j) t *ᵥ dirichletPair A b E j =
      jacobiSuspensionMatrix E (b j) (a ((j : ℤ)-1)) (a j) t *ᵥ dirichletPair A b E j := by
  dsimp only
  rw [cutBlockAuxBond_eq (by positivity : 0 ≤ (j : ℤ)) (by exact_mod_cast hj)]
  by_cases h : j = 0
  · subst j
    exact cutSuspension_horizontal_incoming_irrelevant _ _ _ _ _ _ _ rfl
  · rw [cutBlockAuxBond_eq (by omega : 0 ≤ (j : ℤ)-1) (by omega : (j : ℤ)-1 < (n : ℤ))]

/-- Projection to the three unchanged DFZ matrices at every point of
the finite block, including the incoming and outgoing cuts. -/
theorem jacobiCutBlockLift_projects (a b : ℤ → ℝ) (E : ℝ) (n : ℕ)
    (ha : ∀ j : ℤ, 0 ≤ j → j < (n : ℤ) → 0 < a j)
    (hleft : a (-1) = 0) (hright : a n = 0)
    (hE : E ∉ spectrum ℝ
      (realJacobiFiniteMatrix (fun j => a (j : ℤ)) (fun j => b (j : ℤ)) (n+1)))
    (j : ℕ) (hj : j ≤ n) (u : ℝ) (hu : u ∈ Icc 0 1) :
    fourier 1 (jacobiCutBlockLift a b E n ((j : ℝ)+u) : AddCircle (1 : ℝ)) =
      realProjectiveValue ((jacobiSuspensionMatrix E (b j) (a ((j : ℤ)-1)) (a j) u) *ᵥ
        dirichletPair (cutBlockAuxBond a n) b E j) := by
  let A := cutBlockAuxBond a n
  have ha' := cutBlockAuxBond_pos ha
  rcases lt_or_eq_of_le hj with hj' | hEq
  · have hj'' : (j : ℝ)+1 ≤ n := by exact_mod_cast hj'
    have hjn : (j : ℝ)+u ≤ n := by linarith [hu.2,hj'']
    have hstrip : (j : ℝ)+u ∈ Icc (j : ℝ) ((j : ℝ)+1) :=
      ⟨le_add_of_nonneg_right hu.1,by linarith [hu.2]⟩
    rw [jacobiCutBlockLift,ite_eq_left hjn,dirichletGlobalLift_on_strip_all A b E ha' j _ hstrip]
    rw [show (j : ℝ)+u-j = u by ring,
      dirichletLiftStep_projects_all A b E ha' j hu,cutBlockDirichlet_suspension_agrees a b E hj']
  · subst j
    have hp₀ : 0 ≤ a ((n : ℤ)-1) := by
      by_cases hn : n = 0
      · simp [hn,hleft]
      · exact (ha _ (by omega) (by omega)).le
    have hx : (E-b n)*(dirichletPair A b E n) 0-a ((n : ℤ)-1)*(dirichletPair A b E n) 1 ≠ 0 := by
      rw [cutBlockDirichlet_terminal_coord a b E n ha]
      exact cutBlockDirichlet_terminal_ne_zero a b E n ha hE
    rw [jacobiCutBlockLift_on_terminal a b E n (le_add_of_nonneg_right hu.1),
      show (n : ℝ)+u-n = u by ring,AddCircle.coe_add,cut_integer_cast_eq_zero,zero_add,
      jacobiCutTerminalLift_projects _ _ _ _ hp₀ (dirichletPair_ne_zero A b E ha' n) hx hu,hright]

private theorem cutDirichletLiftOffset_eq_sturm_count (A b : ℤ → ℝ) (E : ℝ) (m : ℕ)
    (ha : ∀ j, 0 < A j) (hm : dirichletPair A b E m 0 ≠ 0) :
    dirichletLiftOffset A b E (m+1) =
      ({i : Fin m | E < jacobiFiniteEigenvalues (fun j => A (j : ℤ)) (fun j => b (j : ℤ)) m i}.ncard : ℤ) := by
  let v := jacobiDirichletResponse (fun j => A (j : ℤ)) (fun j => b (j : ℤ)) E
  rw [dirichletLiftOffset,Finset.sum_range_succ',
    principalProjectiveAngle_half_floor_all (dirichletPair_ne_zero A b E ha 0)]
  have h0 : dirichletPair A b E 0 1 = 0 := rfl
  have h1 : dirichletPair A b E 0 0 = 1 := rfl
  simp only [h0,h1,one_mul,one_ne_zero,lt_irrefl,or_self,ite_false,add_zero]
  have hflip (j : ℕ) :
      ⌊principalProjectiveAngle (dirichletPair A b E (j+1))+1/2⌋ =
        jacobiNodeRise v j := by
    rw [principalProjectiveAngle_half_floor_all (dirichletPair_ne_zero A b E ha (j+1))]
    change (if v (j+1)=0 ∨ v (j+1)*(if j+1=0 then 0 else v (j+1-1))<0
      then (1 : ℤ) else 0) = _
    simp only [Nat.add_one_ne_zero,ite_false,Nat.add_sub_cancel,jacobiNodeRise,mul_comm]
  simp_rw [hflip]
  exact (jacobiFinite_sturm_count_zero_nodes _ _ E m (fun j => ha j) hm).symm

/-- DFZ (3.20): the block's winding increment is the exact strict-above
eigenvalue count, not a count up to a bounded error. -/
theorem jacobiCutBlockLift_increment_eq_count (a b : ℤ → ℝ) (E : ℝ) (n : ℕ)
    (ha : ∀ j : ℤ, 0 ≤ j → j < (n : ℤ) → 0 < a j)
    (hE : E ∉ spectrum ℝ
      (realJacobiFiniteMatrix (fun j => a (j : ℤ)) (fun j => b (j : ℤ)) (n+1))) :
    jacobiCutBlockLift a b E n ((n : ℝ)+1) - jacobiCutBlockLift a b E n 0 =
      ({i : Fin (n+1) | E < jacobiFiniteEigenvalues
        (fun j => a (j : ℤ)) (fun j => b (j : ℤ)) (n+1) i}.ncard : ℝ) := by
  let A := cutBlockAuxBond a n
  have ha' := cutBlockAuxBond_pos ha
  have hN := cutBlockDirichlet_terminal_ne_zero a b E n ha hE
  have hstart : jacobiCutBlockLift a b E n 0 = 0 := by
    rw [jacobiCutBlockLift,ite_eq_left (Nat.cast_nonneg n),dirichletGlobalLift,Nat.floor_zero,
      Nat.cast_zero,sub_zero,dirichletLiftStep,jacobiStepLift_zero]
    have h : dirichletPair A b E 0 1 = 0 := rfl
    change (dirichletLiftOffset A b E 0 : ℝ) + principalProjectiveAngle (dirichletPair A b E 0) = 0
    rw [principalProjectiveAngle,ite_eq_left h]
    simp [dirichletLiftOffset]
  rw [hstart,sub_zero,jacobiCutBlockLift_on_terminal a b E n (by linarith),
    show (n : ℝ)+1-n = 1 by ring,jacobiCutTerminalLift_one,cutBlockDirichlet_terminal_coord a b E n ha]
  change ((dirichletLiftOffset A b E n : ℤ) : ℝ) +
    (((⌊principalProjectiveAngle (dirichletPair A b E n)+1/2⌋ : ℤ) : ℝ) +
      if dirichletPair A b E n 0 * dirichletPair A b E (n+1) 0 < 0 then 1 else 0) = _
  have hlast : dirichletPair A b E (n+1) 1 = dirichletPair A b E n 0 := by
    simp [dirichletPair]
  have hadd : (⌊principalProjectiveAngle (dirichletPair A b E (n+1))+1/2⌋ : ℝ) =
      if dirichletPair A b E n 0 * dirichletPair A b E (n+1) 0 < 0 then 1 else 0 := by
    rw [principalProjectiveAngle_half_floor hN,hlast,mul_comm]
    split_ifs <;> norm_num
  rw [← hadd,← add_assoc,← Int.cast_add,← Int.cast_add]
  have hoff : dirichletLiftOffset A b E (n+2) =
      dirichletLiftOffset A b E n + ⌊principalProjectiveAngle (dirichletPair A b E n)+1/2⌋ +
        ⌊principalProjectiveAngle (dirichletPair A b E (n+1))+1/2⌋ := by
    unfold dirichletLiftOffset
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
  rw [← hoff,cutDirichletLiftOffset_eq_sturm_count A b E (n+1) ha' hN,
    cutBlockAux_eigenvalues_eq]
  norm_num

#print axioms jacobiCutBlockLift_continuousOn
#print axioms jacobiCutBlockLift_projects
#print axioms jacobiCutBlockLift_increment_eq_count

/-- An invariant nonzero projective image immediately after a cut is
necessarily the horizontal line (DFZ (3.19)). -/
theorem jacobiCut_after_projective_horizontal (E b p₀ : ℝ) (v : Fin 2 → ℝ)
    (hv : jacobiDFZTransfer E b p₀ 0 *ᵥ v ≠ 0) :
    realProjectiveValue (jacobiDFZTransfer E b p₀ 0 *ᵥ v) =
      realProjectiveValue (![1,0] : Fin 2 → ℝ) := by
  let w := jacobiDFZTransfer E b p₀ 0 *ᵥ v
  have h₁ : w 1 = 0 := by
    change (jacobiDFZTransfer E b p₀ 0 *ᵥ v) 1 = 0
    rw [← jacobiSuspensionMatrix_one]
    exact cutSuspension_mulVec_one E b p₀ v
  have h₀ : w 0 ≠ 0 := by
    intro h
    apply hv
    funext i
    fin_cases i
    · exact h
    · exact h₁
  have he : w = w 0 • (![1,0] : Fin 2 → ℝ) := by
    funext i
    fin_cases i <;> simp [Pi.smul_apply,smul_eq_mul,h₁]
  change realProjectiveValue w = _
  rw [he,realProjectiveValue_smul _ h₀]

/-- A coherent nonzero line family on the block, horizontal at its
start, agrees projectively with the Dirichlet solution at all integer
points (DFZ (3.22)). -/
theorem jacobiCutBlock_invariant_proportional (a b : ℤ → ℝ) (E : ℝ) (n : ℕ)
    (ha : ∀ j : ℤ, 0 ≤ j → j < (n : ℤ) → 0 < a j)
    (V : ℕ → Fin 2 → ℝ) (hV₀ : V 0 ≠ 0)
    (hstart : realProjectiveValue (V 0) = realProjectiveValue (![1,0] : Fin 2 → ℝ))
    (hstep : ∀ j < n, ∃ d : ℝ, d ≠ 0 ∧
      jacobiDFZTransfer E (b j) (a ((j : ℤ)-1)) (a j) *ᵥ V j = d • V (j+1)) :
    ∀ j ≤ n, ∃ c : ℝ, c ≠ 0 ∧ V j = c • dirichletPair (cutBlockAuxBond a n) b E j := by
  let A := cutBlockAuxBond a n
  have ha' := cutBlockAuxBond_pos ha
  intro j
  induction j with
  | zero =>
    intro _
    exact (realProjectiveValue_eq_iff hV₀ (dirichletPair_ne_zero A b E ha' 0)).mp hstart
  | succ j ih =>
    intro hj
    have hj' : j < n := by omega
    obtain ⟨c,hc,hV⟩ := ih hj'.le
    obtain ⟨d,hd,hs⟩ := hstep j hj'
    have hT := cutBlockDirichlet_suspension_agrees a b E hj' 1
    simp only [jacobiSuspensionMatrix_one] at hT
    rw [hV,Matrix.mulVec_smul,← hT,dirichletPair_transfer A b E (fun i => (ha' i).ne'),smul_smul] at hs
    refine ⟨d⁻¹*(c*A j),mul_ne_zero (inv_ne_zero hd) (mul_ne_zero hc (ha' j).ne'),?_⟩
    calc
      V (j+1) = d⁻¹ • (d • V (j+1)) := by rw [smul_smul,inv_mul_cancel₀ hd,one_smul]
      _ = (d⁻¹*(c*A j)) • dirichletPair A b E (j+1) := by rw [← hs,smul_smul]

private theorem cutBlock_coe_eq_of_fourier_eq {x y : ℝ}
    (h : fourier 1 (x : AddCircle (1 : ℝ)) = fourier 1 (y : AddCircle (1 : ℝ))) :
    (x : AddCircle (1 : ℝ)) = (y : AddCircle (1 : ℝ)) := by
  apply AddCircle.injective_toCircle one_ne_zero
  apply Subtype.ext
  simpa only [fourier_apply,one_zsmul] using h

private theorem cutBlock_integer_difference {x y : ℝ}
    (h : fourier 1 (x : AddCircle (1 : ℝ)) = fourier 1 (y : AddCircle (1 : ℝ))) :
    ∃ k : ℤ, x-y = (k : ℝ) := by
  have hz : ((x-y : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [AddCircle.coe_sub,cutBlock_coe_eq_of_fourier_eq h,sub_self]
  obtain ⟨k,hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hz
  exact ⟨k,by simpa using hk.symm⟩

private theorem cutBlock_integer_continuousOn_constant {g : ℝ → ℝ} {s : Set ℝ}
    (hs : IsPreconnected s) (hg : ContinuousOn g s)
    (hZ : ∀ t ∈ s, ∃ k : ℤ, g t = (k : ℝ))
    {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) : g x = g y := by
  have hn {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) : ¬ g a < g b := by
    obtain ⟨k,hk⟩ := hZ a ha
    obtain ⟨l,hl⟩ := hZ b hb
    intro h
    have hk₁ : k+1 ≤ l := by
      have hkl : k < l := by exact_mod_cast (hk ▸ hl ▸ h)
      omega
    have hk₂ : (k : ℝ)+1 ≤ (l : ℝ) := by exact_mod_cast hk₁
    obtain ⟨t,ht,he⟩ := hs.intermediate_value ha hb hg
      (show (k : ℝ)+1/2 ∈ Icc (g a) (g b) from ⟨by linarith [hk],by linarith [hl,hk₂]⟩)
    obtain ⟨m,hm⟩ := hZ t ht
    have hkm : (k : ℝ) < (m : ℝ) := by linarith [he,hm]
    have hkm' : k < m := by exact_mod_cast hkm
    have hle : k+1 ≤ m := by omega
    have hle' : (k : ℝ)+1 ≤ (m : ℝ) := by exact_mod_cast hle
    linarith [he,hm,hle']
  exact le_antisymm (le_of_not_gt (hn hy hx)) (le_of_not_gt (hn hx hy))

/-- For any continuous normalized phase lift of the invariant line on
this block, the winding increment is the exact strict-above eigenvalue
count. A block never contributes an endpoint comparison error. -/
theorem jacobiCutBlockInvariantLift_increment_eq_count (a b : ℤ → ℝ) (E : ℝ) (n : ℕ)
    (ha : ∀ j : ℤ, 0 ≤ j → j < (n : ℤ) → 0 < a j)
    (hleft : a (-1) = 0) (hright : a n = 0)
    (hE : E ∉ spectrum ℝ
      (realJacobiFiniteMatrix (fun j => a (j : ℤ)) (fun j => b (j : ℤ)) (n+1)))
    (V : ℕ → Fin 2 → ℝ) (hV₀ : V 0 ≠ 0)
    (hstart : realProjectiveValue (V 0) = realProjectiveValue (![1,0] : Fin 2 → ℝ))
    (hstep : ∀ j < n, ∃ d : ℝ, d ≠ 0 ∧
      jacobiDFZTransfer E (b j) (a ((j : ℤ)-1)) (a j) *ᵥ V j = d • V (j+1))
    (L : ℝ → ℝ) (hL : ContinuousOn L (Icc 0 ((n : ℝ)+1)))
    (hproj : ∀ j ≤ n, ∀ u ∈ Icc (0 : ℝ) 1,
      fourier 1 (L ((j : ℝ)+u) : AddCircle (1 : ℝ)) =
        realProjectiveValue (jacobiSuspensionMatrix E (b j) (a ((j : ℤ)-1)) (a j) u *ᵥ V j)) :
    L ((n : ℝ)+1) - L 0 =
      ({i : Fin (n+1) | E < jacobiFiniteEigenvalues
        (fun j => a (j : ℤ)) (fun j => b (j : ℤ)) (n+1) i}.ncard : ℝ) := by
  let B := jacobiCutBlockLift a b E n
  let S := Icc (0 : ℝ) ((n : ℝ)+1)
  have hB : ContinuousOn B S := jacobiCutBlockLift_continuousOn a b E n ha hE
  have hZ (t : ℝ) (ht : t ∈ S) : ∃ k : ℤ, L t-B t = (k : ℝ) := by
    have hcover : ∃ j : ℕ, j ≤ n ∧ ∃ u ∈ Icc (0 : ℝ) 1, t = (j : ℝ)+u := by
      by_cases h : t = (n : ℝ)+1
      · exact ⟨n,le_rfl,1,⟨zero_le_one,le_rfl⟩,h⟩
      · have hlt : t < (n : ℝ)+1 := lt_of_le_of_ne ht.2 h
        let j := ⌊t⌋₊
        have hle : (j : ℝ) ≤ t := Nat.floor_le ht.1
        have hlt' : t < (j : ℝ)+1 := Nat.lt_floor_add_one t
        have hj : j ≤ n := by
          have hcast : (j : ℝ) < (n : ℝ)+1 := hle.trans_lt hlt
          exact Nat.lt_succ_iff.mp (by exact_mod_cast hcast)
        exact ⟨j,hj,t-j,⟨sub_nonneg.mpr hle,by linarith⟩,by ring⟩
    obtain ⟨j,hj,u,hu,rfl⟩ := hcover
    apply cutBlock_integer_difference
    obtain ⟨c,hc,hV⟩ := jacobiCutBlock_invariant_proportional a b E n ha V hV₀ hstart hstep j hj
    rw [hproj j hj u hu,hV,Matrix.mulVec_smul,realProjectiveValue_smul _ hc]
    exact (jacobiCutBlockLift_projects a b E n ha hleft hright hE j hj u hu).symm
  have hn : (0 : ℝ) ≤ (n : ℝ)+1 := by positivity
  have he := cutBlock_integer_continuousOn_constant isPreconnected_Icc (hL.sub hB) hZ
    (show (n : ℝ)+1 ∈ S from ⟨hn,le_rfl⟩) (show (0 : ℝ) ∈ S from ⟨le_rfl,hn⟩)
  change L ((n : ℝ)+1)-B ((n : ℝ)+1) = L 0-B 0 at he
  have hcount := jacobiCutBlockLift_increment_eq_count a b E n ha hE
  change B ((n : ℝ)+1)-B 0 = _ at hcount
  linarith only [he,hcount]

#print axioms jacobiCut_after_projective_horizontal
#print axioms jacobiCutBlock_invariant_proportional
#print axioms jacobiCutBlockInvariantLift_increment_eq_count
end ExtendedHarper
