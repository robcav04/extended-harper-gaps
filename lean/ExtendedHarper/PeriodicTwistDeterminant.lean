import ExtendedHarper.PeriodicJacobiTwist

/-! The ordinary periodic Jacobi characteristic matrix has only
three winding coefficients, with the two extreme ones coming from
the two labelled circuits. -/

noncomputable section
namespace ExtendedHarper
open scoped Matrix

private def stepOffset (a : Fin 3) : ℤ := (a.val : ℤ)-1

private def stepWeight (r V : ℤ → ℝ) (z : ℂ) (j : ℤ) (a : Fin 3) : ℂ :=
  if a = 0 then -(r (j-1) : ℂ)
  else if a = 1 then z-(V j : ℂ)
  else -(r j : ℂ)

private def periodicStepEntry (q : ℕ) (hq : 0 < q) (r V : ℤ → ℝ) (z : ℂ)
    (j k : Fin q) (a : Fin 3) : ℂ :=
  if blockIndex q hq ((j.val : ℤ)+stepOffset a) = k then stepWeight r V z (j.val : ℤ) a else 0

private theorem periodicStepEntry_sum (q : ℕ) (hq : 0 < q) (r V : ℤ → ℝ) (z w : ℂ)
    (j k : Fin q) :
    ((z : ℂ) • 1-realJacobiTwist q hq r V w) j k = ∑ a : Fin 3,
      periodicStepEntry q hq r V z j k a * w^longitudinalCell q ((j.val : ℤ)+stepOffset a) := by
  simp only [realJacobiTwist,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.add_apply,Matrix.diagonal_mul,Matrix.one_apply,Matrix.diagonal_apply,
    twistedCellShift,Fin.sum_univ_three,periodicStepEntry,stepOffset,stepWeight]
  norm_num [longitudinalCell_cast hq,blockIndex_cast]
  split_ifs <;> ring

private def twistDisplacement {q : ℕ} (a : Fin q → Fin 3) : ℤ := ∑ j, stepOffset (a j)
private def twistWinding {q : ℕ} (a : Fin q → Fin 3) : ℤ :=
  ∑ j, longitudinalCell q ((j.val : ℤ)+stepOffset (a j))

private def twistTerm (q : ℕ) (hq : 0 < q) (r V : ℤ → ℝ) (z : ℂ)
    (σ : Equiv.Perm (Fin q)) (a : Fin q → Fin 3) : ℂ :=
  Equiv.Perm.sign σ • ∏ j, periodicStepEntry q hq r V z j (σ j) (a j)

private theorem twistTerm_zero_if_off (q : ℕ) (hq : 0 < q) (r V : ℤ → ℝ) (z : ℂ)
    (σ : Equiv.Perm (Fin q)) (a : Fin q → Fin 3) (j : Fin q)
    (hj : blockIndex q hq ((j.val : ℤ)+stepOffset (a j)) ≠ σ j) :
    twistTerm q hq r V z σ a = 0 := by
  unfold twistTerm
  rw [Finset.prod_eq_zero (Finset.mem_univ j) (show periodicStepEntry q hq r V z j (σ j) (a j) = 0
    from ite_eq_right hj),smul_zero]

private theorem twistTerm_total_displacement (q : ℕ) (hq : 0 < q) (r V : ℤ → ℝ) (z : ℂ)
    (σ : Equiv.Perm (Fin q)) (a : Fin q → Fin 3) (ha : twistTerm q hq r V z σ a ≠ 0) :
    twistDisplacement a = (q : ℤ)*twistWinding a := by
  have hc (j : Fin q) : blockIndex q hq ((j.val : ℤ)+stepOffset (a j)) = σ j := by
    by_contra h
    exact ha (twistTerm_zero_if_off q hq r V z σ a j h)
  have he (j : Fin q) := longitudinalCell_decompose q hq ((j.val : ℤ)+stepOffset (a j))
  simp_rw [hc] at he
  have ht : (∑ j : Fin q, ((j.val : ℤ)+stepOffset (a j))) =
      ∑ j : Fin q, (((σ j).val : ℤ)+longitudinalCell q ((j.val : ℤ)+stepOffset (a j))*(q : ℤ)) :=
    Finset.sum_congr rfl (fun j _ => he j)
  simp only [Finset.sum_add_distrib,← Finset.sum_mul] at ht
  rw [show (∑ j : Fin q, ((σ j).val : ℤ)) = ∑ j : Fin q, (j.val : ℤ) from Equiv.sum_comp σ (fun j : Fin q => (j.val : ℤ))] at ht
  simp only [add_left_cancel_iff] at ht
  unfold twistDisplacement twistWinding
  exact ht.trans (mul_comm _ _)

private theorem twistDisplacement_bounds {q : ℕ} (a : Fin q → Fin 3) :
    -(q : ℤ) ≤ twistDisplacement a ∧ twistDisplacement a ≤ (q : ℤ) := by
  have h (j : Fin q) : (-1 : ℤ) ≤ stepOffset (a j) ∧ stepOffset (a j) ≤ 1 := by
    unfold stepOffset
    have := (a j).isLt
    omega
  unfold twistDisplacement
  exact ⟨by simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin q))) (fun j _ => (h j).1),
    by simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin q))) (fun j _ => (h j).2)⟩

private theorem twistTerm_winding_mem (q : ℕ) (hq : 0 < q) (r V : ℤ → ℝ) (z : ℂ)
    (σ : Equiv.Perm (Fin q)) (a : Fin q → Fin 3) (ha : twistTerm q hq r V z σ a ≠ 0) :
    twistWinding a ∈ ({-1,0,1} : Finset ℤ) := by
  obtain ⟨ha₁,ha₂⟩ := twistDisplacement_bounds a
  rw [twistTerm_total_displacement q hq r V z σ a ha] at ha₁ ha₂
  have hq' : 0 < (q : ℤ) := by positivity
  have hlo : -1 ≤ twistWinding a := by
    by_contra! h
    have hh := mul_lt_mul_of_pos_left h hq'
    linarith
  have hhi : twistWinding a ≤ 1 := by
    by_contra! h
    have hh := mul_lt_mul_of_pos_left h hq'
    linarith
  simp only [Finset.mem_insert,Finset.mem_singleton]
  omega

def realJacobiTwistCoefficient (q : ℕ) (hq : 0 < q) (r V : ℤ → ℝ) (z : ℂ) (m : ℤ) : ℂ :=
  ∑ σ : Equiv.Perm (Fin q), ∑ a : Fin q → Fin 3,
    if twistWinding a = m then twistTerm q hq r V z σ a else 0

private theorem prod_zpow_sum_of_ne_zero {q : ℕ} {w : ℂ} (hw : w ≠ 0) (d : Fin q → ℤ) :
    ∏ j, w^d j = w^(∑ j, d j) := by
  classical
  suffices ∀ s : Finset (Fin q), ∏ j ∈ s, w^d j = w^(∑ j ∈ s, d j) from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    simp [hj,ih,zpow_add₀ hw]

theorem realJacobiTwist_det_laurent (q : ℕ) (hq : 0 < q) (r V : ℤ → ℝ) (z w : ℂ) (hw : w ≠ 0) :
    (((z : ℂ) • 1-realJacobiTwist q hq r V w)).det =
      windingLaurent (realJacobiTwistCoefficient q hq r V z (-1))
        (realJacobiTwistCoefficient q hq r V z 0) (realJacobiTwistCoefficient q hq r V z 1) w := by
  classical
  rw [← Matrix.det_transpose,Matrix.det_apply]
  simp only [Matrix.transpose_apply,periodicStepEntry_sum,Fintype.prod_sum,Finset.smul_sum,
    Finset.prod_mul_distrib,← smul_mul_assoc,prod_zpow_sum_of_ne_zero hw]
  change (∑ σ : Equiv.Perm (Fin q), ∑ a : Fin q → Fin 3,
    twistTerm q hq r V z σ a * w^(twistWinding a)) = _
  let W : Finset ℤ := {-1,0,1}
  have he (σ : Equiv.Perm (Fin q)) (a : Fin q → Fin 3) :
      twistTerm q hq r V z σ a * w^(twistWinding a) =
      ∑ m ∈ W,
        (if twistWinding a = m then twistTerm q hq r V z σ a else 0)*w^m := by
    by_cases ha : twistTerm q hq r V z σ a = 0
    · simp [ha]
    · have hm : twistWinding a ∈ W := twistTerm_winding_mem q hq r V z σ a ha
      symm
      rw [Finset.sum_eq_single_of_mem _ hm]
      · simp
      · intro m _ hm'
        simp [Ne.symm hm']
  simp_rw [he]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin q → Fin 3))) (t := W),
    Finset.sum_comm (s := (Finset.univ : Finset (Equiv.Perm (Fin q)))) (t := W)]
  simp only [← Finset.sum_mul]
  change (∑ m ∈ W, realJacobiTwistCoefficient q hq r V z m * w^m) = _
  unfold W windingLaurent
  rw [Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({0,1} : Finset ℤ)),
    Finset.sum_insert (by decide : (0 : ℤ) ∉ ({1} : Finset ℤ)),Finset.sum_singleton]
  simp [add_assoc]

private theorem twistExtreme {q : ℕ} (a : Fin q → Fin 3) (c : Fin 3) (hc : c ≠ 1)
    (h : twistDisplacement a = (q : ℤ)*stepOffset c) : a = fun _ => c := by
  funext j
  have hb (k : Fin q) : (-1 : ℤ) ≤ stepOffset (a k) ∧ stepOffset (a k) ≤ 1 := by
    unfold stepOffset
    have := (a k).isLt
    omega
  fin_cases c
  · apply Fin.ext
    change (a j).val = 0
    by_contra hj
    have hh : (∑ _k : Fin q, (-1 : ℤ)) < twistDisplacement a :=
      Finset.sum_lt_sum (fun k _ => (hb k).1) ⟨j,Finset.mem_univ _,by
        unfold stepOffset
        omega⟩
    norm_num [stepOffset] at h hh
    omega
  · exact False.elim (hc rfl)
  · apply Fin.ext
    change (a j).val = 2
    by_contra hj
    have ha := (a j).isLt
    have hh : twistDisplacement a < ∑ _k : Fin q, (1 : ℤ) :=
      Finset.sum_lt_sum (fun k _ => (hb k).2) ⟨j,Finset.mem_univ _,by
        unfold stepOffset
        omega⟩
    norm_num [stepOffset] at h hh
    omega

private theorem realJacobiTwistCoefficient_extreme (q : ℕ) (hq : 0 < q)
    (r V : ℤ → ℝ) (z : ℂ) (hr : ∀ j, r j ≠ 0) (c : Fin 3) (hc : c ≠ 1) :
    realJacobiTwistCoefficient q hq r V z (stepOffset c) =
      Equiv.Perm.sign (blockSiteShift q hq (stepOffset c)) •
        ∏ j : Fin q, stepWeight r V z (j.val : ℤ) c := by
  classical
  let a₀ : Fin q → Fin 3 := fun _ => c
  let σ₀ := blockSiteShift q hq (stepOffset c)
  have he (j : Fin q) : periodicStepEntry q hq r V z j (σ₀ j) (a₀ j) =
      stepWeight r V z (j.val : ℤ) c := by
    exact ite_eq_left (show blockIndex q hq ((j.val : ℤ)+stepOffset c) = σ₀ j from rfl)
  have hn (j : Fin q) : stepWeight r V z (j.val : ℤ) c ≠ 0 := by
    unfold stepWeight
    by_cases h : c = 0
    · exact (ite_eq_left h).trans_ne (neg_ne_zero.mpr (by exact_mod_cast hr ((j.val : ℤ)-1)))
    · rw [ite_eq_right h,ite_eq_right hc]
      exact neg_ne_zero.mpr (by exact_mod_cast hr (j.val : ℤ))
  have ht : twistTerm q hq r V z σ₀ a₀ =
      Equiv.Perm.sign σ₀ • ∏ j : Fin q, stepWeight r V z (j.val : ℤ) c := by
    simp only [twistTerm,he]
  have hn' : twistTerm q hq r V z σ₀ a₀ ≠ 0 := by
    rw [ht,Units.smul_def,zsmul_eq_mul]
    exact mul_ne_zero (by exact_mod_cast (Units.ne_zero (Equiv.Perm.sign σ₀)))
      (Finset.prod_ne_zero_iff.mpr fun j _ => hn j)
  have hm : twistWinding a₀ = stepOffset c := by
    have h := twistTerm_total_displacement q hq r V z σ₀ a₀ hn'
    have hh : twistDisplacement a₀ = (q : ℤ)*stepOffset c := by simp [twistDisplacement,a₀]
    rw [hh] at h
    exact (mul_left_cancel₀ (by omega : (q : ℤ) ≠ 0) h).symm
  have hforce (σ : Equiv.Perm (Fin q)) (a : Fin q → Fin 3)
      (h : twistTerm q hq r V z σ a ≠ 0) (hw : twistWinding a = stepOffset c) :
      a = a₀ ∧ σ = σ₀ := by
    have hd := twistTerm_total_displacement q hq r V z σ a h
    rw [hw] at hd
    have ha := twistExtreme a c hc hd
    refine ⟨ha,?_⟩
    subst a
    apply Equiv.ext
    intro j
    by_contra he'
    exact h (twistTerm_zero_if_off q hq r V z σ a₀ j (Ne.symm he'))
  unfold realJacobiTwistCoefficient
  rw [Finset.sum_eq_single_of_mem σ₀ (Finset.mem_univ _)]
  · rw [Finset.sum_eq_single_of_mem a₀ (Finset.mem_univ _),ite_eq_left hm,ht]
    intro a _ hna
    split_ifs with hw
    · by_contra h
      exact hna (hforce σ₀ a h hw).1
    · rfl
  · intro σ _ hns
    apply Finset.sum_eq_zero
    intro a _
    split_ifs with hw
    · by_contra h
      exact hns (hforce σ a h hw).2
    · rfl

theorem realJacobiTwistCoefficient_forward (q : ℕ) (hq : 0 < q)
    (r V : ℤ → ℝ) (z : ℂ) (hr : ∀ j, r j ≠ 0) :
    realJacobiTwistCoefficient q hq r V z 1 =
      Equiv.Perm.sign (blockSiteShift q hq 1) • ∏ j : Fin q, -(r (j.val : ℤ) : ℂ) := by
  simpa [stepOffset,stepWeight] using
    realJacobiTwistCoefficient_extreme q hq r V z hr 2 (by decide)

theorem realJacobiTwistCoefficient_backward (q : ℕ) (hq : 0 < q)
    (r V : ℤ → ℝ) (z : ℂ) (hr : ∀ j, r j ≠ 0) :
    realJacobiTwistCoefficient q hq r V z (-1) =
      Equiv.Perm.sign (blockSiteShift q hq (-1)) • ∏ j : Fin q, -(r ((j.val : ℤ)-1) : ℂ) := by
  simpa [stepOffset,stepWeight] using
    realJacobiTwistCoefficient_extreme q hq r V z hr 0 (by decide)

theorem realJacobiTwistCoefficient_opposite (q : ℕ) (hq : 0 < q)
    (r V : ℤ → ℝ) (z : ℂ) (hr : ∀ j, r j ≠ 0) (hp : Function.Periodic r (q : ℤ)) :
    realJacobiTwistCoefficient q hq r V z (-1) = realJacobiTwistCoefficient q hq r V z 1 := by
  rw [realJacobiTwistCoefficient_forward q hq r V z hr,realJacobiTwistCoefficient_backward q hq r V z hr]
  have he (j : Fin q) : r ((j.val : ℤ)-1) = r ((blockSiteShift q hq (-1) j).val : ℤ) := by
    have h := longitudinalCell_decompose q hq ((j.val : ℤ)-1)
    conv_lhs => rw [h]
    have ht := (hp.zsmul (longitudinalCell q ((j.val : ℤ)-1)))
      (((blockIndex q hq ((j.val : ℤ)-1)).val : ℤ))
    rw [zsmul_eq_mul] at ht
    exact ht
  simp_rw [he]
  rw [Equiv.prod_comp (blockSiteShift q hq (-1)) (fun j => -(r (j.val : ℤ) : ℂ))]
  have h₁ : blockSiteShift q hq (-1) = (blockSiteShift q hq 1)⁻¹ := by
    ext j
    rfl
  rw [h₁,Equiv.Perm.sign_inv]

theorem realJacobiTwistCoefficient_forward_norm (q : ℕ) (hq : 0 < q)
    (r V : ℤ → ℝ) (z : ℂ) (hr : ∀ j, 0 < r j) :
    ‖realJacobiTwistCoefficient q hq r V z 1‖ = ∏ j : Fin q, r (j.val : ℤ) := by
  rw [realJacobiTwistCoefficient_forward q hq r V z (fun j => (hr j).ne'),Units.smul_def,norm_zsmul (𝕜 := ℝ),
    Real.norm_eq_abs,← Int.cast_abs,Equiv.Perm.sign_abs,Int.cast_one,one_mul,norm_prod]
  simp [Real.norm_eq_abs,abs_of_pos (hr _)]

#print axioms realJacobiTwist_det_laurent
#print axioms realJacobiTwistCoefficient_opposite
#print axioms realJacobiTwistCoefficient_forward_norm

end ExtendedHarper
