import ExtendedHarper.StandingWaveSplice

/-! Absolute row and column sums of the spatial Green kernel. -/

noncomputable section

namespace ExtendedHarper

open scoped ENNReal

def expDecay (γ : ℝ) (j : ℤ) : ℝ :=
  Real.exp (-γ*|(j : ℝ)|)

theorem expDecay_nat (γ : ℝ) (n : ℕ) : expDecay γ (n : ℤ) = (Real.exp (-γ))^n := by
  unfold expDecay
  rw [Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _),mul_comm,Real.exp_nat_mul]

theorem expDecay_neg (γ : ℝ) (j : ℤ) : expDecay γ (-j) = expDecay γ j := by
  simp only [expDecay,Int.cast_neg,abs_neg]

theorem expDecay_hasSum (γ : ℝ) (hγ : 0 < γ) :
    HasSum (expDecay γ) (1+2/(Real.exp γ-1)) := by
  let q := Real.exp (-γ)
  have hq : 0 ≤ q := (Real.exp_pos _).le
  have hq' : q < 1 := by simpa only [q,Real.exp_zero] using
    (Real.exp_lt_exp.mpr (neg_neg_of_pos hγ) : Real.exp (-γ) < Real.exp (0:ℝ))
  have hgeom : HasSum (fun n : ℕ => q^n) (1-q)⁻¹ := hasSum_geometric_of_lt_one hq hq'
  have hn : HasSum (fun n : ℕ => expDecay γ n) (1-q)⁻¹ := by
    simpa only [expDecay_nat,q] using hgeom
  have hm : HasSum (fun n : ℕ => expDecay γ (-(n+1))) ((1-q)⁻¹*q) := by
    simpa only [expDecay_neg,← Nat.cast_succ,expDecay_nat,pow_succ,q] using hgeom.mul_right q
  have h := hn.of_nat_of_neg_add_one hm
  have hR : (1-q)⁻¹+(1-q)⁻¹*q = 1+2/(Real.exp γ-1) := by
    rw [show q = (Real.exp γ)⁻¹ by simp [q,Real.exp_neg]]
    have hpos : 1 < Real.exp γ := by simpa only [Real.exp_zero] using
      (Real.exp_lt_exp.mpr hγ : Real.exp (0:ℝ) < Real.exp γ)
    have hg : Real.exp γ ≠ 0 := (Real.exp_pos _).ne'
    have hg' : Real.exp γ - 1 ≠ 0 := (sub_pos.mpr hpos).ne'
    field_simp
    ring
  exact hR ▸ h

theorem sum_expDecay_le (γ : ℝ) (hγ : 0 < γ) :
    ∑' j : ℤ, expDecay γ j ≤ 1+2/γ := by
  rw [(expDecay_hasSum γ hγ).tsum_eq]
  have h : γ ≤ Real.exp γ-1 := by linarith [Real.add_one_le_exp γ]
  exact add_le_add_right (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) hγ h) _

theorem expDecay_translate_hasSum (γ : ℝ) (hγ : 0 < γ) (p : ℤ) :
    HasSum (fun j : ℤ => expDecay γ (j-p)) (1+2/(Real.exp γ-1)) := by
  exact (Equiv.subRight p).hasSum_iff.mpr (expDecay_hasSum γ hγ)

theorem expDecay_translate_tsum (γ : ℝ) (hγ : 0 < γ) (p : ℤ) :
    ∑' j : ℤ, expDecay γ (j-p) = 1+2/(Real.exp γ-1) :=
  (expDecay_translate_hasSum γ hγ p).tsum_eq

#print axioms expDecay_hasSum

/-- Exponential domination permits constructing the actual operator by
summing its bounded diagonals in operator norm. The norm estimate used
for the residual is obtained separately by applying Schur's test. -/
def kernelDiagonal (K : ℤ → ℤ → ℂ) (γ M : ℝ) (hM : 0 ≤ M)
    (hK : ∀ j p, ‖K j p‖ ≤ M*expDecay γ (j-p)) (n : ℤ) : RowOperator :=
  weightedRowShift n (fun j => K j (j+n)) (M*expDecay γ n) (mul_nonneg hM (Real.exp_pos _).le)
    (fun j => by
      simpa only [sub_add_cancel_left,expDecay_neg] using hK j (j+n))

theorem kernelDiagonal_norm_summable (K : ℤ → ℤ → ℂ) (γ M : ℝ) (hγ : 0 < γ) (hM : 0 ≤ M)
    (hK : ∀ j p, ‖K j p‖ ≤ M*expDecay γ (j-p)) :
    Summable (fun n => ‖kernelDiagonal K γ M hM hK n‖) := by
  refine ((expDecay_hasSum γ hγ).summable.mul_left M).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
  intro n
  exact weightedRowShift_norm_le _ _ _ _ _

def exponentialKernelOperator (K : ℤ → ℤ → ℂ) (γ M : ℝ) (hM : 0 ≤ M)
    (hK : ∀ j p, ‖K j p‖ ≤ M*expDecay γ (j-p)) : RowOperator :=
  ∑' n : ℤ, kernelDiagonal K γ M hM hK n

theorem exponentialKernelOperator_apply (K : ℤ → ℤ → ℂ) (γ M : ℝ)
    (hγ : 0 < γ) (hM : 0 ≤ M) (hK : ∀ j p, ‖K j p‖ ≤ M*expDecay γ (j-p))
    (u : Row) (j : ℤ) :
    exponentialKernelOperator K γ M hM hK u j = ∑' p : ℤ, K j p * u p := by
  let L := (lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 j).comp (ContinuousLinearMap.apply ℂ Row u)
  have hs := (kernelDiagonal_norm_summable K γ M hγ hM hK).of_norm
  have he := L.map_tsum hs
  change exponentialKernelOperator K γ M hM hK u j = _ at he
  rw [he]
  change (∑' n : ℤ, K j (j+n)*u (j+n)) = _
  have h := (Equiv.addRight j).tsum_eq (fun p : ℤ => K j p*u p)
  change (∑' n : ℤ, K j (n+j)*u (n+j)) = _ at h
  simpa only [add_comm] using h

theorem exponentialKernelOperator_single (K : ℤ → ℤ → ℂ) (γ M : ℝ)
    (hγ : 0 < γ) (hM : 0 ≤ M) (hK : ∀ j p, ‖K j p‖ ≤ M*expDecay γ (j-p))
    (p : ℤ) (z : ℂ) (j : ℤ) :
    exponentialKernelOperator K γ M hM hK (lp.single 2 p z) j = K j p*z := by
  rw [exponentialKernelOperator_apply _ _ _ hγ]
  rw [tsum_eq_single p]
  · rw [lp.single_apply_self]
  · intro i hi
    rw [lp.single_apply_ne (E := fun _ : ℤ => ℂ) _ _ _ hi,mul_zero]

theorem exponentialKernelOperator_norm_bound (K : ℤ → ℤ → ℂ) (γ M : ℝ)
    (hγ : 0 < γ) (hM : 0 ≤ M) (hK : ∀ j p, ‖K j p‖ ≤ M*expDecay γ (j-p)) :
    ‖exponentialKernelOperator K γ M hM hK‖ ≤ M*(1+2/(Real.exp γ-1)) := by
  unfold exponentialKernelOperator
  apply (norm_tsum_le_tsum_norm (kernelDiagonal_norm_summable K γ M hγ hM hK)).trans
  have hk (n : ℤ) : ‖kernelDiagonal K γ M hM hK n‖ ≤ M*expDecay γ n :=
    weightedRowShift_norm_le n _ _ _ _
  have hh := (kernelDiagonal_norm_summable K γ M hγ hM hK).tsum_le_tsum
    hk ((expDecay_hasSum γ hγ).summable.mul_left M)
  simpa only [tsum_mul_left,(expDecay_hasSum γ hγ).tsum_eq] using hh

theorem expDecay_summable_rows_cols (γ : ℝ) (hγ : 0 < γ) (j : ℤ) :
    HasSum (fun p : ℤ => expDecay γ (j-p)) (1+2/(Real.exp γ-1)) ∧
      HasSum (fun p : ℤ => expDecay γ (p-j)) (1+2/(Real.exp γ-1)) := by
  refine ⟨?_,expDecay_translate_hasSum γ hγ j⟩
  simpa only [show ∀ p : ℤ, j-p = -(p-j) by intros; ring,expDecay_neg] using
    expDecay_translate_hasSum γ hγ j

theorem exponentialKernel_abs_sums (K : ℤ → ℤ → ℂ) (γ M : ℝ)
    (hγ : 0 < γ) (_hM : 0 ≤ M) (hK : ∀ j p, ‖K j p‖ ≤ M*expDecay γ (j-p)) (j : ℤ) :
    (Summable fun p => ‖K j p‖) ∧ (Summable fun p => ‖K p j‖) ∧
      (∑' p, ‖K j p‖) ≤ M*(1+2/(Real.exp γ-1)) ∧
      (∑' p, ‖K p j‖) ≤ M*(1+2/(Real.exp γ-1)) := by
  obtain ⟨hR,hC⟩ := expDecay_summable_rows_cols γ hγ j
  have hR' := hR.mul_left M
  have hC' := hC.mul_left M
  have hr := hR'.summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hK j)
  have hc := hC'.summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => hK p j)
  exact ⟨hr,hc,hR'.tsum_eq ▸ hr.tsum_le_tsum (hK j) hR'.summable,
    hC'.tsum_eq ▸ hc.tsum_le_tsum (fun p => hK p j) hC'.summable⟩

#print axioms exponentialKernelOperator_single
#print axioms exponentialKernel_abs_sums

private theorem weighted_finite_CauchySchwarz (S : Finset ℤ) (K : ℤ → ℂ) (u : ℤ → ℂ) :
    ‖∑ p ∈ S, K p*u p‖^2 ≤ (∑ p ∈ S, ‖K p‖)*(∑ p ∈ S, ‖K p‖*‖u p‖^2) := by
  have hn : ‖∑ p ∈ S, K p*u p‖ ≤ ∑ p ∈ S, ‖K p‖*‖u p‖ := by
    simpa only [norm_mul] using norm_sum_le S (fun p => K p*u p)
  apply (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
  · intro i hi
    positivity
  · intro i hi
    positivity
  · intro i hi
    rw [mul_pow]
    exact le_of_eq (by ring)

private theorem exponentialKernelOperator_cut_apply (K : ℤ → ℤ → ℂ) (γ M : ℝ)
    (hγ : 0 < γ) (hM : 0 ≤ M) (hK : ∀ j p, ‖K j p‖ ≤ M*expDecay γ (j-p))
    (S : Finset ℤ) (u : ℤ → ℂ) (j : ℤ) :
    exponentialKernelOperator K γ M hM hK (cutRow S u) j =
      ∑ p ∈ S, K j p*u p := by
  unfold cutRow
  simp only [map_sum,lp.coeFn_sum,Finset.sum_apply,
    exponentialKernelOperator_single K γ M hγ hM hK]

private theorem kernel_schur_cut_norm_sq (K : ℤ → ℤ → ℂ) (γ M A B : ℝ)
    (hγ : 0 < γ) (hM : 0 ≤ M) (hK : ∀ j p, ‖K j p‖ ≤ M*expDecay γ (j-p))
    (hA : 0 ≤ A) (_hB : 0 ≤ B)
    (hrow : ∀ j, (∑' p, ‖K j p‖) ≤ A) (hcol : ∀ p, (∑' j, ‖K j p‖) ≤ B)
    (S : Finset ℤ) (u : ℤ → ℂ) :
    ‖exponentialKernelOperator K γ M hM hK (cutRow S u)‖^2 ≤ A*B*‖cutRow S u‖^2 := by
  let T := exponentialKernelOperator K γ M hM hK
  have hrow' (j : ℤ) (I : Finset ℤ) : (∑ p ∈ I, ‖K j p‖) ≤ A :=
    (((exponentialKernel_abs_sums K γ M hγ hM hK j).1).sum_le_tsum I (fun _ _ => norm_nonneg _)).trans (hrow j)
  have hcol' (p : ℤ) (I : Finset ℤ) : (∑ j ∈ I, ‖K j p‖) ≤ B :=
    (((exponentialKernel_abs_sums K γ M hγ hM hK p).2.1).sum_le_tsum I (fun _ _ => norm_nonneg _)).trans (hcol p)
  have he (j : ℤ) : ‖T (cutRow S u) j‖^2 ≤ A*(∑ p ∈ S, ‖K j p‖*‖u p‖^2) := by
    rw [show T (cutRow S u) j = _ from exponentialKernelOperator_cut_apply K γ M hγ hM hK S u j]
    exact (weighted_finite_CauchySchwarz S (K j) u).trans
      (mul_le_mul_of_nonneg_right (hrow' j S) (Finset.sum_nonneg (fun _ _ => by positivity)))
  have hs := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (T (cutRow S u))
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  simp only [h2,Real.rpow_two] at hs
  change ‖T (cutRow S u)‖^2 ≤ _
  rw [hs,cutRow_norm_sq]
  apply Real.tsum_le_of_sum_le (fun _ => by positivity)
  intro I
  calc
    _ ≤ ∑ j ∈ I, A*(∑ p ∈ S, ‖K j p‖*‖u p‖^2) := Finset.sum_le_sum (fun j _ => he j)
    _ = A*(∑ p ∈ S, (∑ j ∈ I, ‖K j p‖)*‖u p‖^2) := by
      rw [← Finset.mul_sum,Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ ≤ A*(∑ p ∈ S, B*‖u p‖^2) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun p _ => mul_le_mul_of_nonneg_right
        (hcol' p I) (by positivity))) hA
    _ = _ := by rw [← Finset.mul_sum,mul_assoc]

open Filter Topology

/-- Infinite ℓ² Schur test by weighted Cauchy–Schwarz on each row
and the column sum bound, first for a finite input cut and then by
density. No kernel symmetry is needed. -/
theorem exponentialKernel_schur_bound (K : ℤ → ℤ → ℂ) (γ M A B : ℝ)
    (hγ : 0 < γ) (hM : 0 ≤ M) (hK : ∀ j p, ‖K j p‖ ≤ M*expDecay γ (j-p))
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hrow : ∀ j, (∑' p, ‖K j p‖) ≤ A) (hcol : ∀ p, (∑' j, ‖K j p‖) ≤ B) :
    ‖exponentialKernelOperator K γ M hM hK‖ ≤ Real.sqrt (A*B) := by
  let T := exponentialKernelOperator K γ M hM hK
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro u
  have hs : Tendsto (fun S : Finset ℤ => cutRow S u) atTop (𝓝 u) :=
    lp.hasSum_single (by norm_num) u
  have hnet : ∀ S : Finset ℤ, ‖T (cutRow S u)‖ ≤ Real.sqrt (A*B)*‖cutRow S u‖ := by
    intro S
    have hi := kernel_schur_cut_norm_sq K γ M A B hγ hM hK hA hB hrow hcol S u
    have he : (Real.sqrt (A*B)*‖cutRow S u‖)^2 = A*B*‖cutRow S u‖^2 := by
      rw [mul_pow,Real.sq_sqrt (by positivity)]
    exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) (he ▸ hi)
  exact le_of_tendsto_of_tendsto (T.continuous.continuousAt.tendsto.comp hs).norm
    (tendsto_const_nhds.mul hs.norm) (Eventually.of_forall hnet)

#print axioms exponentialKernel_schur_bound

end ExtendedHarper
