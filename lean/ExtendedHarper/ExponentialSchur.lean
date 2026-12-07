import ExtendedHarper.StandingWaveCutoff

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

/-- Exponential domination permits constructing the operator by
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

open Filter Topology

end ExtendedHarper
