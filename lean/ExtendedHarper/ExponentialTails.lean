import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import ExtendedHarper.ReflectedOperator

/-! Square-summable exponentially decaying tails, spliced at the centre with an exact
central force and separate defects on the two half-lines; used for the decaying waves of
the weak gap (Proposition 3.3 and Appendix A.1). -/

noncomputable section
namespace ExtendedHarper
open scoped ComplexConjugate ENNReal

def exponentialTail (b : ℝ) (j : ℤ) : ℝ := Real.exp (-b * |(j : ℝ)|)

private theorem tail_nat (b : ℝ) (n : ℕ) :
    exponentialTail b n = Real.exp (-b) ^ n := by
  simp only [exponentialTail, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n : 0 ≤ (n : ℝ))]
  rw [mul_comm, Real.exp_nat_mul]

private theorem exponentialTail_neg (b : ℝ) (j : ℤ) : exponentialTail b (-j) = exponentialTail b j := by
  simp [exponentialTail]

private theorem tail_sq (b : ℝ) (j : ℤ) : exponentialTail b j ^ 2 = exponentialTail (2*b) j := by
  rw [exponentialTail, ← Real.exp_nat_mul, exponentialTail]
  congr 1
  push_cast
  ring

theorem tail_hasSum (b : ℝ) (hb : 0 < b) :
    HasSum (exponentialTail b) (1 + 2 / (Real.exp b - 1)) := by
  let q := Real.exp (-b)
  have hq : 0 ≤ q := (Real.exp_pos _).le
  have hq' : q < 1 := by
    simpa [q] using Real.exp_lt_exp.mpr (show -b < 0 by linarith)
  have hgeom : HasSum (fun n : ℕ => q^n) (1-q)⁻¹ := hasSum_geometric_of_lt_one hq hq'
  have hn : HasSum (fun n : ℕ => exponentialTail b n) (1-q)⁻¹ := by
    simpa only [tail_nat, q] using hgeom
  have hm : HasSum (fun n : ℕ => exponentialTail b (-(n+1))) ((1-q)⁻¹*q) := by
    simpa only [exponentialTail_neg, ← Nat.cast_succ, tail_nat, pow_succ, q] using hgeom.mul_right q
  have h := hn.of_nat_of_neg_add_one hm
  have he : 1 < Real.exp b := by simpa using Real.exp_lt_exp.mpr hb
  have hR : (1-q)⁻¹ + (1-q)⁻¹*q = 1 + 2/(Real.exp b-1) := by
    dsimp only [q]
    rw [Real.exp_neg]
    field_simp [(Real.exp_pos b).ne', (sub_pos.mpr he).ne']
    ring
  exact hR ▸ h

private theorem tail_sum_bound (b : ℝ) (hb : 0 < b) :
    (∑' j : ℤ, exponentialTail (2*b) j) ≤ 1 + 1/b := by
  rw [(tail_hasSum _ (by positivity)).tsum_eq]
  have h : 2*b ≤ Real.exp (2*b) - 1 := by linarith [Real.add_one_le_exp (2*b)]
  calc
    _ ≤ 1 + 2/(2*b) := add_le_add_right (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (by positivity) h) _
    _ = _ := by field_simp

private theorem tail_squares_summable {f : ℤ → ℂ} {b M : ℝ}
    (hb : 0 < b) (hf : ∀ j, ‖f j‖ ≤ M * exponentialTail b j) :
    Summable (fun j => ‖f j‖ ^ 2) := by
  refine ((tail_hasSum (2*b) (by positivity)).summable.mul_left (M^2))
    |>.of_nonneg_of_le (fun j => sq_nonneg _) (fun j => ?_)
  rw [← tail_sq, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hf j) 2

/-- A pointwise two-sided exponential tail defines an ℓ² row. -/
def exponentialTailRow (f : ℤ → ℂ) (b M : ℝ) (hb : 0 < b)
    (hf : ∀ j, ‖f j‖ ≤ M * exponentialTail b j) : Row :=
  ⟨f, (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).2
    (by simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using tail_squares_summable hb hf)⟩

@[simp] theorem tailRow_apply (f : ℤ → ℂ) (b M : ℝ) (hb : 0 < b)
    (hf : ∀ j, ‖f j‖ ≤ M * exponentialTail b j) (j : ℤ) :
    exponentialTailRow f b M hb hf j = f j := rfl

/-- The squared norm has the inverse decay-rate scale. -/
theorem tailRow_norm_sq (f : ℤ → ℂ) (b M : ℝ) (hb : 0 < b)
    (hf : ∀ j, ‖f j‖ ≤ M * exponentialTail b j) :
    ‖exponentialTailRow f b M hb hf‖^2 ≤ M^2 * (1+1/b) := by
  have he := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (exponentialTailRow f b M hb hf)
  rw [ENNReal.toReal_ofNat, Real.rpow_two] at he
  simp_rw [Real.rpow_two, tailRow_apply] at he
  rw [he]
  refine (Summable.tsum_le_tsum (fun j => ?_) (tail_squares_summable hb hf)
    ((tail_hasSum (2*b) (by positivity)).summable.mul_left (M^2))).trans ?_
  · rw [← tail_sq, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hf j) 2
  · rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (tail_sum_bound b hb) (sq_nonneg _)

/-- The exponential carrier at complex offset, with the analytic
branch sign fixing the direction of decay. -/
def complexCarrier (t : ℂ) (j : ℤ) : ℂ :=
  Complex.exp (t * Complex.I * (j : ℂ))

theorem complexCarrier_norm (t : ℂ) (j : ℤ) :
    ‖complexCarrier t j‖ = Real.exp (-t.im * (j : ℝ)) := by
  rw [complexCarrier, Complex.norm_exp]
  simp [Complex.mul_re]

/-- Degenerate central amplitudes do not affect the tail estimates:
the damping comes solely from the imaginary offsets. -/
theorem complexCarrier_halflines (ts μ v : ℝ) (Y : ℂ) (j : ℤ) :
    (j ≤ 0 → ‖complexCarrier ((ts : ℂ) - (μ : ℂ)*Complex.I*Y/(v : ℂ)) j‖ =
      exponentialTail (μ*Y.re/v) j) ∧
    (0 ≤ j → ‖complexCarrier ((ts : ℂ) + (μ : ℂ)*Complex.I*Y/(v : ℂ)) j‖ =
      exponentialTail (μ*Y.re/v) j) := by
  have hq : (((μ : ℂ)*Complex.I*Y/(v : ℂ))).im = μ * Y.re / v := by
    rw [Complex.div_im]
    simp
    by_cases h : v = 0
    · simp [h]
    · field_simp [h]
  constructor
  · intro hj
    rw [complexCarrier_norm, Complex.sub_im, Complex.ofReal_im, hq, exponentialTail,
      abs_of_nonpos (by exact_mod_cast hj : (j : ℝ) ≤ 0)]
    congr 1
    ring
  · intro hj
    rw [complexCarrier_norm, Complex.add_im, Complex.ofReal_im, hq, exponentialTail,
      abs_of_nonneg (by exact_mod_cast hj : 0 ≤ (j : ℝ)), zero_add]

/-- The separate waves may grow on the unused halfline and need not be ℓ². -/
def waveDefect (β V : ℤ → ℂ) (E : ℂ) (f : ℤ → ℂ) (j : ℤ) : ℂ :=
  E * f j - (conj (β (j-1)) * f (j-1) + V j * f j + β j * f (j+1))

/-- The two products have the same value at the join. -/
def splicedWave (L R : ℤ → ℂ) (j : ℤ) : ℂ :=
  if j ≤ 0 then R 0 * L j else L 0 * R j

private theorem splicedWave_left (L R : ℤ → ℂ) {j : ℤ} (hj : j ≤ 0) :
    splicedWave L R j = R 0 * L j := ite_eq_left hj

private theorem splicedWave_right (L R : ℤ → ℂ) {j : ℤ} (hj : 0 ≤ j) :
    splicedWave L R j = L 0 * R j := by
  by_cases h : j = 0
  · subst h
    simp [splicedWave, mul_comm]
  · exact ite_eq_right (lt_of_le_of_ne hj (Ne.symm h)).not_ge

theorem splicedWave_defect_left (β V L R : ℤ → ℂ) (E : ℂ) {j : ℤ} (hj : j < 0) :
    waveDefect β V E (splicedWave L R) j =
      R 0 * waveDefect β V E L j := by
  unfold waveDefect
  rw [splicedWave_left L R (j := j-1) (by omega), splicedWave_left _ _ hj.le,
    splicedWave_left L R (j := j+1) (by omega)]
  ring

theorem splicedWave_defect_right (β V L R : ℤ → ℂ) (E : ℂ) {j : ℤ} (hj : 0 < j) :
    waveDefect β V E (splicedWave L R) j =
      L 0 * waveDefect β V E R j := by
  unfold waveDefect
  rw [splicedWave_right L R (j := j-1) (by omega), splicedWave_right _ _ hj.le,
    splicedWave_right L R (j := j+1) (by omega)]
  ring

/-- The exact force includes the residual of the left approximate wave. -/
theorem splicedWave_defect_at_zero (β V L R : ℤ → ℂ) (E : ℂ) :
    waveDefect β V E (splicedWave L R) 0 =
      β 0 * (R 0 * L 1 - L 0 * R 1) + R 0 * waveDefect β V E L 0 := by
  unfold waveDefect
  rw [splicedWave_left _ _ (by omega), splicedWave_left _ _ (by omega),
    splicedWave_right _ _ (by omega)]
  simp only [zero_add]
  ring

/-- The normalized splice is a vector in the row Hilbert space.
Its source error is exactly zero. Away from the source the original
residual bounds control its entire ℓ² defect. -/
theorem splicedWave_row_equation {J : RowOperator}
    (β V L R : ℤ → ℂ) (E F : ℂ) {b M η : ℝ}
    (hb : 0 < b) (hM : 0 ≤ M) (hη : 0 ≤ η) (hF : F ≠ 0)
    (hJ : ∀ (u : Row) (j : ℤ), J u j =
      conj (β (j-1)) * u (j-1) + V j * u j + β j * u (j+1))
    (hL : ∀ j ≤ 0, ‖L j‖ ≤ M * exponentialTail b j)
    (hR : ∀ j ≥ 0, ‖R j‖ ≤ M * exponentialTail b j)
    (hdL : ∀ j < 0, ‖waveDefect β V E L j‖ ≤ η * exponentialTail b j)
    (hdR : ∀ j > 0, ‖waveDefect β V E R j‖ ≤ η * exponentialTail b j)
    (hforce : waveDefect β V E (splicedWave L R) 0 = F) :
    ∃ f d : Row,
      (∀ j, f j = splicedWave L R j / F) ∧ d 0 = 0 ∧
      (algebraMap ℂ RowOperator E - J) f = rowOrigin + d ∧
      ‖f‖^2 ≤ (M^2 / ‖F‖)^2 * (1+1/b) ∧
      ‖d‖^2 ≤ (M*η / ‖F‖)^2 * (1+1/b) := by
  let v := fun j => splicedWave L R j / F
  let w := fun j => if j = 0 then 0 else
    waveDefect β V E (splicedWave L R) j / F
  have hcL : ‖L 0‖ ≤ M := by simpa [exponentialTail] using hL 0 le_rfl
  have hcR : ‖R 0‖ ≤ M := by simpa [exponentialTail] using hR 0 le_rfl
  have hform (a z : ℂ) (K : ℝ) (j : ℤ) (ha : ‖a‖ ≤ M)
      (hz : ‖z‖ ≤ K * exponentialTail b j) :
      ‖a*z/F‖ ≤ (M*K / ‖F‖) * exponentialTail b j := by
    rw [norm_div, norm_mul]
    calc
      _ ≤ M * (K * exponentialTail b j) / ‖F‖ := by
        exact div_le_div_of_nonneg_right (mul_le_mul ha hz (norm_nonneg _) hM) (norm_nonneg _)
      _ = _ := by ring
  have hv (j : ℤ) : ‖v j‖ ≤ (M^2 / ‖F‖) * exponentialTail b j := by
    unfold v
    rw [pow_two]
    by_cases h : j ≤ 0
    · rw [splicedWave_left _ _ h]
      exact hform _ _ _ _ hcR (hL j h)
    · have h' : 0 ≤ j := by omega
      rw [splicedWave_right _ _ h']
      exact hform _ _ _ _ hcL (hR j h')
  have hw (j : ℤ) : ‖w j‖ ≤ (M*η / ‖F‖) * exponentialTail b j := by
    unfold w
    by_cases h : j = 0
    · simp only [h, ite_true, norm_zero]
      exact mul_nonneg (div_nonneg (mul_nonneg hM hη) (norm_nonneg _)) (Real.exp_pos _).le
    rw [ite_eq_right h]
    rcases lt_or_gt_of_ne h with h₁|h₂
    · rw [splicedWave_defect_left _ _ _ _ _ h₁]
      exact hform _ _ _ _ hcR (hdL j h₁)
    · rw [splicedWave_defect_right _ _ _ _ _ h₂]
      exact hform _ _ _ _ hcL (hdR j h₂)
  let f := exponentialTailRow v b _ hb hv
  let d := exponentialTailRow w b _ hb hw
  refine ⟨f, d, fun _ => rfl, by simp [d, w], ?_,
    tailRow_norm_sq _ _ _ _ _, tailRow_norm_sq _ _ _ _ _⟩
  ext j
  have hE : (algebraMap ℂ RowOperator E) f j = E * f j := by
    rw [Algebra.algebraMap_eq_smul_one]
    rfl
  have hsub : ((algebraMap ℂ RowOperator E - J) f) j =
    (algebraMap ℂ RowOperator E) f j - J f j := rfl
  rw [hsub, hE, hJ]
  change waveDefect β V E v j = rowOrigin j + w j
  have hvdef : waveDefect β V E v j =
      waveDefect β V E (splicedWave L R) j / F := by
    unfold waveDefect v
    ring
  rw [hvdef]
  by_cases hj : j = 0
  · subst j
    simp [rowOrigin, w, hforce, hF]
  · simp [rowOrigin, w, hj]

end ExtendedHarper
