import ExtendedHarper.RationalBlochMeasure

/-! Remove every complex bond phase by a diagonal unitary on the row.
At a cut the phase can be chosen freely, and the checked identity
holds even when a bond is exactly zero. -/

noncomputable section
namespace ExtendedHarper
open scoped ComplexConjugate

def bondUnit (β : ℤ → ℂ) (j : ℤ) : ℂ :=
  if β j = 0 then 1 else β j / (‖β j‖ : ℂ)

theorem bondUnit_norm (β : ℤ → ℂ) (j : ℤ) : ‖bondUnit β j‖ = 1 := by
  unfold bondUnit
  split_ifs with h
  · simp
  · rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr h)]

theorem bondUnit_mul_norm (β : ℤ → ℂ) (j : ℤ) : bondUnit β j * (‖β j‖ : ℂ) = β j := by
  unfold bondUnit
  split_ifs with h
  · simp [h]
  · exact div_mul_cancel₀ _ (by exact_mod_cast norm_ne_zero_iff.mpr h)

def bondGauge (β : ℤ → ℂ) (j : ℤ) : ℂ :=
  j.inductionOn' 0 1 (fun k _ a => a * bondUnit β k)
    (fun k _ a => a * (bondUnit β (k-1))⁻¹)

theorem bondGauge_zero (β : ℤ → ℂ) : bondGauge β 0 = 1 := by
  unfold bondGauge
  rw [Int.inductionOn'_self]

theorem bondGauge_succ (β : ℤ → ℂ) (j : ℤ) :
    bondGauge β (j+1) = bondGauge β j * bondUnit β j := by
  by_cases hj : 0 ≤ j
  · unfold bondGauge
    rw [Int.inductionOn'_add_one hj]
  · have hk : j+1 ≤ 0 := by omega
    have hh : bondGauge β j = bondGauge β (j+1) * (bondUnit β j)⁻¹ := by
      have he : bondGauge β ((j+1)-1) =
          bondGauge β (j+1) * (bondUnit β ((j+1)-1))⁻¹ := by
        unfold bondGauge
        rw [Int.inductionOn'_sub_one hk]
      simpa using he
    have hu : bondUnit β j ≠ 0 := by rw [← norm_ne_zero_iff,bondUnit_norm]; exact one_ne_zero
    rw [hh,mul_assoc,inv_mul_cancel₀ hu,mul_one]

theorem bondGauge_norm (β : ℤ → ℂ) (j : ℤ) : ‖bondGauge β j‖ = 1 := by
  induction j using Int.inductionOn' (b := 0) with
  | zero => simp [bondGauge_zero]
  | succ k _ ih => rw [bondGauge_succ,norm_mul,ih,bondUnit_norm,mul_one]
  | pred k _ ih =>
    have hh := bondGauge_succ β (k-1)
    rw [sub_add_cancel] at hh
    rwa [hh,norm_mul,bondUnit_norm,mul_one] at ih

def bondGaugeOperator (β : ℤ → ℂ) : RowOperator :=
  weightedRowShift 0 (bondGauge β) 1 zero_le_one (fun j => le_of_eq (bondGauge_norm β j))

theorem bondGaugeOperator_apply (β : ℤ → ℂ) (f : Row) (j : ℤ) :
    bondGaugeOperator β f j = bondGauge β j * f j := by simp [bondGaugeOperator]

theorem bondGaugeOperator_single (β : ℤ → ℂ) (j : ℤ) :
    bondGaugeOperator β (lp.single 2 j (1 : ℂ)) =
      bondGauge β j • lp.single 2 j (1 : ℂ) := by
  classical
  ext k
  rw [bondGaugeOperator_apply]
  by_cases h : k = j
  · subst k; simp
  · simp [Pi.single_eq_of_ne h]

theorem bondGauge_forward (β : ℤ → ℂ) (j : ℤ) :
    bondGauge β j * β j = (‖β j‖ : ℂ) * bondGauge β (j+1) := by
  rw [bondGauge_succ]
  nth_rw 1 [← bondUnit_mul_norm β j]
  ring

theorem bondGauge_backward (β : ℤ → ℂ) (j : ℤ) :
    bondGauge β j * conj (β (j-1)) = (‖β (j-1)‖ : ℂ) * bondGauge β (j-1) := by
  have hf := bondGauge_forward β (j-1)
  rw [sub_add_cancel] at hf
  have hn (k : ℤ) : conj (bondGauge β k) * bondGauge β k = 1 := by
    rw [Complex.conj_mul',bondGauge_norm]
    norm_num
  have hh := congrArg (starRingEnd ℂ) hf
  simp only [map_mul,Complex.conj_ofReal] at hh
  calc
    _ = conj (bondGauge β (j-1)) * bondGauge β (j-1) * bondGauge β j * conj (β (j-1)) := by rw [hn,one_mul]
    _ = bondGauge β (j-1) * bondGauge β j * (conj (bondGauge β (j-1)) * conj (β (j-1))) := by ring
    _ = _ := by
      rw [hh]
      calc
        _ = (‖β (j-1)‖ : ℂ) * bondGauge β (j-1) * (conj (bondGauge β j) * bondGauge β j) := by ring
        _ = _ := by rw [hn,mul_one]

theorem bondGauge_intertwines {J R : RowOperator} (β : ℤ → ℂ) (V : ℤ → ℝ)
    (hJ : ∀ f j, J f j = conj (β (j-1))*f (j-1)+(V j : ℂ)*f j+β j*f (j+1))
    (hR : ∀ f j, R f j = (‖β (j-1)‖ : ℂ)*f (j-1)+(V j : ℂ)*f j+(‖β j‖ : ℂ)*f (j+1)) :
    bondGaugeOperator β * J = R * bondGaugeOperator β := by
  ext f j
  change bondGaugeOperator β (J f) j = R (bondGaugeOperator β f) j
  rw [bondGaugeOperator_apply,hJ,hR]
  simp only [bondGaugeOperator_apply,mul_add]
  rw [← mul_assoc,← mul_assoc,← mul_assoc,← mul_assoc,← mul_assoc,← mul_assoc]
  rw [bondGauge_forward,bondGauge_backward]
  ring

/-- All local power moments, not just the origin moment, are unchanged. -/
theorem bondGauge_pow_diagonal {J R : RowOperator} (β : ℤ → ℂ)
    (h : bondGaugeOperator β * J = R * bondGaugeOperator β) (n : ℕ) (j : ℤ) :
    (J^n) (lp.single 2 j (1 : ℂ)) j = (R^n) (lp.single 2 j (1 : ℂ)) j := by
  have hpow : bondGaugeOperator β * J^n = R^n * bondGaugeOperator β := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',pow_succ',← mul_assoc,h,mul_assoc,ih,← mul_assoc]
  let η : Row := lp.single 2 j 1
  have he := congrArg (fun A : RowOperator => A η j) hpow
  change bondGaugeOperator β ((J^n) η) j = (R^n) (bondGaugeOperator β η) j at he
  have hη : bondGaugeOperator β η = bondGauge β j • η := bondGaugeOperator_single β j
  rw [bondGaugeOperator_apply,hη,map_smul] at he
  change bondGauge β j * (J^n) η j = bondGauge β j * (R^n) η j at he
  have hn : bondGauge β j ≠ 0 := by rw [← norm_ne_zero_iff,bondGauge_norm]; exact one_ne_zero
  exact mul_left_cancel₀ hn he

#print axioms bondGauge_intertwines
#print axioms bondGauge_pow_diagonal

end ExtendedHarper
