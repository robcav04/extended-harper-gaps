import ExtendedHarper.StandingWaveTrials

/-! Consecutive-site coercivity for spatially cut spectral trials. No averaging of the
free harmonics is used. -/

noncomputable section

namespace ExtendedHarper

theorem labelledPositiveMomentum_mem (α : ℝ) (n m : ℤ)
    (hN₀ : 0 < (n : ℝ)+(m : ℝ)*α) (hN₁ : (n : ℝ)+(m : ℝ)*α < 1) :
    0 < labelledPositiveMomentum α n m ∧ labelledPositiveMomentum α n m < Real.pi := by
  unfold labelledPositiveMomentum
  exact ⟨mul_pos Real.pi_pos (sub_pos.mpr hN₁),mul_lt_of_lt_one_right Real.pi_pos (by linarith)⟩

open scoped ENNReal ComplexConjugate

def cutRow (S : Finset ℤ) (f : ℤ → ℂ) : Row :=
  ∑ j ∈ S, lp.single 2 j (f j)

theorem cutRow_apply (S : Finset ℤ) (f : ℤ → ℂ) (j : ℤ) :
    cutRow S f j = if j ∈ S then f j else 0 := by
  classical
  simp only [cutRow,lp.coeFn_sum,Finset.sum_apply]
  by_cases hj : j ∈ S
  · rw [Finset.sum_eq_single_of_mem j hj,ite_eq_left hj,lp.single_apply_self]
    intro i _ hi
    exact lp.single_apply_ne (E := fun _ : ℤ => ℂ) _ _ _ hi.symm
  · rw [ite_eq_right hj]
    exact Finset.sum_eq_zero fun i hi =>
      lp.single_apply_ne (E := fun _ : ℤ => ℂ) _ _ _ (fun he => hj (he ▸ hi))

theorem cutRow_norm_sq (S : Finset ℤ) (f : ℤ → ℂ) :
    ‖cutRow S f‖^2 = ∑ j ∈ S, ‖f j‖^2 := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have ht := lp.norm_rpow_eq_tsum hp (cutRow S f)
  have he : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [he] at ht
  simp_rw [Real.rpow_two] at ht
  rw [ht,tsum_eq_sum (s := S) (fun j hj => by simp [cutRow_apply,hj])]
  exact Finset.sum_congr rfl fun i hi => by simp [cutRow_apply,hi]

def longCut (L : ℕ) : Finset ℤ := (Finset.range (2*L)).map ⟨Int.ofNat,Int.ofNat_injective⟩

theorem longCut_mem (j : ℤ) (L : ℕ) :
    j ∈ longCut L ↔ 0 ≤ j ∧ j < 2*(L : ℤ) := by
  unfold longCut
  simp only [Finset.mem_map,Finset.mem_range,Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨n,hn,rfl⟩
    change 0 ≤ (n : ℤ) ∧ (n : ℤ) < 2*(L : ℤ)
    omega
  · intro hj
    refine ⟨j.toNat,by omega,?_⟩
    change (j.toNat : ℤ) = j
    exact Int.toNat_of_nonneg hj.1

theorem longCut_card (L : ℕ) : (longCut L).card = 2*L := by
  simp [longCut]

def cutBorder (L : ℕ) : Finset ℤ := {-1,0,2*(L : ℤ)-1,2*(L : ℤ)}

def cutValue (S : Finset ℤ) (f : ℤ → ℂ) (j : ℤ) : ℂ :=
  if j ∈ S then f j else 0

theorem cutBorder_card_le (L : ℕ) : (cutBorder L).card ≤ 4 := by
  unfold cutBorder
  have ha := Finset.card_insert_le (-1 : ℤ) ({0,2*(L:ℤ)-1,2*(L:ℤ)} : Finset ℤ)
  have hb := Finset.card_insert_le (0 : ℤ) ({2*(L:ℤ)-1,2*(L:ℤ)} : Finset ℤ)
  have hc := Finset.card_insert_le (2*(L:ℤ)-1) ({2*(L:ℤ)} : Finset ℤ)
  simp only [Finset.card_singleton] at hc
  omega

theorem cutRow_norm_le_sum (S : Finset ℤ) (f : ℤ → ℂ) :
    ‖cutRow S f‖ ≤ ∑ j ∈ S, ‖f j‖ := by
  unfold cutRow
  apply (norm_sum_le _ _).trans
  gcongr with i _
  exact (lp.norm_single (E := fun _ : ℤ => ℂ) (p := 2) (by norm_num) i (f i)).le

theorem longCut_norm_uniform (L : ℕ) (f : ℤ → ℂ) (η : ℝ) (hη : 0 ≤ η)
    (hf : ∀ j, ‖f j‖ ≤ η) :
    ‖cutRow (longCut L) f‖ ≤ η*Real.sqrt (2*(L : ℝ)) := by
  have hSq : ‖cutRow (longCut L) f‖^2 ≤ (2*(L : ℝ))*η^2 := by
    rw [cutRow_norm_sq]
    calc
      _ ≤ ∑ _ ∈ longCut L, η^2 := Finset.sum_le_sum (fun i _ =>
        pow_le_pow_left₀ (norm_nonneg _) (hf i) _)
      _ = _ := by simp [longCut_card]
  have hL : 0 ≤ 2*(L:ℝ) := by positivity
  have hrw : (η*Real.sqrt (2*(L : ℝ)))^2 = (2*(L : ℝ))*η^2 := by
    rw [mul_pow,Real.sq_sqrt hL,mul_comm]
  exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) (hrw ▸ hSq)

/-- Spectral-theorem lower bound at an attained nearest real spectral
energy. The continuous calculus is applied just to the reciprocal
of E-x on the spectrum, on which the denominator stays away from zero. -/
theorem row_nearest_spectral_lower (J : RowOperator) (hJ : IsSelfAdjoint J) (E : ℝ) :
    ∃ z ∈ spectrum ℝ J, ∀ u : Row, |E-z| *‖u‖ ≤ ‖J u - (E : ℂ) • u‖ := by
  let : Nontrivial RowOperator := ⟨⟨0,1,by
    intro he
    let u : Row := lp.single 2 0 1
    have hu := congrArg (fun A : RowOperator => A u 0) he
    simp only [zero_apply,one_apply_eq_self,lp.coeFn_zero,
      Pi.zero_apply,u,lp.single_apply_self] at hu
    exact zero_ne_one hu⟩⟩
  have hS : IsCompact (spectrum ℝ J) := ContinuousFunctionalCalculus.isCompact_spectrum J
  have hN : (spectrum ℝ J).Nonempty := ContinuousFunctionalCalculus.spectrum_nonempty J hJ
  have hcont : Continuous (fun x : ℝ => |E-x|) := continuous_abs.comp (continuous_const.sub continuous_id)
  obtain ⟨z,hz,hmin⟩ := hS.exists_isMinOn hN hcont.continuousOn
  refine ⟨z,hz,?_⟩
  let d := |E-z|
  by_cases hd : d = 0
  · intro u
    change d*‖u‖ ≤ _
    rw [hd,zero_mul]
    exact norm_nonneg _
  have hd' : 0 < d := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hd)
  let f := fun x : ℝ => E-x
  have hf : ContinuousOn f (spectrum ℝ J) := (continuous_const.sub continuous_id).continuousOn
  have hf₀ (x : ℝ) (hx : x ∈ spectrum ℝ J) : f x ≠ 0 := by
    intro hz
    have h := hmin hx
    change d ≤ |E-x| at h
    change E-x = 0 at hz
    rw [hz,abs_zero] at h
    exact (not_le_of_gt hd') h
  let B := cfcUnits f J hf₀ hf hJ
  have hB : ‖(↑B⁻¹ : RowOperator)‖ ≤ d⁻¹ := by
    change ‖cfc (fun x => (f x)⁻¹) J‖ ≤ _
    apply norm_cfc_le (inv_nonneg.mpr hd'.le)
    intro x hx
    rw [Real.norm_eq_abs,abs_inv]
    exact inv_anti₀ hd' (hmin hx)
  have hEq : (B : RowOperator) = algebraMap ℝ RowOperator E - J := by
    change cfc (fun x : ℝ => E-x) J = _
    rw [cfc_sub (fun _ : ℝ => E) (fun x : ℝ => x) J,
      cfc_const E J hJ,cfc_id' ℝ J hJ]
  intro u
  have he : (B : RowOperator) u = -(J u-(E : ℂ) • u) := by
    rw [hEq]
    change (E : ℂ) • u - J u = _
    exact (neg_sub _ _).symm
  have hh : ‖u‖ ≤ d⁻¹*‖J u-(E : ℂ) • u‖ := by
    have hu := (↑B⁻¹ : RowOperator).le_opNorm ((B : RowOperator) u)
    have hi : (↑B⁻¹ : RowOperator) ((B : RowOperator) u) = u := by
      change ((↑B⁻¹ : RowOperator) * ↑B) u = u
      simp
    rw [hi] at hu
    rw [← norm_neg (J u-(E : ℂ) • u),← he]
    exact hu.trans (mul_le_mul_of_nonneg_right hB (norm_nonneg _))
  calc
    d*‖u‖ ≤ d*(d⁻¹*‖J u-(E : ℂ) • u‖) := mul_le_mul_of_nonneg_left hh hd'.le
    _ = _ := by rw [← mul_assoc,mul_inv_cancel₀ hd,one_mul]

open Filter Topology

end ExtendedHarper
