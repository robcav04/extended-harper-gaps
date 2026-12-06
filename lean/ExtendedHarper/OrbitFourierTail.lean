import ExtendedHarper.OrbitFejer

/-! Fourier truncation and Parseval's exceptional-set estimate for the
finite-scale Fejér average. -/

noncomputable section
namespace ExtendedHarper
open MeasureTheory Set Filter
open scoped ENNReal
local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)
local instance : Fact (0 < PhasePeriod) := phasePeriod_pos
set_option maxHeartbeats 1000000

def fourierTruncation (f : PhaseCircle → ℂ) (S : Finset ℤ) (x : PhaseCircle) : ℂ :=
  ∑ m ∈ S, fourierCoeff f m * fourier m x

theorem continuous_fourierTruncation (f : PhaseCircle → ℂ) (S : Finset ℤ) :
    Continuous (fourierTruncation f S) :=
  continuous_finsetSum _ (fun m _ => continuous_const.mul (map_continuous (fourier m)))

theorem fourierCoeff_truncation (f : PhaseCircle → ℂ) (S : Finset ℤ) (n : ℤ) :
    fourierCoeff (fourierTruncation f S) n = if n ∈ S then fourierCoeff f n else 0 := by
  let g (m : ℤ) : PhaseCircle → ℂ := fun x => fourierCoeff f m * fourier m x
  have hg (m : ℤ) : Integrable (g m) μ₀ :=
    (continuous_const.mul (map_continuous (fourier m))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hEq : fourierTruncation f S = ∑ m ∈ S, g m := by
    funext x
    simp [g,fourierTruncation,Finset.sum_apply]
  rw [hEq,fourierCoeff.sum S g (fun m _ => hg m),Finset.sum_apply]
  simp only [g,fourierCoeff.const_mul,fourierCoeff_fourier,Pi.single_apply]
  simp

theorem fourierCoeff_truncation_error {f : PhaseCircle → ℂ} (hf : Integrable f μ₀)
    (S : Finset ℤ) (n : ℤ) :
    fourierCoeff (fun x => f x - fourierTruncation f S x) n =
      if n ∈ S then 0 else fourierCoeff f n := by
  let g := fourierTruncation f S
  have hg : Integrable g μ₀ := (continuous_fourierTruncation f S).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have he : (fun x => f x - g x) = f + fun x => (-1 : ℂ)*g x := by
    funext x
    simp [sub_eq_add_neg]
  change fourierCoeff (fun x => f x - g x) n = _
  rw [he,fourierCoeff.add hf (hg.const_mul (-1)),Pi.add_apply,fourierCoeff.const_mul]
  unfold g
  rw [fourierCoeff_truncation]
  by_cases h : n ∈ S <;> simp [h]

theorem fourier_truncation_tail_integral {f : PhaseCircle → ℂ} (hf : Continuous f)
    (S : Finset ℤ) :
    (∫ x, ‖f x-fourierTruncation f S x‖^2 ∂μ₀) =
      ∑' m : ℤ, if m ∈ S then 0 else ‖fourierCoeff f m‖^2 := by
  let g : C(PhaseCircle,ℂ) := ⟨fun x => f x - fourierTruncation f S x,
    hf.sub (continuous_fourierTruncation f S)⟩
  let g₂ := ContinuousMap.toLp (E := ℂ) 2 μ₀ ℂ g
  have hg := (tsum_sq_fourierCoeff g₂).symm
  have hm : (fun x => ‖f x-fourierTruncation f S x‖^2) =ᵐ[μ₀] fun x => ‖g₂ x‖^2 := by
    filter_upwards [ContinuousMap.coeFn_toAEEqFun μ₀ g] with x hx
    change g₂ x = g x at hx
    change ‖g x‖^2 = ‖g₂ x‖^2
    rw [hx]
  rw [integral_congr_ae hm,hg]
  congr 1
  funext m
  have hi : Integrable f μ₀ := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [show fourierCoeff g₂ m = fourierCoeff g m from fourierCoeff_toLp g m]
  change ‖fourierCoeff (fun x => f x - fourierTruncation f S x) m‖^2 = _
  rw [fourierCoeff_truncation_error hi]
  split <;> simp

theorem fourier_truncation_tail_bad_measure {f : PhaseCircle → ℂ} (hf : Continuous f)
    (S : Finset ℤ) {ε : ℝ} (hε : 0 < ε) :
    (μ₀).real {x | ε ≤ ‖f x-fourierTruncation f S x‖} ≤
      (∑' m : ℤ, if m ∈ S then 0 else ‖fourierCoeff f m‖^2) / ε^2 := by
  let g (x : PhaseCircle) := ‖f x-fourierTruncation f S x‖^2
  have hg : Integrable g μ₀ :=
    ((hf.sub (continuous_fourierTruncation f S)).norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hnon : 0 ≤ᵐ[μ₀] g := Eventually.of_forall (fun x => sq_nonneg _)
  have he : {x | ε ≤ ‖f x-fourierTruncation f S x‖} = {x | ε^2 ≤ g x} := by
    ext x
    simp only [mem_ofPred_eq,g]
    exact ⟨fun h => pow_le_pow_left₀ hε.le h _,fun h => le_of_sq_le_sq h (norm_nonneg _)⟩
  rw [he]
  apply (le_div_iff₀ (sq_pos_of_ne_zero hε.ne')).mpr
  rw [mul_comm]
  exact (mul_meas_ge_le_integral_of_nonneg hnon hg (ε^2)).trans_eq
    (fourier_truncation_tail_integral hf S)

#print axioms fourier_truncation_tail_bad_measure

def frequencyWindow (K : ℕ) : Finset ℤ :=
  Finset.Icc (-(K : ℤ)) (K : ℤ)

private theorem mem_frequencyWindow (K : ℕ) (m : ℤ) :
    m ∈ frequencyWindow K ↔ m.natAbs ≤ K := by
  simp only [frequencyWindow,Finset.mem_Icc]
  obtain ⟨j,rfl | rfl⟩ := m.eq_nat_or_neg <;> simp

private theorem inv_square_tail_nat {K : ℕ} (hK : 0 < K) :
    Summable (fun j : ℕ => (((j+K+1 : ℕ) : ℝ)⁻¹)^2) ∧
      (∑' j : ℕ, (((j+K+1 : ℕ) : ℝ)⁻¹)^2) ≤ (K : ℝ)⁻¹ := by
  let t (j : ℕ) : ℝ := (((j+K : ℕ) : ℝ)⁻¹)
  have hle (j : ℕ) : (((j+K+1 : ℕ) : ℝ)⁻¹)^2 ≤ t j-t (j+1) := by
    have hpos : 0 < (j : ℝ)+(K : ℝ) := by positivity
    have hpos' : 0 < (j : ℝ)+(K : ℝ)+1 := by linarith
    dsimp only [t]
    push_cast
    rw [show (j : ℝ)+1+K = j+K+1 by ring]
    have he : ((j : ℝ)+K)⁻¹ - ((j : ℝ)+K+1)⁻¹ =
        1/(((j : ℝ)+K)*((j : ℝ)+K+1)) := by field_simp; ring
    rw [he,inv_pow,← one_div]
    change 1/(((j : ℝ)+K+1)^2) ≤ 1/(((j : ℝ)+K)*((j : ℝ)+K+1))
    apply div_le_div_of_nonneg_left zero_le_one (mul_pos hpos hpos')
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (by linarith) hpos'.le
  have hs (L : ℕ) : (∑ j ∈ Finset.range L, (((j+K+1 : ℕ) : ℝ)⁻¹)^2) ≤ (K : ℝ)⁻¹ := calc
    _ ≤ (∑ j ∈ Finset.range L, (t j-t (j+1))) := Finset.sum_le_sum (fun j _ => hle j)
    _ = t 0-t L := by
      rw [← neg_sub (t L) (t 0),← Finset.sum_range_sub t L,← Finset.sum_neg_distrib]
      simp only [neg_sub]
    _ ≤ _ := by
      have ht : 0 ≤ t L := inv_nonneg.mpr (Nat.cast_nonneg _)
      simpa [t] using sub_le_self (t 0) ht
  exact ⟨summable_of_sum_range_le (fun j => sq_nonneg _) hs,
    Real.tsum_le_of_sum_range_le (fun j => sq_nonneg _) hs⟩

private theorem inv_square_tail_int {K : ℕ} (hK : 0 < K) :
    Summable (fun m : ℤ => if m ∈ frequencyWindow K then 0 else (((m.natAbs : ℝ)⁻¹)^2)) ∧
      (∑' m : ℤ, if m ∈ frequencyWindow K then 0 else (((m.natAbs : ℝ)⁻¹)^2)) ≤ 2/K := by
  let g (m : ℤ) : ℝ := if m.natAbs ≤ K then 0 else (((m.natAbs : ℝ)⁻¹)^2)
  let a (n : ℕ) : ℝ := if n ≤ K then 0 else (((n : ℝ)⁻¹)^2)
  let t (j : ℕ) : ℝ := (((j+K+1 : ℕ) : ℝ)⁻¹)^2
  have he (j : ℕ) : a (j+(K+1)) = t j := by
    have hj : ¬j+(K+1) ≤ K := by omega
    simp only [a,t,hj,ite_false,Nat.add_assoc]
  have ⟨ht,hb⟩ := inv_square_tail_nat hK
  have ha : Summable a := (summable_nat_add_iff (K+1)).mp (by simpa only [he] using ht)
  have hg : Summable g := summable_int_iff_summable_nat_and_neg.mpr
    ⟨by simpa [g,a] using ha,by simpa [g,a] using ha⟩
  have heven : g.Even := fun m => by simp [g]
  have hzero : g 0 = 0 := by simp [g]
  have hSum : (∑' j : ℕ, a j) = ∑' j : ℕ, t j := by
    rw [← ha.sum_add_tsum_nat_add (K+1)]
    simp only [he]
    have hinit : (∑ j ∈ Finset.range (K+1), a j) = 0 :=
      Finset.sum_eq_zero (fun j hj => by
        have hj' : j ≤ K := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
        simp [a,hj'])
    rw [hinit,zero_add]
  have hP : (∑' j : ℕ+, g (j : ℕ)) = ∑' j : ℕ, a j := by
    simpa only [g,Int.natAbs_natCast,a] using (tsum_pnat_eq_tsum_of_eq_zero (f := a) (by simp [a]))
  simp only [mem_frequencyWindow]
  refine ⟨hg,?_⟩
  change (∑' m : ℤ, g m) ≤ _
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat heven hg,hzero,zero_add,hP,hSum]
  rw [two_nsmul,← two_mul]
  exact (mul_le_mul_of_nonneg_left hb (show (0 : ℝ) ≤ 2 by norm_num)).trans_eq (div_eq_mul_inv ..).symm

theorem fourier_truncation_tail_bad_measure_of_decay {f : PhaseCircle → ℂ} (hf : Continuous f)
    {K : ℕ} (hK : 0 < K) {ε C : ℝ} (hε : 0 < ε)
    (hC : ∀ m : ℤ, m ≠ 0 → ‖fourierCoeff f m‖ ≤ C/(m.natAbs : ℝ)) :
    (μ₀).real {x | ε ≤ ‖f x-fourierTruncation f (frequencyWindow K) x‖} ≤
      2*C^2/((K : ℝ)*ε^2) := by
  refine (fourier_truncation_tail_bad_measure hf (frequencyWindow K) hε).trans ?_
  obtain ⟨hs,hb⟩ := inv_square_tail_int hK
  let g (m : ℤ) := if m ∈ frequencyWindow K then 0 else ‖fourierCoeff f m‖^2
  let t (m : ℤ) : ℝ := if m ∈ frequencyWindow K then 0 else (((m.natAbs : ℝ)⁻¹)^2)
  have hg (m : ℤ) : 0 ≤ g m := by unfold g; split <;> positivity
  have hh (m : ℤ) : g m ≤ C^2*t m := by
    by_cases hm : m ∈ frequencyWindow K
    · simp [g,t,hm]
    · have h0 : m ≠ 0 := by
        intro hz
        apply hm
        rw [hz,mem_frequencyWindow]
        simp
      dsimp only [g,t]
      rw [ite_eq_right hm,ite_eq_right hm,← mul_pow,← div_eq_mul_inv]
      exact pow_le_pow_left₀ (norm_nonneg _) (hC m h0) _
  have hsum := Summable.of_nonneg_of_le hg hh (hs.mul_left _)
  have hmain : (∑' m : ℤ, g m) ≤ C^2*(2/K) := calc
    _ ≤ ∑' m : ℤ, C^2*t m := hsum.tsum_le_tsum hh (hs.mul_left _)
    _ = C^2*(∑' m : ℤ, t m) := tsum_mul_left
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (sq_nonneg _)
  change (∑' m : ℤ, g m)/ε^2 ≤ _
  exact (div_le_div_of_nonneg_right hmain (sq_nonneg _)).trans_eq (by ring)

#print axioms fourier_truncation_tail_bad_measure_of_decay

theorem orbitFejer_bad_measure_from_lowModes {f : PhaseCircle → ℂ} (hf : Continuous f)
    (ω : PhaseCircle) {R K : ℕ} (hR : 0 < R) (hK : 0 < K) {C E B ε : ℝ}
    (hε : 0 < ε)
    (hC : ∀ m : ℤ, m ≠ 0 → ‖fourierCoeff f m‖ ≤ C/(m.natAbs : ℝ))
    (hp : ∀ y : PhaseCircle, ∀ j < R, ‖f (y+j • ω)-f y‖ ≤ E)
    (hn : ∀ y : PhaseCircle, ∀ j < R, ‖f (y+j • (-ω))-f y‖ ≤ E)
    (hlow : (∑ m ∈ (frequencyWindow K).erase 0,
      ‖fourierCoeff (orbitFejer f ω R) m‖) ≤ B) :
    (μ₀).real {x | 2*E+B+ε ≤ ‖f x-fourierCoeff f 0‖} ≤ 2*C^2/((K : ℝ)*ε^2) := by
  let g := orbitFejer f ω R
  let t := fourierTruncation g (frequencyWindow K)
  have hInt : Integrable f μ₀ :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hg : Continuous g := orbitFejer_continuous hf ω R
  have hg0 : fourierCoeff g 0 = fourierCoeff f 0 := fourierCoeff_orbitFejer_zero hInt ω hR
  have hgC (m : ℤ) (hm : m ≠ 0) : ‖fourierCoeff g m‖ ≤ C/(m.natAbs : ℝ) :=
    (fourierCoeff_orbitFejer_norm_le hInt ω hR m).trans (hC m hm)
  have htB (x : PhaseCircle) : ‖t x-fourierCoeff f 0‖ ≤ B := by
    have h0 : (0 : ℤ) ∈ frequencyWindow K := (mem_frequencyWindow _ _).mpr (by simp)
    have hEq : t x-fourierCoeff f 0 =
        ∑ m ∈ (frequencyWindow K).erase 0, fourierCoeff g m*fourier m x := by
      have hh := Finset.sum_erase_add (frequencyWindow K) (fun m => fourierCoeff g m * fourier m x) h0
      rw [hg0,fourier_zero] at hh
      simp only [mul_one] at hh
      exact (eq_sub_iff_add_eq.mpr hh).symm
    rw [hEq]
    exact (norm_sum_le _ _).trans (by simpa only [norm_mul,fourier_norm_phase,mul_one] using hlow)
  have hsub : {x | 2*E+B+ε ≤ ‖f x-fourierCoeff f 0‖} ⊆ {x | ε ≤ ‖g x-t x‖} := by
    intro x hx
    have he : f x-fourierCoeff f 0 = (f x-g x)+(g x-t x)+(t x-fourierCoeff f 0) := by ring
    have hv : ‖f x-g x‖ ≤ 2*E := by
      rw [norm_sub_rev]
      exact orbitFejer_variation ω x hR hp (hn x)
    change ε ≤ ‖g x-t x‖
    change 2*E+B+ε ≤ ‖f x-fourierCoeff f 0‖ at hx
    rw [he] at hx
    linarith [norm_add_le ((f x-g x)+(g x-t x)) (t x-fourierCoeff f 0),
      norm_add_le (f x-g x) (g x-t x),htB x]
  exact (measureReal_mono hsub).trans (fourier_truncation_tail_bad_measure_of_decay hg hK hε hgC)

#print axioms orbitFejer_bad_measure_from_lowModes
end ExtendedHarper
