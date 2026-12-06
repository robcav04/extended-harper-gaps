import ExtendedHarper.RotationPacking
import ExtendedHarper.OrbitFourierTail
import Mathlib.NumberTheory.Harmonic.Bounds

/-! Summing the Fejér low modes through the exponential cutoff. The
initial symmetric block uses Cauchy–Schwarz; the remaining blocks
are separated on each sign and give a harmonic sum. -/

noncomputable section
namespace ExtendedHarper
open Set MeasureTheory
set_option maxHeartbeats 1200000

def fejerLowWeight (ω : ℝ) (R : ℕ) (m : ℤ) : ℝ :=
  ((m.natAbs : ℝ)⁻¹) * ‖orbitGeometric (fourier m ((2*Real.pi*ω : ℝ) : PhaseCircle)) R‖^2

private theorem natAbs_le_of_mem_frequencyWindow {K : ℕ} {m : ℤ}
    (hm : m ∈ frequencyWindow K) : m.natAbs ≤ K := by
  simp only [frequencyWindow, Finset.mem_Icc] at hm
  obtain ⟨j,rfl | rfl⟩ := m.eq_nat_or_neg
  · exact_mod_cast hm.2
  · have hh : (j : ℤ) ≤ (K : ℤ) := by omega
    simpa using hh

private theorem positive_harmonic_sum_le (K : ℕ) :
    (∑ j ∈ Finset.Icc 1 K, (j : ℝ)⁻¹) ≤ 1+Real.log K := by
  have hh := harmonic_le_one_add_log K
  simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using hh

theorem rational_approximant_fejer_low_modes (ω : ℝ) {a : ℤ} {q R : ℕ}
    (hq : 8 ≤ q) (hR : 0 < R) (hc : Int.gcd (q : ℤ) a = 1)
    (hω : |ω-(a : ℝ)/(q : ℝ)| < (q : ℝ)⁻¹^2) (K : ℕ) (hK : 0 < K) :
    (∑ m ∈ (frequencyWindow K).erase 0, fejerLowWeight ω R m) ≤
      Real.sqrt 2 * inverseSquareIntMass * (q/(R : ℝ)) +
      (16*(2+2*(q/(R : ℝ))^2*inverseSquareIntMass)/(q : ℝ)) * (1+Real.log K) := by
  let P := q/4
  let S := (frequencyWindow K).erase 0
  let w := fejerLowWeight ω R
  let U := S.filter (fun m => m.natAbs < P)
  let V := S.filter (fun m => ¬ m.natAbs < P)
  let b (m : ℤ) : Bool × ℕ := (decide (0 ≤ m),m.natAbs/P)
  let J := (Finset.univ : Finset Bool) ×ˢ Finset.Icc 1 K
  let A := 2+2*(q/(R : ℝ))^2*inverseSquareIntMass
  have hq0 : 0 < q := by omega
  have hP : 0 < P := by dsimp [P]; omega
  have h4 : 4*P ≤ q := by dsimp [P]; omega
  have h8 : q ≤ 8*P := by dsimp [P]; omega
  have hq' : 0 < (q : ℝ) := Nat.cast_pos.mpr hq0
  have hP' : 0 < (P : ℝ) := Nat.cast_pos.mpr hP
  have hA : 0 ≤ A := by
    dsimp [A]
    exact add_nonneg (by norm_num) (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) inverseSquareIntMass_nonneg)
  have hU (k : ℤ) (hk : k ∈ U) : k ≠ 0 ∧ k.natAbs < P := by
    obtain ⟨hm,hp⟩ := Finset.mem_filter.mp hk
    exact ⟨Finset.ne_of_mem_erase hm,hp⟩
  have hui (k : ℤ) (hk : k ∈ U) (l : ℤ) (hl : l ∈ U) : 2*(k-l).natAbs ≤ q := by
    have ha := Int.natAbs_sub_le k l
    have hb := (hU k hk).2
    have hd := (hU l hl).2
    omega
  have hu : (∑ m ∈ U, w m) ≤ Real.sqrt 2*inverseSquareIntMass*(q/(R : ℝ)) := by
    exact rational_approximant_fejer_initial_weighted_bound ω hq0 hR hc hω U hui
      (fun k hk => ⟨(hU k hk).1,by have := (hU k hk).2; omega⟩)
  have hmap (m : ℤ) (hm : m ∈ V) : b m ∈ J := by
    have hmv := Finset.mem_filter.mp hm
    have hmK := natAbs_le_of_mem_frequencyWindow (Finset.mem_of_mem_erase hmv.1)
    have hmP : P ≤ m.natAbs := Nat.le_of_not_gt hmv.2
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_univ _,Finset.mem_Icc.mpr ⟨?_,?_⟩⟩
    · exact (Nat.le_div_iff_mul_le hP).mpr (by simpa using hmP)
    · exact (Nat.div_le_self _ _).trans hmK
  have hblock (p : Bool × ℕ) (hp : p ∈ J) :
      (∑ m ∈ V.filter (fun m => b m = p), w m) ≤ A / ((p.2*P : ℕ) : ℝ) := by
    let Vp := V.filter (fun m => b m = p)
    have hp1 : 1 ≤ p.2 := (Finset.mem_Icc.mp (Finset.mem_product.mp hp).2).1
    have hpP : 0 < p.2*P := Nat.mul_pos (by omega) hP
    have hbin (m : ℤ) (hm : m ∈ Vp) : b m = p := (Finset.mem_filter.mp hm).2
    have hnum (m : ℤ) (hm : m ∈ Vp) : m.natAbs/P = p.2 :=
      congrArg Prod.snd (hbin m hm)
    have hloc (m : ℤ) (hm : m ∈ Vp) :
        p.2*P ≤ m.natAbs ∧ m.natAbs < (p.2+1)*P := by
      constructor
      · rw [← hnum m hm]
        exact Nat.div_mul_le_self _ _
      · rw [← hnum m hm]
        exact (Nat.div_lt_iff_lt_mul hP).mp (Nat.lt_succ_self _)
    have hspan (k : ℤ) (hk : k ∈ Vp) (l : ℤ) (hl : l ∈ Vp) :
        2*(k-l).natAbs ≤ q := by
      have hsign : decide (0 ≤ k) = decide (0 ≤ l) :=
        congrArg Prod.fst ((hbin k hk).trans (hbin l hl).symm)
      have hs : (0 ≤ k ↔ 0 ≤ l) := by
        by_cases h₁ : 0 ≤ k <;> by_cases h₂ : 0 ≤ l <;>
          simp_all only [decide_true,decide_false,Bool.false_eq_true,Bool.true_eq_false,iff_self]
      obtain ⟨hk₁,hk₂⟩ := hloc k hk
      obtain ⟨hl₁,hl₂⟩ := hloc l hl
      rw [Nat.add_mul,one_mul] at hk₂ hl₂
      by_cases hk0 : 0 ≤ k
      · have hl0 := hs.mp hk0
        omega
      · have hl0 : ¬0 ≤ l := fun he => hk0 (hs.mpr he)
        omega
    exact rational_approximant_fejer_outer_weighted_bound ω hq0 hR hpP hc hω Vp hspan
      (fun m hm => (hloc m hm).1)
  have hv : (∑ m ∈ V, w m) ≤ (2*A/(P : ℝ))*(1+Real.log K) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmap w]
    calc
      _ ≤ ∑ p ∈ J, A / ((p.2*P : ℕ) : ℝ) := Finset.sum_le_sum (fun p hp => hblock p hp)
      _ = (2*A/(P : ℝ))*(∑ j ∈ Finset.Icc 1 K, (j : ℝ)⁻¹) := by
        unfold J
        rw [Finset.sum_product]
        simp only [Nat.cast_mul,div_eq_mul_inv,mul_inv,Finset.sum_const,Finset.card_univ,
          Fintype.card_bool, nsmul_eq_mul]
        simp_rw [show ∀ j : ℕ, A * ((j : ℝ)⁻¹ * (P : ℝ)⁻¹) =
          (A * (P : ℝ)⁻¹) * (j : ℝ)⁻¹ by intro j; ring,← Finset.mul_sum]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (positive_harmonic_sum_le K) (by positivity)
  have hs : (∑ m ∈ U, w m)+(∑ m ∈ V, w m) = ∑ m ∈ S, w m := by
    exact Finset.sum_filter_add_sum_filter_not _ _ _
  rw [← hs]
  refine (add_le_add hu hv).trans (add_le_add le_rfl ?_)
  have h8' : (q : ℝ) ≤ 8*(P : ℝ) := by exact_mod_cast h8
  have hr : 2*A/(P : ℝ) ≤ 16*A/(q : ℝ) := by
    rw [div_le_div_iff₀ hP' hq']
    nlinarith [mul_nonneg hA (sub_nonneg.mpr h8')]
  exact mul_le_mul_of_nonneg_right hr
    (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ (K : ℝ) by exact_mod_cast hK)])

#print axioms rational_approximant_fejer_low_modes

def fejerLowBudget (C : ℝ) (q R K : ℕ) : ℝ :=
  C * (Real.sqrt 2 * inverseSquareIntMass * (q/(R : ℝ)) +
      (16*(2+2*(q/(R : ℝ))^2*inverseSquareIntMass)/(q : ℝ)) * (1+Real.log K))

theorem rational_approximant_fejer_coeff_sum {f : PhaseCircle → ℂ}
    (hf : Integrable f (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos))
    (ω : ℝ) {a : ℤ} {q R : ℕ} (hq : 8 ≤ q) (hR : 0 < R) (hc : Int.gcd (q : ℤ) a = 1)
    (hω : |ω-(a : ℝ)/(q : ℝ)| < (q : ℝ)⁻¹^2)
    (K : ℕ) (hK : 0 < K) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ m : ℤ, m ≠ 0 → ‖fourierCoeff f m‖ ≤ C/(m.natAbs : ℝ)) :
    (∑ m ∈ (frequencyWindow K).erase 0,
        ‖fourierCoeff (orbitFejer f ((2*Real.pi*ω : ℝ) : PhaseCircle) R) m‖) ≤ fejerLowBudget C q R K := by
  calc
    _ ≤ ∑ m ∈ (frequencyWindow K).erase 0, C*fejerLowWeight ω R m := by
      apply Finset.sum_le_sum
      intro m hm
      rw [fourierCoeff_orbitFejer hf,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact (mul_le_mul_of_nonneg_left (hC m (Finset.ne_of_mem_erase hm)) (sq_nonneg _)).trans_eq
        (by unfold fejerLowWeight; ring)
    _ ≤ _ := by
      rw [← Finset.mul_sum,fejerLowBudget]
      exact mul_le_mul_of_nonneg_left (rational_approximant_fejer_low_modes ω hq hR hc hω K hK) hC0

#print axioms rational_approximant_fejer_coeff_sum
end ExtendedHarper
