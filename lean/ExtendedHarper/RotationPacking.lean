import ExtendedHarper.RotationSmallDivisors
import Mathlib.Analysis.PSeries

/-! Binning the values of a separated rotation orbit by the distance to
the nearest integer. There is at most one phase on each side in each
bin of radius 1/(2q). -/

noncomputable section
namespace ExtendedHarper
open Set
set_option maxHeartbeats 800000

def signedRotationRemainder (ω : ℝ) (m : ℤ) : ℝ :=
  (m : ℝ)*ω - round ((m : ℝ)*ω)

def signedRotationBin (q : ℕ) (ω : ℝ) (m : ℤ) : Bool × ℤ :=
  (decide (0 ≤ signedRotationRemainder ω m), ⌊(2*(q : ℝ))*|signedRotationRemainder ω m|⌋)

private theorem coe_rotationRemainder (ω : ℝ) (m : ℤ) :
    ((signedRotationRemainder ω m : ℝ) : UnitAddCircle) =
      (((m : ℝ)*ω : ℝ) : UnitAddCircle) := by
  have hz (r : ℤ) : ((r : ℝ) : UnitAddCircle) = 0 := by
    have he : (r : ℝ) = r • (1 : ℝ) := by simp [zsmul_eq_mul]
    rw [he,AddCircle.coe_zsmul,AddCircle.coe_period,smul_zero]
  rw [signedRotationRemainder,QuotientAddGroup.mk_sub,hz,sub_zero]

theorem signedRotationBin_range (q : ℕ) (ω : ℝ) (m : ℤ) :
    (signedRotationBin q ω m).2 ∈ Finset.Icc (0 : ℤ) (q : ℤ) := by
  unfold signedRotationBin
  simp only [Finset.mem_Icc]
  have hrem : |signedRotationRemainder ω m| ≤ 1/2 := abs_sub_round _
  have hq : 0 ≤ (2*(q : ℝ)) := by positivity
  refine ⟨Int.floor_nonneg.mpr (mul_nonneg hq (abs_nonneg _)),?_⟩
  have hb : (2*(q : ℝ))*|signedRotationRemainder ω m| ≤ (q : ℝ) := by
    linarith [mul_le_mul_of_nonneg_left hrem hq]
  simpa using Int.floor_mono hb

theorem signedRotationBin_injOn (ω : ℝ) {a : ℤ} {q : ℕ}
    (hq : 0 < q) (hc : Int.gcd (q : ℤ) a = 1)
    (hω : |ω-(a : ℝ)/(q : ℝ)| < (q : ℝ)⁻¹^2)
    (S : Set ℤ) (hS : ∀ k ∈ S, ∀ l ∈ S, 2*(k-l).natAbs ≤ q) :
    Set.InjOn (signedRotationBin q ω) S := by
  intro k hk l hl he
  by_contra hn
  let x := signedRotationRemainder ω k
  let y := signedRotationRemainder ω l
  have hsign : (0 ≤ x) ↔ (0 ≤ y) := by
    have hh := congrArg Prod.fst he
    change decide (0 ≤ x) = decide (0 ≤ y) at hh
    by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y <;> simp_all only [decide_true,decide_false,Bool.false_eq_true,Bool.true_eq_false,iff_self]
  have hb := congrArg Prod.snd he
  change ⌊(2*(q : ℝ))*|x|⌋ = ⌊(2*(q : ℝ))*|y|⌋ at hb
  have hdist : |x-y| = abs (|x| - |y|) := by
    by_cases hx : 0 ≤ x
    · simp [abs_of_nonneg hx,abs_of_nonneg (hsign.mp hx)]
    · have hy : ¬ 0 ≤ y := fun hh => hx (hsign.mpr hh)
      simp only [abs_of_nonpos (le_of_not_ge hx),abs_of_nonpos (le_of_not_ge hy),
        neg_sub_neg,abs_sub_comm]
  have hb' := Int.abs_sub_lt_one_of_floor_eq_floor hb
  have hq' : 0 < (2*(q : ℝ)) := by exact mul_pos (by norm_num) (Nat.cast_pos.mpr hq)
  rw [← mul_sub,abs_mul,abs_of_pos hq',← hdist] at hb'
  have hlt : |x-y| < 1/(2*(q : ℝ)) := (lt_div_iff₀ hq').mpr (by simpa [mul_comm] using hb')
  have hs := rational_approximant_circle_pair_separation ω hq hc hω hn (hS k hk l hl)
  rw [← coe_rotationRemainder ω k,← coe_rotationRemainder ω l,dist_eq_norm,← QuotientAddGroup.mk_sub,
    UnitAddCircle.norm_eq] at hs
  change 1/(2*(q : ℝ)) ≤ |x-y-round (x-y)| at hs
  have hround := round_le (x-y) 0
  simp only [Int.cast_zero,sub_zero] at hround
  exact (not_le.mpr hlt) (hs.trans hround)

#print axioms signedRotationBin_injOn

theorem signedRotationBin_sum_le (ω : ℝ) {a : ℤ} {q : ℕ}
    (hq : 0 < q) (hc : Int.gcd (q : ℤ) a = 1)
    (hω : |ω-(a : ℝ)/(q : ℝ)| < (q : ℝ)⁻¹^2)
    (S : Finset ℤ) (hS : ∀ k ∈ S, ∀ l ∈ S, 2*(k-l).natAbs ≤ q)
    (v : ℤ → ℝ) (hv : ∀ j ∈ Finset.Icc (0 : ℤ) (q : ℤ), 0 ≤ v j) :
    (∑ k ∈ S, v (signedRotationBin q ω k).2) ≤ 2*∑ j ∈ Finset.Icc (0 : ℤ) (q : ℤ), v j := by
  let b := signedRotationBin q ω
  let I := Finset.Icc (0 : ℤ) (q : ℤ)
  have hi : Set.InjOn b (S : Set ℤ) := signedRotationBin_injOn ω hq hc hω _ hS
  have hs : S.image b ⊆ (Finset.univ : Finset Bool) ×ˢ I := by
    intro p hp
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _,signedRotationBin_range q ω k⟩
  calc
    _ = ∑ p ∈ S.image b, v p.2 := (Finset.sum_image hi).symm
    _ ≤ ∑ p ∈ (Finset.univ : Finset Bool) ×ˢ I, v p.2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hs (fun p hp _ => hv p.2 (Finset.mem_product.mp hp).2)
    _ = _ := by rw [Finset.sum_product]; simp [Finset.sum_const,nsmul_eq_mul,I]

#print axioms signedRotationBin_sum_le

def rotationFejerBinMajorant (q R : ℕ) (j : ℤ) : ℝ :=
  if j = 0 then 1 else ((q : ℝ)/((R : ℝ)*(j : ℝ)))^2

theorem orbitGeometric_sq_le_rotationBin (ω : ℝ) {q R : ℕ} (hq : 0 < q) (hR : 0 < R)
    (m : ℤ) :
    ‖orbitGeometric (fourier m (((2*Real.pi*ω : ℝ) : PhaseCircle))) R‖^2 ≤
      rotationFejerBinMajorant q R (signedRotationBin q ω m).2 := by
  let j := (signedRotationBin q ω m).2
  let z := fourier m (((2*Real.pi*ω : ℝ) : PhaseCircle))
  have hz : ‖z‖ = 1 := fourier_norm_phase _ _
  change ‖orbitGeometric z R‖^2 ≤ rotationFejerBinMajorant q R j
  by_cases h0 : j = 0
  · rw [rotationFejerBinMajorant,ite_eq_left h0,← one_pow 2]
    exact pow_le_pow_left₀ (norm_nonneg _) (orbitGeometric_norm_le_one hz hR) _
  · rw [rotationFejerBinMajorant,ite_eq_right h0]
    have hj : 0 < j :=
      lt_of_le_of_ne (Finset.mem_Icc.mp (signedRotationBin_range q ω m)).1 (Ne.symm h0)
    have hj' : 0 < (j : ℝ) := by exact_mod_cast hj
    have hq' : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
    have hR' : 0 < (R : ℝ) := Nat.cast_pos.mpr hR
    have hfloor : (j : ℝ) ≤ (2*(q : ℝ))*|signedRotationRemainder ω m| := Int.floor_le _
    have hchar := phase_character_sub_one_lower m ω
    rw [UnitAddCircle.norm_eq] at hchar
    change 4*|signedRotationRemainder ω m| ≤ ‖z-1‖ at hchar
    have hdiv : (2*(j : ℝ))/(q : ℝ) ≤ ‖z-1‖ := by
      apply (div_le_iff₀ hq').mpr
      have hb := mul_le_mul_of_nonneg_right hchar hq'.le
      nlinarith only [hfloor,hb]
    have hz1 : z ≠ 1 := fun he => by
      rw [he,sub_self,norm_zero] at hdiv
      exact (not_le.mpr (div_pos (by positivity) hq')) hdiv
    have hden : (R : ℝ)*(2*(j : ℝ)/(q : ℝ)) ≤ (R : ℝ)*‖z-1‖ :=
      mul_le_mul_of_nonneg_left hdiv hR'.le
    apply pow_le_pow_left₀ (norm_nonneg _) _ _
    calc
      _ ≤ 2/((R : ℝ)*‖z-1‖) := orbitGeometric_small_divisor_bound hz hR hz1
      _ ≤ 2/((R : ℝ)*(2*(j : ℝ)/(q : ℝ))) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
      _ = _ := by field_simp

theorem rational_approximant_fejer_bin_sum (ω : ℝ) {a : ℤ} {q R : ℕ}
    (hq : 0 < q) (hR : 0 < R) (hc : Int.gcd (q : ℤ) a = 1)
    (hω : |ω-(a : ℝ)/(q : ℝ)| < (q : ℝ)⁻¹^2)
    (S : Finset ℤ) (hS : ∀ k ∈ S, ∀ l ∈ S, 2*(k-l).natAbs ≤ q) :
    (∑ m ∈ S, ‖orbitGeometric (fourier m (((2*Real.pi*ω : ℝ) : PhaseCircle))) R‖^2) ≤
      2*∑ j ∈ Finset.Icc (0 : ℤ) (q : ℤ), rotationFejerBinMajorant q R j :=
  (Finset.sum_le_sum (fun m _ => orbitGeometric_sq_le_rotationBin ω hq hR m)).trans
    (signedRotationBin_sum_le ω hq hc hω S hS _
      (fun j _ => by unfold rotationFejerBinMajorant; split <;> positivity))

#print axioms rational_approximant_fejer_bin_sum

def inverseSquareIntMass : ℝ := ∑' m : ℤ, 1/((m : ℝ)^2)

theorem inverseSquareIntMass_nonneg : 0 ≤ inverseSquareIntMass :=
  tsum_nonneg (fun _ => by positivity)

theorem finite_inv_square_sum_le_mass (S : Finset ℤ) :
    (∑ m ∈ S, 1/((m : ℝ)^2)) ≤ inverseSquareIntMass :=
  (Real.summable_one_div_int_pow.mpr (by decide : 1 < 2)).sum_le_tsum S
    (fun _ _ => by positivity)

private theorem rotationFejerBinMajorant_eq (q R : ℕ) (j : ℤ) :
    rotationFejerBinMajorant q R j =
      (if j = 0 then 1 else 0)+(q/(R : ℝ))^2*(1/((j : ℝ)^2)) := by
  by_cases h : j = 0
  · subst j; simp [rotationFejerBinMajorant]
  · simp only [rotationFejerBinMajorant,h,ite_false,zero_add]
    ring

theorem rational_approximant_fejer_block_bound (ω : ℝ) {a : ℤ} {q R : ℕ}
    (hq : 0 < q) (hR : 0 < R) (hc : Int.gcd (q : ℤ) a = 1)
    (hω : |ω-(a : ℝ)/(q : ℝ)| < (q : ℝ)⁻¹^2)
    (S : Finset ℤ) (hS : ∀ k ∈ S, ∀ l ∈ S, 2*(k-l).natAbs ≤ q) :
    (∑ m ∈ S, ‖orbitGeometric (fourier m (((2*Real.pi*ω : ℝ) : PhaseCircle))) R‖^2) ≤
      2+2*(q/(R : ℝ))^2*inverseSquareIntMass := by
  refine (rational_approximant_fejer_bin_sum ω hq hR hc hω S hS).trans ?_
  simp_rw [rotationFejerBinMajorant_eq,Finset.sum_add_distrib,← Finset.mul_sum]
  have he : (∑ j ∈ Finset.Icc (0 : ℤ) (q : ℤ), if j = 0 then (1 : ℝ) else 0) = 1 := by simp
  rw [he]
  calc
    _ ≤ 2*(1+(q/(R : ℝ))^2*inverseSquareIntMass) := by
      gcongr
      exact finite_inv_square_sum_le_mass _
    _ = _ := by ring

theorem rational_approximant_fejer_initial_block_bound (ω : ℝ) {a : ℤ} {q R : ℕ}
    (hq : 0 < q) (hR : 0 < R) (hc : Int.gcd (q : ℤ) a = 1)
    (hω : |ω-(a : ℝ)/(q : ℝ)| < (q : ℝ)⁻¹^2)
    (S : Finset ℤ) (hS : ∀ k ∈ S, ∀ l ∈ S, 2*(k-l).natAbs ≤ q)
    (hS' : ∀ k ∈ S, k ≠ 0 ∧ 2*k.natAbs ≤ q) :
    (∑ m ∈ S, ‖orbitGeometric (fourier m (((2*Real.pi*ω : ℝ) : PhaseCircle))) R‖^2) ≤
      2*(q/(R : ℝ))^2*inverseSquareIntMass := by
  let v (j : ℤ) : ℝ := (q/(R : ℝ))^2*(1/((j : ℝ)^2))
  have hh (m : ℤ) (hm : m ∈ S) : (signedRotationBin q ω m).2 ≠ 0 := by
    obtain ⟨hm',hmq⟩ := hS' m hm
    have hr := rational_approximant_circle_separation ω hq hc hω hm' hmq
    rw [UnitAddCircle.norm_eq] at hr
    change 1/(2*(q : ℝ)) ≤ |signedRotationRemainder ω m| at hr
    have hpos : 0 < (2*(q : ℝ)) := mul_pos (by norm_num) (Nat.cast_pos.mpr hq)
    have hl := (div_le_iff₀ hpos).mp hr
    have hj : 1 ≤ (signedRotationBin q ω m).2 := by
      apply Int.le_floor.mpr
      push_cast
      linarith only [hl]
    omega
  refine (Finset.sum_le_sum (fun m hm => (orbitGeometric_sq_le_rotationBin ω hq hR m).trans_eq ?_)).trans
    ((signedRotationBin_sum_le ω hq hc hω S hS v (fun _ _ => by unfold v; positivity)).trans ?_)
  · rw [rotationFejerBinMajorant_eq,ite_eq_right (hh m hm),zero_add]
  · unfold v
    rw [← Finset.mul_sum,← mul_assoc]
    exact mul_le_mul_of_nonneg_left (finite_inv_square_sum_le_mass _) (mul_nonneg (by norm_num) (sq_nonneg _))

#print axioms rational_approximant_fejer_block_bound
#print axioms rational_approximant_fejer_initial_block_bound

theorem rational_approximant_fejer_initial_weighted_bound (ω : ℝ) {a : ℤ} {q R : ℕ}
    (hq : 0 < q) (hR : 0 < R) (hc : Int.gcd (q : ℤ) a = 1)
    (hω : |ω-(a : ℝ)/(q : ℝ)| < (q : ℝ)⁻¹^2)
    (S : Finset ℤ) (hS : ∀ k ∈ S, ∀ l ∈ S, 2*(k-l).natAbs ≤ q)
    (hS' : ∀ k ∈ S, k ≠ 0 ∧ 2*k.natAbs ≤ q) :
    (∑ m ∈ S, ((m.natAbs : ℝ)⁻¹) *
        ‖orbitGeometric (fourier m (((2*Real.pi*ω : ℝ) : PhaseCircle))) R‖^2) ≤
      Real.sqrt 2 * inverseSquareIntMass * (q/(R : ℝ)) := by
  let F (m : ℤ) := (m.natAbs : ℝ)⁻¹
  let G (m : ℤ) := ‖orbitGeometric (fourier m (((2*Real.pi*ω : ℝ) : PhaseCircle))) R‖^2
  let C := inverseSquareIntMass
  have hC : 0 ≤ C := inverseSquareIntMass_nonneg
  have hF : (∑ m ∈ S, (F m)^2) ≤ C := by
    have he (m : ℤ) : (F m)^2 = 1/((m : ℝ)^2) := by
      obtain ⟨j,rfl | rfl⟩ := m.eq_nat_or_neg <;> simp [F,one_div,inv_pow]
    simp_rw [he]
    exact finite_inv_square_sum_le_mass S
  have hG (m : ℤ) : 0 ≤ G m ∧ G m ≤ 1 := by
    unfold G
    refine ⟨sq_nonneg _,?_⟩
    exact (pow_le_pow_left₀ (norm_nonneg _) (orbitGeometric_norm_le_one
      (fourier_norm_phase _ _) hR) 2).trans_eq (one_pow _)
  have hG' : (∑ m ∈ S, (G m)^2) ≤ 2*(q/(R : ℝ))^2*C := calc
    _ ≤ ∑ m ∈ S, G m :=
      Finset.sum_le_sum (fun m _ => by nlinarith [mul_nonneg (hG m).1 (sub_nonneg.mpr (hG m).2)])
    _ ≤ _ := rational_approximant_fejer_initial_block_bound ω hq hR hc hω S hS hS'
  have hqr : 0 ≤ q/(R : ℝ) := by positivity
  change (∑ m ∈ S, F m*G m) ≤ _
  calc
    _ ≤ Real.sqrt (∑ m ∈ S, (F m)^2) * Real.sqrt (∑ m ∈ S, (G m)^2) :=
      Real.sum_mul_le_sqrt_mul_sqrt S F G
    _ ≤ Real.sqrt C * Real.sqrt (2*(q/(R : ℝ))^2*C) :=
      mul_le_mul (Real.sqrt_le_sqrt hF) (Real.sqrt_le_sqrt hG') (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by
      rw [Real.sqrt_mul (mul_nonneg (by norm_num) (sq_nonneg _) : 0 ≤ 2*(q/(R : ℝ))^2),
        Real.sqrt_mul (show (0 : ℝ) ≤ 2 by norm_num),Real.sqrt_sq hqr]
      rw [show Real.sqrt C * (Real.sqrt 2 * (q/(R : ℝ)) * Real.sqrt C) =
        (Real.sqrt C * Real.sqrt C) * Real.sqrt 2 * (q/(R : ℝ)) by ring,Real.mul_self_sqrt hC]
      ring

#print axioms rational_approximant_fejer_initial_weighted_bound

theorem rational_approximant_fejer_outer_weighted_bound (ω : ℝ) {a : ℤ} {q R L : ℕ}
    (hq : 0 < q) (hR : 0 < R) (hL : 0 < L) (hc : Int.gcd (q : ℤ) a = 1)
    (hω : |ω-(a : ℝ)/(q : ℝ)| < (q : ℝ)⁻¹^2)
    (S : Finset ℤ) (hS : ∀ k ∈ S, ∀ l ∈ S, 2*(k-l).natAbs ≤ q)
    (hS' : ∀ k ∈ S, L ≤ k.natAbs) :
    (∑ m ∈ S, ((m.natAbs : ℝ)⁻¹) *
        ‖orbitGeometric (fourier m (((2*Real.pi*ω : ℝ) : PhaseCircle))) R‖^2) ≤
      (2+2*(q/(R : ℝ))^2*inverseSquareIntMass)/(L : ℝ) := by
  let g (m : ℤ) := ‖orbitGeometric (fourier m (((2*Real.pi*ω : ℝ) : PhaseCircle))) R‖^2
  have hL' : 0 < (L : ℝ) := Nat.cast_pos.mpr hL
  change (∑ m ∈ S, ((m.natAbs : ℝ)⁻¹)*g m) ≤ _
  calc
    _ ≤ ∑ m ∈ S, (L : ℝ)⁻¹*g m :=
      Finset.sum_le_sum (fun m hm => mul_le_mul_of_nonneg_right
        (inv_anti₀ hL' (Nat.cast_le.mpr (hS' m hm))) (sq_nonneg _))
    _ = (L : ℝ)⁻¹*(∑ m ∈ S, g m) := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := by
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (rational_approximant_fejer_block_bound ω hq hR hc hω S hS)
        (inv_nonneg.mpr hL'.le)

#print axioms rational_approximant_fejer_outer_weighted_bound
end ExtendedHarper
