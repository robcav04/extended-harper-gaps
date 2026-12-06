import ExtendedHarper.StandingWaveTrials

/-! Consecutive-site coercivity for the manuscript's spatially cut
spectral trials. It uses no averaging of the free harmonics. -/

noncomputable section

namespace ExtendedHarper

theorem labelledPositiveMomentum_mem (α : ℝ) (n m : ℤ)
    (hN₀ : 0 < (n : ℝ)+(m : ℝ)*α) (hN₁ : (n : ℝ)+(m : ℝ)*α < 1) :
    0 < labelledPositiveMomentum α n m ∧ labelledPositiveMomentum α n m < Real.pi := by
  unfold labelledPositiveMomentum
  exact ⟨mul_pos Real.pi_pos (sub_pos.mpr hN₁),mul_lt_of_lt_one_right Real.pi_pos (by linarith)⟩

theorem cosine_pair_identity (k t : ℝ) :
    Real.cos t^2 + Real.cos (t+k)^2 = 1 + Real.cos k * Real.cos (2*t+k) := by
  have ha := Real.cos_add_cos (x := 2*t) (y := 2*(t+k))
  rw [show (2*t+2*(t+k))/2 = 2*t+k by ring,
    show (2*t-2*(t+k))/2 = -k by ring,Real.cos_neg,Real.cos_two_mul,Real.cos_two_mul] at ha
  linarith only [ha]

theorem sine_pair_identity (k t : ℝ) :
    Real.sin t^2 + Real.sin (t+k)^2 = 1 - Real.cos k * Real.cos (2*t+k) := by
  linarith [cosine_pair_identity k t,Real.sin_sq_add_cos_sq t,Real.sin_sq_add_cos_sq (t+k)]

theorem consecutive_pair_mass (even : Bool) (k : ℝ) (j : ℤ) :
    1-|Real.cos k| ≤ ‖freeStandingWave even k j‖^2 + ‖freeStandingWave even k (j+1)‖^2 := by
  let t := k*(j : ℝ)
  have harg : k*((j+1 : ℤ) : ℝ) = t+k := by push_cast; dsimp [t]; ring
  have hprod : |Real.cos k * Real.cos (2*t+k)| ≤ |Real.cos k| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have hb := abs_le.mp hprod
  cases even
  · simp only [freeStandingWave,Bool.false_eq_true,ite_false,norm_neg,Complex.norm_real,
      Real.norm_eq_abs,sq_abs,harg,← show t = k*(j : ℝ) from rfl,sine_pair_identity]
    linarith only [hb.2]
  · simp only [freeStandingWave,ite_true,Complex.norm_real,Real.norm_eq_abs,sq_abs,harg,
      ← show t = k*(j : ℝ) from rfl,cosine_pair_identity]
    linarith only [hb.1]

/-- Strict positivity for every non-endpoint filling. -/
theorem consecutive_pair_mass_positive (k : ℝ) (hk₀ : 0 < k) (hkπ : k < Real.pi) :
    0 < 1-|Real.cos k| := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hk₀ hkπ
  have hc : |Real.cos k|^2 < 1 := by
    rw [sq_abs]
    nlinarith [Real.sin_sq_add_cos_sq k, pow_pos hs 2]
  have h' : |Real.cos k| < 1 := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (add_nonneg (abs_nonneg (Real.cos k)) zero_le_one)]
  linarith

private theorem sq_norm_deficit {u v : ℂ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hbound : ‖v‖ ≤ 1) (hclose : ‖u-v‖ ≤ δ) :
    ‖v‖^2 ≤ ‖u‖^2+2*δ := by
  by_cases huv : ‖v‖ ≤ ‖u‖
  · exact (pow_le_pow_left₀ (norm_nonneg _) huv _).trans (by linarith)
  have hu : ‖u‖ ≤ ‖v‖ := le_of_lt (lt_of_not_ge huv)
  have hsub : ‖v‖-‖u‖ ≤ δ := by
    have ht := norm_add_le u (v-u)
    rw [show u+(v-u) = v by ring,norm_sub_rev] at ht
    linarith only [ht,hclose]
  have hmul : (‖v‖-‖u‖)*(‖v‖+‖u‖) ≤ δ*2 :=
    mul_le_mul hsub (by linarith only [hbound,hu]) (by positivity) hδ
  nlinarith only [hmul]

/-- Uniform perturbative lower bound on every successive pair. This
is the input to the lower norm bound of a long finite cut. -/
theorem standingWave_consecutive_pair_lower (even : Bool) (k : ℝ) (f : ℤ → ℂ)
    (δ : ℝ) (hδ : 0 ≤ δ) (hsmall : 8*δ ≤ 1-|Real.cos k|)
    (hclose : ∀ j, ‖f j - freeStandingWave even k j‖ ≤ δ) (j : ℤ) :
    (1-|Real.cos k|)/2 ≤ ‖f j‖^2+‖f (j+1)‖^2 := by
  have hf := norm_freeStandingWave_le_one even k
  linarith only [consecutive_pair_mass even k j,
    sq_norm_deficit hδ (hf j) (hclose j),sq_norm_deficit hδ (hf (j+1)) (hclose (j+1)),hsmall]

#print axioms standingWave_consecutive_pair_lower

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

private theorem sum_consecutive_pair_lower (F : ℤ → ℝ) (c : ℝ)
    (hp : ∀ j : ℤ, c ≤ F j + F (j+1)) (L : ℕ) :
    (L:ℝ)*c ≤ ∑ j ∈ Finset.range (2*L), F (j : ℤ) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [show 2*(L+1) = 2*L+1+1 by omega,Finset.sum_range_succ,Finset.sum_range_succ]
    have ht := hp (2*(L:ℤ))
    push_cast at *
    linarith only [ih,ht]

/-- The manuscript's disjoint consecutive pairs give the square-root
growth of the norm for a sharp cutoff on 2L consecutive sites. -/
theorem longCut_norm_sq_lower (f : ℤ → ℂ) (c : ℝ)
    (hp : ∀ j, c ≤ ‖f j‖^2+‖f (j+1)‖^2) (L : ℕ) :
    (L:ℝ)*c ≤ ‖cutRow (longCut L) f‖^2 := by
  rw [cutRow_norm_sq,longCut,Finset.sum_map]
  exact sum_consecutive_pair_lower (fun j => ‖f j‖^2) c hp L

#print axioms longCut_norm_sq_lower

def cutBorder (L : ℕ) : Finset ℤ := {-1,0,2*(L : ℤ)-1,2*(L : ℤ)}

def cutValue (S : Finset ℤ) (f : ℤ → ℂ) (j : ℤ) : ℂ :=
  if j ∈ S then f j else 0

def rowCutCommutator (α : ℝ) (t : Hoppings) (L : ℕ) (f : ℤ → ℂ) (j : ℤ) : ℂ :=
  diagonalRowAction α t 0 (cutValue (longCut L) f) j -
    cutValue (longCut L) (diagonalRowAction α t 0 f) j

private theorem rowCutCommutator_eq (α : ℝ) (t : Hoppings) (L : ℕ) (f : ℤ → ℂ) (j : ℤ) :
    rowCutCommutator α t L f j =
      conj (diagonalBond α t 0 (j-1)) *
        ((if j-1 ∈ longCut L then f (j-1) else 0) - if j ∈ longCut L then f (j-1) else 0) +
      diagonalBond α t 0 j *
        ((if j+1 ∈ longCut L then f (j+1) else 0) - if j ∈ longCut L then f (j+1) else 0) := by
  unfold rowCutCommutator diagonalRowAction cutValue
  split_ifs <;> ring

/-- The sharp cutoff commutator vanishes off the two inner and the
two outer endpoints of the interval. -/
theorem rowCutCommutator_off_border (α : ℝ) (t : Hoppings) (L : ℕ)
    (f : ℤ → ℂ) (j : ℤ) (hj : j ∉ cutBorder L) :
    rowCutCommutator α t L f j = 0 := by
  have hj' := hj
  simp only [cutBorder,Finset.mem_insert,Finset.mem_singleton,not_or] at hj'
  have hlo : j-1 ∈ longCut L ↔ j ∈ longCut L := by
    rw [longCut_mem,longCut_mem]
    omega
  have hhi : j+1 ∈ longCut L ↔ j ∈ longCut L := by
    rw [longCut_mem,longCut_mem]
    omega
  simp [rowCutCommutator_eq,hlo,hhi]

private theorem norm_cutValue_diff (S : Finset ℤ) (j i : ℤ) (z : ℂ) :
    ‖(if i ∈ S then z else 0) - if j ∈ S then z else 0‖ ≤ ‖z‖ := by
  split_ifs <;> simp

theorem rowCutCommutator_norm (α : ℝ) (t : Hoppings) (L : ℕ) (f : ℤ → ℂ)
    (B M : ℝ) (hB : 0 ≤ B) (hβ : ∀ j, ‖diagonalBond α t 0 j‖ ≤ B)
    (hf : ∀ j, ‖f j‖ ≤ M) (j : ℤ) :
    ‖rowCutCommutator α t L f j‖ ≤ 2*B*M := by
  rw [rowCutCommutator_eq]
  apply (norm_add_le _ _).trans
  simp only [norm_mul,Complex.norm_conj]
  have hleft := (norm_cutValue_diff (longCut L) j (j-1) (f (j-1))).trans (hf _)
  have hright := (norm_cutValue_diff (longCut L) j (j+1) (f (j+1))).trans (hf _)
  exact (add_le_add (mul_le_mul (hβ _) hleft (norm_nonneg _) hB)
    (mul_le_mul (hβ _) hright (norm_nonneg _) hB)).trans_eq (by ring)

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

theorem rowCutCommutator_cut_norm (α : ℝ) (t : Hoppings) (L : ℕ) (f : ℤ → ℂ)
    (B M : ℝ) (hB : 0 ≤ B) (hM : 0 ≤ M) (hβ : ∀ j, ‖diagonalBond α t 0 j‖ ≤ B)
    (hf : ∀ j, ‖f j‖ ≤ M) :
    ‖cutRow (cutBorder L) (rowCutCommutator α t L f)‖ ≤ 8*B*M := by
  refine (cutRow_norm_le_sum _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ cutBorder L, 2*B*M := Finset.sum_le_sum (fun i _ =>
      rowCutCommutator_norm α t L f B M hB hβ hf i)
    _ = ((cutBorder L).card : ℝ)*(2*B*M) := by simp
    _ ≤ 4*(2*B*M) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast cutBorder_card_le L) (by positivity)
    _ = _ := by ring

#print axioms rowCutCommutator_off_border
#print axioms rowCutCommutator_cut_norm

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

theorem longCut_residual_identity (α : ℝ) (t : Hoppings) (E : ℝ) (L : ℕ) (f : ℤ → ℂ) :
    diagonalJacobiOperator α t 0 (cutRow (longCut L) f) - (E : ℂ) • cutRow (longCut L) f =
      cutRow (longCut L) (fun j => diagonalRowAction α t 0 f j - (E : ℂ)*f j) +
        cutRow (cutBorder L) (rowCutCommutator α t L f) := by
  ext j
  simp only [lp.coeFn_sub,Pi.sub_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,lp.coeFn_add,Pi.add_apply,
    diagonalJacobiOperator_apply,cutRow_apply]
  have hh : (↑(cutRow (longCut L) f) : ℤ → ℂ) = cutValue (longCut L) f := by
    funext i
    exact cutRow_apply _ _ _
  rw [hh]
  by_cases hj : j ∈ cutBorder L
  · rw [ite_eq_left hj,rowCutCommutator]
    unfold cutValue
    split_ifs <;> ring
  · rw [ite_eq_right hj,add_zero]
    have he := rowCutCommutator_off_border α t L f j hj
    rw [rowCutCommutator,sub_eq_zero] at he
    rw [he]
    unfold cutValue
    split_ifs <;> ring

/-- For fixed restoring parameter the sharp cutoff adds a bounded
two-end error, while the interior residual grows only like √L. -/
theorem longCut_residual_bound (α : ℝ) (t : Hoppings) (E : ℝ) (L : ℕ) (f : ℤ → ℂ)
    (B M η : ℝ) (hB : 0 ≤ B) (hM : 0 ≤ M) (hη : 0 ≤ η)
    (hβ : ∀ j, ‖diagonalBond α t 0 j‖ ≤ B) (hf : ∀ j, ‖f j‖ ≤ M)
    (hr : ∀ j, ‖diagonalRowAction α t 0 f j - (E : ℂ)*f j‖ ≤ η) :
    ‖diagonalJacobiOperator α t 0 (cutRow (longCut L) f) - (E : ℂ) • cutRow (longCut L) f‖ ≤
      η*Real.sqrt (2*(L : ℝ)) + 8*B*M := by
  rw [longCut_residual_identity]
  exact (norm_add_le _ _).trans (add_le_add (longCut_norm_uniform L _ η hη hr)
    (rowCutCommutator_cut_norm α t L f B M hB hM hβ hf))

#print axioms longCut_residual_bound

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

/-- Apply the sharp spatial cut to arbitrary lengths and let the
bounded end error disappear against the √L bulk norm. -/
theorem standingWave_spectrum_proximity (α : ℝ) (t : Hoppings) (E : ℝ) (f : ℤ → ℂ)
    (B M η c : ℝ) (hB : 0 ≤ B) (hM : 0 ≤ M) (hη : 0 ≤ η) (hc : 0 < c)
    (hβ : ∀ j, ‖diagonalBond α t 0 j‖ ≤ B) (hf : ∀ j, ‖f j‖ ≤ M)
    (hr : ∀ j, ‖diagonalRowAction α t 0 f j - (E : ℂ)*f j‖ ≤ η)
    (hp : ∀ j, c ≤ ‖f j‖^2+‖f (j+1)‖^2) :
    ∃ z ∈ spectrum ℝ (diagonalJacobiOperator α t 0), |E-z| ≤ η*Real.sqrt 2 / Real.sqrt c := by
  obtain ⟨z,hz,hl⟩ := row_nearest_spectral_lower _ (diagonalJacobiOperator_selfAdjoint α t 0) E
  refine ⟨z,hz,?_⟩
  have hc' : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
  let d := |E-z|
  have hL (L : ℕ) : (d*Real.sqrt c - η*Real.sqrt 2) * Real.sqrt (L:ℝ) ≤ 8*B*M := by
    have hLo := longCut_norm_sq_lower f c hp L
    have hSqrt : Real.sqrt c * Real.sqrt (L:ℝ) ≤ ‖cutRow (longCut L) f‖ := by
      rw [← Real.sqrt_mul hc.le,mul_comm c]
      exact Real.sqrt_le_left (norm_nonneg _) |>.mpr hLo
    have hb := longCut_residual_bound α t E L f B M η hB hM hη hβ hf hr
    have hh := (mul_le_mul_of_nonneg_left hSqrt (abs_nonneg (E-z))).trans
      ((hl (cutRow (longCut L) f)).trans hb)
    change d*(Real.sqrt c*Real.sqrt (L:ℝ)) ≤ _ at hh
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)] at hh
    linarith only [hh]
  change d ≤ _
  rw [le_div_iff₀ hc']
  by_contra! hcontr
  let a := d*Real.sqrt c - η*Real.sqrt 2
  have ha : 0 < a := sub_pos.2 hcontr
  have hnon : 0 ≤ 8*B*M/a := by positivity
  obtain ⟨L,hL'⟩ := exists_nat_gt ((8*B*M/a)^2)
  have hx : 8*B*M/a < Real.sqrt (L:ℝ) := (Real.lt_sqrt (by positivity)).mpr hL'
  have hs := (div_lt_iff₀ ha).mp hx
  have hb := hL L
  change a*Real.sqrt (L:ℝ) ≤ _ at hb
  linarith only [hs,hb]

#print axioms standingWave_spectrum_proximity

open Filter Topology

/-- Spectral points near either tuned energy, uniformly on the same
small restoring-parameter neighbourhood as the trial waves. This is
the spectral inclusion half of the manuscript's width argument. -/
theorem labelled_tuned_energy_near_spectrum (α : ℝ) (hα : Irrational α) (n m : ℤ)
    (hh : 0 < m.natAbs) (C D x y : ℝ) (hC : C ≠ 0) (even : Bool)
    (hN₀ : 0 < (n : ℝ)+(m : ℝ)*α) (hN₁ : (n : ℝ)+(m : ℝ)*α < 1)
    (e : ℝ → ℝ) (he₀ : e 0 = rowFreeEnergy (Real.pi*α) (1-n) m.natAbs C 0)
    (hc : ContinuousAt e 0)
    (he : ∀ᶠ s in 𝓝 (0:ℝ), standingWaveEquation (Real.pi*α) (1-n) m.natAbs C D x y
      (trialParity even) (s,e s) = 0) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∀ᶠ s in 𝓝 (0:ℝ),
      ∃ z ∈ spectrum ℝ (diagonalJacobiOperator α (restoringHops C D x y s) 0),
        |e s-z| ≤ Q*|s|^(m.natAbs+2) := by
  let k := labelledPositiveMomentum α n m
  let c := (1-|Real.cos k|)/2
  have hk := labelledPositiveMomentum_mem α n m hN₀ hN₁
  have hcp := consecutive_pair_mass_positive k hk.1 hk.2
  have hc' : 0 < c := by dsimp [c]; linarith
  obtain ⟨_,K,L,hK,hL,hb⟩ := labelled_standing_wave_trial α hα n m hh C D x y hC even e he₀ hc he
  have hsmall : ∀ᶠ s : ℝ in 𝓝 0, 8*K*|s| ≤ 1-|Real.cos k| := by
    have hct : ContinuousAt (fun s : ℝ => 8*K*|s|) 0 := by fun_prop
    apply hct.eventually (p := fun t : ℝ => t ≤ 1-|Real.cos k|)
    simp only [abs_zero,mul_zero]
    exact mem_of_superset (Iio_mem_nhds hcp) (fun x hx => (show x < 1-|Real.cos k| from hx).le)
  refine ⟨L*Real.sqrt 2/Real.sqrt c,by positivity,?_⟩
  filter_upwards [hb,hsmall] with s hs hs'
  let t := restoringHops C D x y s
  let f (j : ℤ) := labelledTrialScale even m *
    guardedStandingWave (Real.pi*α) (1-n) m.natAbs C D x y (e s) s (trialWavePair even) j
  let M := 1+K*|s|
  let B := |C|+|s*x|+|s^2*D|
  have hf (j : ℤ) : ‖f j‖ ≤ M :=
    norm_le_one_add_of_freeStandingWave_close (even := even) (k := k) (j := j) (hs j).1
  have hbond (j : ℤ) : ‖diagonalBond α t 0 j‖ ≤ B := by
    let θ := (2*(j : ℝ)+1)*Real.pi*α
    let X := ((s*x : ℝ) : ℂ)*Complex.exp ((θ : ℂ)*Complex.I)
    let Y := ((s^2*D : ℝ) : ℂ)*Complex.exp (((2*θ : ℝ) : ℂ)*Complex.I)
    have h := (restoring_mirror_coefficients α C D x y s j).1
    change diagonalBond α t 0 j = (C : ℂ)+X+Y at h
    rw [h]
    refine (norm_add_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans_eq ?_)
    simp only [B,X,Y,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul]
  obtain ⟨z,hz,hz'⟩ := standingWave_spectrum_proximity α t (e s) f B M (L*|s|^(m.natAbs+2)) c
    (by dsimp [B]; positivity) (by dsimp [M]; positivity) (by positivity) hc' hbond hf
    (fun j => (hs j).2)
    (standingWave_consecutive_pair_lower even k f (K*|s|) (by positivity)
      (by simpa only [mul_assoc] using hs') (fun j => (hs j).1))
  refine ⟨z,hz,hz'.trans_eq ?_⟩
  ring

#print axioms labelled_tuned_energy_near_spectrum

end ExtendedHarper
