import ExtendedHarper.GreenCorrectionL1
import ExtendedHarper.StandingWaveExclusion

/-! The midpoint measurement in the manuscript. -/

noncomputable section

namespace ExtendedHarper

theorem midpoint_pair_distances (Ef Eg : ℝ) :
    |(Ef+Eg)/2-Ef| = |Ef-Eg|/2 ∧ |(Ef+Eg)/2-Eg| = |Ef-Eg|/2 := by
  constructor
  · rw [show (Ef+Eg)/2-Ef = -((Ef-Eg)/2) by ring,abs_neg,abs_div]
    norm_num
  · rw [show (Ef+Eg)/2-Eg = (Ef-Eg)/2 by ring,abs_div]
    norm_num

theorem midpoint_normalization (d : ℝ) (hd : 0 < d) :
    leftMixA d d = (Real.sqrt 2)⁻¹ ∧ leftMixB d d = (Real.sqrt 2)⁻¹ := by
  have hq : d/(d+d) = 1/2 := by field_simp <;> ring
  simp only [leftMixA,leftMixB,hq,one_div,Real.sqrt_inv,and_self]

/-- Algebraic error of the local displacement after factoring out
the equal midpoint mixture factors. -/
theorem midpoint_entry_ratio_bound (f W : ℂ) (v ε δ τ : ℝ)
    (hv : 0 < v) (hε : |ε| = 1) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (hτ : 0 ≤ τ) (hvτ : τ ≤ v/2)
    (hf : ‖f-1‖ ≤ δ) (hW : ‖W+(ε*v : ℝ)‖ ≤ τ) :
    ‖f^2/W+(ε/v : ℝ)‖ ≤ 6*δ/v+2*τ/v^2 := by
  let c : ℂ := (-(ε*v : ℝ) : ℝ)
  have hc : ‖c‖ = v := by
    simp only [c,Complex.norm_real,Real.norm_eq_abs,abs_neg,abs_mul,hε,one_mul,abs_of_pos hv]
  have hW' : ‖W-c‖ ≤ τ := by simpa only [c,Complex.ofReal_neg,sub_neg_eq_add] using hW
  have hw : v/2 ≤ ‖W‖ := by
    have he := norm_sub_le W (W-c)
    rw [sub_sub_cancel,hc] at he
    linarith only [he,hW',hvτ]
  have hw₀ : W ≠ 0 := norm_pos_iff.mp ((by linarith only [hv] : 0 < v/2).trans_le hw)
  have hc₀ : c ≠ 0 := norm_pos_iff.mp (hc.symm ▸ hv)
  have ha : ε^2 = 1 := by rw [← sq_abs,hε,one_pow]
  have hInv : c⁻¹ = -((ε/v : ℝ) : ℂ) := by
    apply inv_eq_of_mul_eq_one_left
    unfold c
    push_cast
    have he : (ε : ℂ)^2 = 1 := by exact_mod_cast ha
    have hv₀ : (v : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
    field_simp
    linear_combination he
  have hfp : ‖f+1‖ ≤ 3 := by
    have he := norm_add_le (f-1) (2:ℂ)
    rw [show f-1+2 = f+1 by ring] at he
    have hd : ‖(2:ℂ)‖ = 2 := by norm_num
    linarith only [he,hd,hf,hδ']
  have hf2 : ‖f^2-1‖ ≤ 3*δ := by
    rw [show f^2-1 = (f-1)*(f+1) by ring,norm_mul]
    exact (mul_le_mul hf hfp (norm_nonneg _) hδ).trans_eq (by ring)
  rw [← sub_neg_eq_add,← hInv,show f^2/W-c⁻¹ = (f^2-1)/W+(c-W)/(W*c) by
    field_simp [hw₀,hc₀] <;> ring]
  apply (norm_add_le _ _).trans
  rw [norm_div,norm_div,norm_mul,hc,norm_sub_rev c W]
  have ht₁ : ‖f^2-1‖/‖W‖ ≤ 6*δ/v := by
    calc
      _ ≤ 3*δ/‖W‖ := div_le_div_of_nonneg_right hf2 (norm_nonneg _)
      _ ≤ 3*δ/(v/2) := div_le_div_of_nonneg_left (by positivity) (by positivity) hw
      _ = _ := by ring
  have ht₂ : ‖W-c‖/(‖W‖*v) ≤ 2*τ/v^2 := by
    calc
      _ ≤ τ/(‖W‖*v) := div_le_div_of_nonneg_right hW' (by positivity)
      _ ≤ τ/((v/2)*v) := div_le_div_of_nonneg_left hτ (by positivity)
        (mul_le_mul_of_nonneg_right hw hv.le)
      _ = _ := by ring
  exact add_le_add ht₁ ht₂

#print axioms midpoint_entry_ratio_bound

/-- At the midpoint both mixing amplitudes equal 1/√2 and the
odd wave vanishes at zero. Factoring the two equal amplitudes
leaves the local ratio used for the signed Green measurement. -/
theorem midpoint_green_ratio_exact (α : ℝ) (t : Hoppings) (γ ε d : ℝ)
    (hd : 0 < d) (f g : ℤ → ℂ) (hg : g 0 = 0) :
    let a := leftMixA d d
    let b := leftMixB d d
    let X := mixedLeft a b ε f g
    let Y := mixedRight a b ε f g
    approximateGreen α t γ X Y 0 0 = (f 0)^2/(2*spliceForce α t γ X Y 0) := by
  dsimp only
  let a := leftMixA d d
  let b := leftMixB d d
  let X := mixedLeft a b ε f g
  let Y := mixedRight a b ε f g
  let W := spliceForce α t γ X Y 0
  have hnorm : a = (Real.sqrt 2)⁻¹ ∧ b = (Real.sqrt 2)⁻¹ := midpoint_normalization d hd
  have ha : (a : ℂ)^2 = 1/2 := by
    have h : a^2 = 1/2 := by rw [hnorm.1,inv_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),one_div]
    simpa only [Complex.ofReal_pow,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] using congrArg Complex.ofReal h
  have hX : X 0 = (a : ℂ)*f 0 := by simp [X,mixedLeft,hg]
  have hY : Y 0 = (a : ℂ)*f 0 := by simp [Y,mixedRight,hg]
  change splicedStandingWave γ X Y 0 0/W = _
  rw [splice_eq_left _ _ _ _ _ le_rfl,shiftedEnvelope_center,hX,hY]
  rw [show (a : ℂ)*f 0*((a : ℂ)*f 0) = (a : ℂ)^2*(f 0)^2 by ring,ha]
  ring

/-- Quantitative signed midpoint measurement. The τ bound controls
the normalized central jump, while r measures the total ℓ¹ force
correction. Substituting the manuscript's small-s estimates gives
its signed leading value and O(s) remainder. -/
theorem midpoint_green_measurement_bound (α : ℝ) (t : Hoppings) (E γ ε d v δ τ : ℝ)
    (hd : 0 < d) (hv : 0 < v) (hε : |ε| = 1) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (hτ : 0 ≤ τ) (hvτ : τ ≤ v/2) (f g : ℤ → ℂ) (hg : g 0 = 0) (hf : ‖f 0-1‖ ≤ δ)
    (hγ : 0 < γ) (A B M : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hM : 0 ≤ M) :
    let a := leftMixA d d
    let b := leftMixB d d
    let X := mixedLeft a b ε f g
    let Y := mixedRight a b ε f g
    let r := B*(1+2/(Real.exp γ-1))
    (∀ j p, ‖approximateGreen α t γ X Y j p‖ ≤ A*expDecay γ (j-p)) →
    (∀ j p, ‖rowGreenDefect α t E γ X Y j p‖ ≤ B*expDecay γ (j-p)) →
    r < 1 →
    (∀ p, ‖approximateGreen α t γ X Y 0 p‖ ≤ M) →
    ‖2*spliceForce α t γ X Y 0+(ε*v : ℝ)‖ ≤ τ →
    ‖Ring.inverse (rowEnergyOperator α t E) (lp.single 2 0 1) 0+(ε/v : ℝ)‖ ≤
      M*(r/(1-r))+(6*δ/v+2*τ/v^2) := by
  dsimp only
  let X := mixedLeft (leftMixA d d) (leftMixB d d) ε f g
  let Y := mixedRight (leftMixA d d) (leftMixB d d) ε f g
  let L := approximateGreen α t γ X Y 0 0
  let V := Ring.inverse (rowEnergyOperator α t E) (lp.single 2 0 1) 0
  intro hK hD hs hKM hW
  have hloc : ‖L+(ε/v : ℝ)‖ ≤ 6*δ/v+2*τ/v^2 := by
    rw [show L = (f 0)^2/(2*spliceForce α t γ X Y 0) from
      midpoint_green_ratio_exact α t γ ε d hd f g hg]
    exact midpoint_entry_ratio_bound _ _ v ε δ τ hv hε hδ hδ' hτ hvτ hf hW
  have hg' := measuredGreen_entry_correction α t E γ X Y hγ A B M hA hB hM hK hD hs 0 0 hKM
  change ‖V-L‖ ≤ _ at hg'
  change ‖V + (ε/v : ℝ)‖ ≤ _
  rw [show V+(ε/v : ℝ) = (V-L)+(L+(ε/v : ℝ)) by ring]
  exact (norm_add_le _ _).trans (add_le_add hg' hloc)

#print axioms midpoint_green_measurement_bound

private theorem midpoint_mix_sq (d : ℝ) (hd : 0 < d) :
    leftMixA d d * leftMixB d d = 1/2 := by
  rw [(midpoint_normalization d hd).1,(midpoint_normalization d hd).2,← sq,inv_pow,
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),one_div]

/-- The error in the midpoint Green measurement is controlled by the
small free-wave deviations, the normalized jump, and the ℓ¹ sum
bounded by η/γ, τ and γ. -/
theorem midpoint_green_of_standing_pair (α : ℝ) (t : Hoppings)
    (C k Ef Eg : ℝ) (hneq : Ef ≠ Eg) (f g : ℤ → ℂ)
    (hC : 0 < C) (hk₀ : 0 < k) (hkπ : k < Real.pi)
    (B M ρ δ τ η : ℝ) (hB : 0 ≤ B) (hM : 0 ≤ M) (hρ : 0 ≤ ρ)
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hτ : 0 ≤ τ) (hη : 0 ≤ η)
    (hβ : ∀ j, ‖diagonalBond α t 0 j‖ ≤ B)
    (hβ' : ∀ j, ‖diagonalBond α t 0 j-(C : ℂ)‖ ≤ ρ)
    (hf : ∀ j, ‖f j‖ ≤ M) (hg : ∀ j, ‖g j‖ ≤ M)
    (hg0 : g 0 = 0)
    (hf₀ : ∀ j, ‖f j-freeStandingWave true k j‖ ≤ δ)
    (hg₀ : ∀ j, ‖g j-freeStandingWave false k j‖ ≤ δ)
    (hfη : ∀ j, ‖diagonalRowAction α t 0 f j-(Ef : ℂ)*f j‖ ≤ η)
    (hgη : ∀ j, ‖diagonalRowAction α t 0 g j-(Eg : ℂ)*g j‖ ≤ η)
    (hfτ : ∀ j, ‖rowSkew α t f j-(carrierVelocity C k : ℂ)*g j‖ ≤ τ)
    (hgτ : ∀ j, ‖rowSkew α t g j+(carrierVelocity C k : ℂ)*f j‖ ≤ τ) :
    let E := (Ef+Eg)/2
    let v := carrierVelocity C k
    let ε := standingWaveSeparation Ef Eg
    let γ := |Ef-Eg|/(2*v)
    let u := 8*B*(2*M)^2*γ+2*(ρ*(1+6*δ)+|C| *(6*δ))
    let r := (24*M/v)*(2*η/γ+2*τ+4*B*M*γ)
    γ ≤ 1 → u ≤ v/2 → r ≤ 1/2 →
    ‖Ring.inverse (rowEnergyOperator α t E) (lp.single 2 0 1) 0+(ε/v : ℝ)‖ ≤
      (32*M^2/v)*r + (6*δ/v+2*u/v^2) := by
  dsimp only
  let E := (Ef+Eg)/2
  let v := carrierVelocity C k
  let ε := standingWaveSeparation Ef Eg
  let d := |Ef-Eg|/2
  let γ := |Ef-Eg|/(2*v)
  let u := 8*B*(2*M)^2*γ+2*(ρ*(1+6*δ)+|C| *(6*δ))
  let r := (24*M/v)*(2*η/γ+2*τ+4*B*M*γ)
  intro hγ₁ hu₁ hr₁
  change r ≤ 1/2 at hr₁
  have hv : 0 < v := carrierVelocity_pos C k hC hk₀ hkπ
  have hd : 0 < d := by
    dsimp [d]
    exact div_pos (abs_pos.mpr (sub_ne_zero.mpr hneq)) (by norm_num)
  have hγ : 0 < γ := by
    dsimp [γ]
    exact div_pos (abs_pos.mpr (sub_ne_zero.mpr hneq)) (by positivity)
  have hγabs : |γ| ≤ 1 := by rw [abs_of_pos hγ]; exact hγ₁
  have hε : |ε| = 1 := by dsimp [ε,standingWaveSeparation]; split_ifs <;> simp
  have hdist := midpoint_pair_distances Ef Eg
  have hE : (Eg < E ∧ E < Ef) ∨ (Ef < E ∧ E < Eg) := by
    rcases lt_or_gt_of_ne hneq with h|h <;> dsimp [E]
    · exact Or.inr ⟨by linarith only [h],by linarith only [h]⟩
    · exact Or.inl ⟨by linarith only [h],by linarith only [h]⟩
  have hdecay : envelopeDecay v d d = γ := by
    unfold envelopeDecay γ d
    rw [← sq,Real.sqrt_sq (by positivity)]
    ring
  let a := leftMixA d d
  let b := leftMixB d d
  let X := mixedLeft a b ε f g
  let Y := mixedRight a b ε f g
  have hab : a*b = 1/2 := midpoint_mix_sq d hd
  obtain ⟨ha,ha₁,hb,hb₁⟩ := mixWeights_bounds d d hd hd
  have hac : |a| ≤ 1 := by rwa [abs_of_nonneg ha.le]
  have hbc : |ε*b| ≤ 1 := by rwa [abs_mul,hε,one_mul,abs_of_nonneg hb.le]
  have hX (j : ℤ) : ‖X j‖ ≤ 2*M := by
    unfold X mixedLeft
    apply (norm_add_le _ _).trans
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    have h₁ := mul_le_mul hac (hf j) (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
    have h₂ := mul_le_mul hbc (hg j) (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
    simp only [abs_mul] at h₂
    linarith only [h₁,h₂]
  have hY (j : ℤ) : ‖Y j‖ ≤ 2*M := by
    unfold Y mixedRight
    apply (norm_sub_le _ _).trans
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    have h₁ := mul_le_mul hac (hf j) (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
    have h₂ := mul_le_mul hbc (hg j) (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
    simp only [abs_mul] at h₂
    linarith only [h₁,h₂]
  let R := 2*η+2*γ*τ+4*B*M*γ^2
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hm := envelope_mixture_cancellation Ef Eg E v hv hE
  change |E-Ef| = d ∧ |E-Eg| = d at hdist
  dsimp only at hm
  rw [hdist.1,hdist.2,hdecay] at hm
  have hm₁ : (Ef-E)*a-γ*v*(ε*b)=0 := hm.1
  have hm₂ : γ*v*a+(Eg-E)*(ε*b)=0 := hm.2
  have hrX (j : ℤ) : ‖envelopeDefect α t E γ X j‖ ≤ R := by
    rw [show X = linearStandingMixture a (ε*b) f g from rfl]
    simpa only [R,abs_of_nonneg hγ.le] using
      envelopeDefect_mixture_norm α t E Ef Eg γ v a (ε*b) f g j B M η τ hB hM hη hτ hγabs
        hac hbc hβ hf hg (hfη j) (hgη j) (hfτ j) (hgτ j) hm₁ hm₂
  have hrY (j : ℤ) : ‖envelopeDefect α t E (-γ) Y j‖ ≤ R := by
    have hu : (Ef-E)*a-(-γ)*v*(-(ε*b))=0 := by linear_combination hm₁
    have hw : (-γ)*v*a+(Eg-E)*(-(ε*b))=0 := by linear_combination -hm₂
    rw [show Y = linearStandingMixture a (-(ε*b)) f g by
      funext i
      simp only [Y,mixedRight,linearStandingMixture,Complex.ofReal_neg,neg_mul,← sub_eq_add_neg]]
    simpa only [R,abs_neg,abs_of_nonneg hγ.le,neg_sq] using
      envelopeDefect_mixture_norm α t E Ef Eg (-γ) v a (-(ε*b)) f g j B M η τ hB hM hη hτ
        (by simpa only [abs_neg] using hγabs) hac (by simpa only [abs_neg] using hbc)
        hβ hf hg (hfη j) (hgη j) (hfτ j) (hgτ j) hu hw
  have hForce (p : ℤ) : ‖2*spliceForce α t γ X Y p+((ε*v : ℝ) : ℂ)‖ ≤ u := by
    have hh := spliceForce_leading_bound α t C k γ a b ε f g p B (2*M) ρ (6*δ)
      hB (by positivity) hρ (by positivity) hγabs ha.le hb.le hε (hβ p) (hβ' p)
      (standingWaveWronskian_error k f g δ hδ hδ₁ hf₀ hg₀ p) hX hY
    have ht : ‖spliceForce α t γ X Y p - (((-(ε*v))*(a*b) : ℝ) : ℂ)‖ ≤
        4*B*(2*M)^2*γ+2*(a*b)*(ρ*(1+6*δ)+|C| *(6*δ)) := by
      simpa only [mul_assoc,abs_of_nonneg hγ.le] using hh
    rw [hab] at ht
    rw [show 2*spliceForce α t γ X Y p+((ε*v : ℝ) : ℂ) =
      (2:ℂ)*(spliceForce α t γ X Y p - (((-(ε*v))*(1/2) : ℝ) : ℂ)) by push_cast; ring,
      norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num]
    exact (mul_le_mul_of_nonneg_left ht (by norm_num)).trans_eq (by dsimp [u]; ring)
  let w := v/4
  have hw : 0 < w := by dsimp [w]; positivity
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hW (p : ℤ) : w ≤ ‖spliceForce α t γ X Y p‖ := by
    have ht := norm_sub_le (2*spliceForce α t γ X Y p+((ε*v : ℝ) : ℂ))
      (2*spliceForce α t γ X Y p)
    rw [add_sub_cancel_left,Complex.norm_real,Real.norm_eq_abs,abs_mul,hε,one_mul,abs_of_pos hv,
      norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num] at ht
    dsimp [w]
    linarith only [ht,hForce p,hu₁]
  let aB := (2*M)*(2*M)/w
  let dB := R*(2*M)/w
  let r' := dB*(1+2/(Real.exp γ-1))
  have haB : 0 ≤ aB := by dsimp [aB]; positivity
  have hdB : 0 ≤ dB := by dsimp [dB]; positivity
  have hr' : 0 ≤ r' := by
    have he := Real.exp_lt_exp.mpr hγ
    rw [Real.exp_zero] at he
    dsimp [r']
    positivity
  have hK := approximateGreen_exp_bound α t γ X Y (2*M) w (by positivity) hw hX hY hW
  have hD := rowGreenDefect_exp_bound α t E γ X Y R (2*M) w hR (by positivity) hw hX hY hrX hrY hW
  have hr : r' ≤ r := by
    have he : γ ≤ Real.exp γ-1 := by linarith [Real.add_one_le_exp γ]
    have hh : 1+2/(Real.exp γ-1) ≤ 3/γ := by
      have ht := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) hγ he
      have hu := (le_div_iff₀ hγ).mpr (by simpa only [one_mul] using hγ₁ : 1*γ ≤ 1)
      rw [show 3/γ = 1/γ+2/γ by ring]
      exact add_le_add hu ht
    exact (mul_le_mul_of_nonneg_left hh hdB).trans_eq (by dsimp [r,R,dB,w]; field_simp [hγ.ne']; ring)
  have hKM (p : ℤ) : ‖approximateGreen α t γ X Y 0 p‖ ≤ aB := by
    refine (hK 0 p).trans (mul_le_of_le_one_right haB ?_)
    unfold expDecay
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ.le) (abs_nonneg _))
  have hfree : ‖f 0-1‖ ≤ δ := by simpa [freeStandingWave] using hf₀ 0
  have hFin := midpoint_green_measurement_bound α t E γ ε d v δ u hd hv hε hδ hδ₁ hu hu₁
      f g hg0 hfree hγ aB dB aB haB hdB haB hK hD (by change r' < 1; linarith only [hr,hr₁]) hKM (hForce 0)
  change ‖Ring.inverse (rowEnergyOperator α t E) (lp.single 2 0 1) 0 + ((ε/v : ℝ) : ℂ)‖ ≤ _
  refine hFin.trans ?_
  change aB*(r'/(1-r'))+(6*δ/v+2*u/v^2) ≤ _
  have hdv : r'/(1-r') ≤ 2*r := by
    apply (div_le_iff₀ (by linarith only [hr,hr₁])).mpr
    have hh : r ≤ (2*r)*(1-r') := by
      have he := mul_le_mul_of_nonneg_left (by linarith only [hr,hr₁] : (1:ℝ)/2 ≤ 1-r') (by positivity : 0 ≤ 2*r)
      linarith only [he]
    exact hr.trans hh
  exact (add_le_add_left (mul_le_mul_of_nonneg_left hdv haB) _).trans_eq (by dsimp [aB,w] <;> ring)

#print axioms midpoint_green_of_standing_pair

end ExtendedHarper
