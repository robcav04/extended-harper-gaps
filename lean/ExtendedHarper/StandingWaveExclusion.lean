import ExtendedHarper.StandingWaveResolvent

/-! Quantitative spectral exclusion from the manuscript's spliced
waves. All parameters here refer to its physical spatial row. -/

noncomputable section

namespace ExtendedHarper

/-- The manuscript's summed error estimate, retaining its three
scales. Here η is the standing-wave error and δ the skew error. -/
theorem schur_error_three_scales (v df dg η δ Q : ℝ)
    (hv : 0 < v) (hf : 0 < df) (hg : 0 < dg) (hη : 0 ≤ η) (hδ : 0 ≤ δ) (hQ : 0 ≤ Q)
    (hγ : envelopeDecay v df dg ≤ 1) :
    let d := min df dg
    let D := df+dg
    let γ := envelopeDecay v df dg
    let A := leftMixA df dg*leftMixB df dg
    (η+δ*γ+Q*γ^2)/A*(1+2/(Real.exp γ-1)) ≤
      6*v*(η/d) + 3*δ*Real.sqrt (2*D/d) + 3*Q*(D/v) := by
  dsimp only
  let d := min df dg
  let D := df+dg
  let γ := envelopeDecay v df dg
  let A := leftMixA df dg*leftMixB df dg
  have hd : 0 < d := lt_min hf hg
  have hD : 0 < D := add_pos hf hg
  have hγ' : 0 < γ := div_pos (Real.sqrt_pos.2 (mul_pos hf hg)) hv
  have hA : 0 < A := by rw [show A = _ from mixProduct df dg hf hg]; positivity
  have hscale : d/(2*v) ≤ A*γ ∧ A⁻¹ ≤ Real.sqrt (2*D/d) :=
    mix_product_decay_bounds v df dg hv hf hg
  have hscale' : γ/A = D/v := envelopeDecay_over_mixProduct v df dg hv hf hg
  have hgeo : 1+2/(Real.exp γ-1) ≤ 3/γ := by
    have hExp : γ ≤ Real.exp γ-1 := by linarith [Real.add_one_le_exp γ]
    have hdiv := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) hγ' hExp
    have hi : 1 ≤ 1/γ := (le_div_iff₀ hγ').mpr (by simpa only [one_mul] using hγ)
    rw [show 3/γ = 1/γ+2/γ by ring]
    exact add_le_add hi hdiv
  have hη' : η/(A*γ) ≤ 2*v*(η/d) := by
    calc
      _ ≤ η/(d/(2*v)) := div_le_div_of_nonneg_left hη (by positivity) hscale.1
      _ = _ := by field_simp <;> ring
  have hδ' : δ/A ≤ δ*Real.sqrt (2*D/d) := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hscale.2 hδ
  change (η+δ*γ+Q*γ^2)/A*(1+2/(Real.exp γ-1)) ≤ _
  calc
    _ ≤ (η+δ*γ+Q*γ^2)/A*(3/γ) := mul_le_mul_of_nonneg_left hgeo (by positivity)
    _ = 3*(η/(A*γ))+3*(δ/A)+3*Q*(γ/A) := by
      field_simp [hA.ne',hγ'.ne'] <;> ring
    _ ≤ _ := by
      rw [hscale']
      linarith only [hη',hδ']

/-- A single real energy between the two tuned standing waves is
excluded once the force stays away from zero and the manuscript's
accumulated column and row errors are small. -/
theorem standingPair_excludes_energy (α : ℝ) (t : Hoppings)
    (C k E Ef Eg : ℝ) (f g : ℤ → ℂ) (B M ρ δ τ η : ℝ)
    (hC : 0 < C) (hk₀ : 0 < k) (hkπ : k < Real.pi)
    (hB : 0 ≤ B) (hM : 0 ≤ M) (hρ : 0 ≤ ρ)
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hτ : 0 ≤ τ) (hη : 0 ≤ η)
    (hE : (Eg < E ∧ E < Ef) ∨ (Ef < E ∧ E < Eg))
    (hβ : ∀ j, ‖diagonalBond α t 0 j‖ ≤ B)
    (hβ' : ∀ j, ‖diagonalBond α t 0 j-(C : ℂ)‖ ≤ ρ)
    (hf : ∀ j, ‖f j‖ ≤ M) (hg : ∀ j, ‖g j‖ ≤ M)
    (hf₀ : ∀ j, ‖f j-freeStandingWave true k j‖ ≤ δ)
    (hg₀ : ∀ j, ‖g j-freeStandingWave false k j‖ ≤ δ)
    (hfη : ∀ j, ‖diagonalRowAction α t 0 f j-(Ef : ℂ)*f j‖ ≤ η)
    (hgη : ∀ j, ‖diagonalRowAction α t 0 g j-(Eg : ℂ)*g j‖ ≤ η)
    (hfτ : ∀ j, ‖rowSkew α t f j-(carrierVelocity C k : ℂ)*g j‖ ≤ τ)
    (hgτ : ∀ j, ‖rowSkew α t g j+(carrierVelocity C k : ℂ)*f j‖ ≤ τ)
    (hγ : envelopeDecay (carrierVelocity C k) |E-Ef| |E-Eg| ≤ 1)
    (hForce :
      4*B*(2*M)^2*((|E-Ef|+|E-Eg|)/carrierVelocity C k) +
        2*(ρ*(1+6*δ)+|C| *(6*δ)) ≤ carrierVelocity C k / 2)
    (hSchur :
      let v := carrierVelocity C k
      let d := min |E-Ef| |E-Eg|
      let D := |E-Ef|+|E-Eg|
      8*M/v*(6*v*(η/d) + 3*τ*Real.sqrt (2*D/d) + 3*(2*B*M)*(D/v)) < 1) :
    IsUnit (rowEnergyOperator α t E) := by
  let v := carrierVelocity C k
  have hv : 0 < v := carrierVelocity_pos C k hC hk₀ hkπ
  let df := |E-Ef|
  let dg := |E-Eg|
  let a := leftMixA df dg
  let b := leftMixB df dg
  let γ := envelopeDecay v df dg
  let ε := standingWaveSeparation Ef Eg
  let X := mixedLeft a b ε f g
  let Y := mixedRight a b ε f g
  have hdf : 0 < df := by
    apply abs_pos.mpr
    rcases hE with h|h <;> linarith only [h.1,h.2]
  have hdg : 0 < dg := by
    apply abs_pos.mpr
    rcases hE with h|h <;> linarith only [h.1,h.2]
  have hγ₀ : 0 < γ := div_pos (Real.sqrt_pos.2 (mul_pos hdf hdg)) hv
  have hε : |ε| = 1 := by dsimp [ε,standingWaveSeparation]; split_ifs <;> simp
  obtain ⟨ha,ha₁,hb,hb₁⟩ := mixWeights_bounds df dg hdf hdg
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
  have hγabs : |γ| ≤ 1 := (abs_of_nonneg hγ₀.le).symm ▸ hγ
  have hm := envelope_mixture_cancellation Ef Eg E v hv hE
  have hm₁ : (Ef-E)*a-γ*v*(ε*b)=0 := hm.1
  have hm₂ : γ*v*a+(Eg-E)*(ε*b)=0 := hm.2
  have hrX (j : ℤ) : ‖envelopeDefect α t E γ X j‖ ≤ R := by
    rw [show X = linearStandingMixture a (ε*b) f g from rfl]
    simpa only [R,abs_of_nonneg hγ₀.le] using
      envelopeDefect_mixture_norm α t E Ef Eg γ v a (ε*b) f g j B M η τ hB hM hη hτ hγabs
        hac hbc hβ hf hg (hfη j) (hgη j) (hfτ j) (hgτ j) hm₁ hm₂
  have hrY (j : ℤ) : ‖envelopeDefect α t E (-γ) Y j‖ ≤ R := by
    have hu : (Ef-E)*a-(-γ)*v*(-(ε*b))=0 := by linear_combination hm₁
    have hw : (-γ)*v*a+(Eg-E)*(-(ε*b))=0 := by linear_combination -hm₂
    rw [show Y = linearStandingMixture a (-(ε*b)) f g by
      funext i
      simp only [Y,mixedRight,linearStandingMixture,Complex.ofReal_neg,neg_mul,← sub_eq_add_neg]]
    simpa only [R,abs_neg,abs_of_nonneg hγ₀.le,neg_sq] using
      envelopeDefect_mixture_norm α t E Ef Eg (-γ) v a (-(ε*b)) f g j B M η τ hB hM hη hτ
        (by simpa only [abs_neg] using hγabs) hac (by simpa only [abs_neg] using hbc)
        hβ hf hg (hfη j) (hgη j) (hfτ j) (hgτ j) hu hw
  let w := a*b*v/2
  have hw : 0 < w := by dsimp [w]; positivity
  have hr : γ/(a*b) = (df+dg)/v := envelopeDecay_over_mixProduct v df dg hv hdf hdg
  have hγ' : γ = a*b*((df+dg)/v) := by
    have h := (div_eq_iff (mul_pos ha hb).ne').mp hr
    linarith only [h]
  have hW (p : ℤ) : w ≤ ‖spliceForce α t γ X Y p‖ := by
    have ht := spliceForce_leading_bound α t C k γ a b ε f g p B (2*M) ρ (6*δ)
      hB (by positivity) hρ (by positivity) hγabs ha.le hb.le hε (hβ p) (hβ' p)
      (standingWaveWronskian_error k f g δ hδ hδ₁ hf₀ hg₀ p) hX hY
    have ht' : ‖spliceForce α t γ X Y p - ((-(ε*v)*a*b : ℝ) : ℂ)‖ ≤ w := by
      refine ht.trans ?_
      rw [abs_of_nonneg hγ₀.le,hγ']
      calc
        _ = a*b*(4*B*(2*M)^2*((df+dg)/v) + 2*(ρ*(1+6*δ)+|C| *(6*δ))) := by ring
        _ ≤ a*b*(v/2) := mul_le_mul_of_nonneg_left hForce (by positivity)
        _ = w := by dsimp [w]; ring
    have hu := norm_sub_le (spliceForce α t γ X Y p)
      (spliceForce α t γ X Y p - ((-(ε*v)*a*b : ℝ) : ℂ))
    rw [sub_sub_cancel,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_mul,abs_neg,abs_mul,
      hε,one_mul,abs_of_nonneg hv.le,abs_of_nonneg ha.le,abs_of_nonneg hb.le] at hu
    dsimp [w] at *
    linarith only [hu,ht']
  apply approximateGreen_corrected_inverse α t E γ X Y hγ₀ (2*M*(2*M)/w) (R*(2*M)/w)
    (by positivity) (by positivity)
    (approximateGreen_exp_bound α t γ X Y (2*M) w (by positivity) hw hX hY hW)
    (rowGreenDefect_exp_bound α t E γ X Y R (2*M) w hR (by positivity) hw hX hY hrX hrY hW)
  have hscale := schur_error_three_scales v df dg η τ (2*B*M) hv hdf hdg hη hτ (by positivity) hγ
  change (η+τ*γ+2*B*M*γ^2)/(a*b)*(1+2/(Real.exp γ-1)) ≤ _ at hscale
  calc
    _ = (8*M/v)*((η+τ*γ+2*B*M*γ^2)/(a*b)*(1+2/(Real.exp γ-1))) := by dsimp [R,w]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hscale (by positivity)
    _ < _ := hSchur

#print axioms schur_error_three_scales
#print axioms standingPair_excludes_energy

/-- A boundary layer of order η+s²D makes both singular parts of
the row/column error small; small separation controls the third. -/
theorem schur_three_scales_small (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    ∃ K : ℝ, 0 < K ∧ ∀ (s η D d : ℝ), 0 ≤ η → 0 ≤ D → c*D ≤ 1/4 →
      K*(η+|s|^2*D) < d → a*(η/d)+b*|s| *Real.sqrt (D/d)+c*D < 1 := by
  let K := 1+4*a+16*b^2
  have hK : 0 < K := by dsimp [K]; positivity
  have hKa : 4*a ≤ K := by dsimp [K]; nlinarith
  have hKb : 16*b^2 ≤ K := by dsimp [K]; linarith
  refine ⟨K,hK,?_⟩
  intro s η D d hη hD hsmall hd
  have hd₀ : 0 < d := lt_of_le_of_lt (by positivity) hd
  have h₁ : a*(η/d) ≤ 1/4 := by
    have hh : 4*a*η ≤ d := calc
      _ ≤ K*η := mul_le_mul_of_nonneg_right hKa hη
      _ ≤ K*(η+|s|^2*D) := mul_le_mul_of_nonneg_left (by linarith only [sq_nonneg |s|,mul_nonneg (sq_nonneg |s|) hD]) hK.le
      _ ≤ d := hd.le
    rw [← mul_div_assoc,div_le_iff₀ hd₀]
    linarith only [hh]
  have h₂ : b*|s| *Real.sqrt (D/d) ≤ 1/4 := by
    have hh : 16*b^2*(|s|^2*D) ≤ d := calc
      _ ≤ K*(|s|^2*D) := mul_le_mul_of_nonneg_right hKb (by positivity)
      _ ≤ K*(η+|s|^2*D) := mul_le_mul_of_nonneg_left (by linarith only [hη]) hK.le
      _ ≤ d := hd.le
    have hs : (b*|s| *Real.sqrt (D/d))^2 ≤ (1/4:ℝ)^2 := by
      rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),← mul_div_assoc,div_le_iff₀ hd₀]
      linarith only [hh]
    exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by norm_num) hs
  linarith only [h₁,h₂,hsmall]

#print axioms schur_three_scales_small

open Filter Topology

private theorem strict_between_abs_sum (Ef Eg E : ℝ)
    (h : min Ef Eg < E ∧ E < max Ef Eg) :
    ((Eg < E ∧ E < Ef) ∨ (Ef < E ∧ E < Eg)) ∧ |E-Ef|+|E-Eg| = |Ef-Eg| := by
  rcases le_total Ef Eg with h₀|h₀
  · rw [min_eq_left h₀,max_eq_right h₀] at h
    exact ⟨Or.inr h, by
      rw [abs_of_pos (sub_pos.mpr h.1),abs_of_neg (sub_neg.mpr h.2),
        abs_of_nonpos (sub_nonpos.mpr h₀)]
      ring⟩
  · rw [min_eq_right h₀,max_eq_left h₀] at h
    exact ⟨Or.inl h, by
      rw [abs_of_neg (sub_neg.mpr h.2),abs_of_pos (sub_pos.mpr h.1),
        abs_of_nonneg (sub_nonneg.mpr h₀)]
      ring⟩

/-- Uniform exclusion inside the tuned separation, at a distance
O(|s|^(h+2)+s²|Ef-Eg|) from either tuned energy. -/
theorem labelled_exclusion_between_tuned (α : ℝ) (hα : Irrational α) (n m : ℤ)
    (hh : 0 < m.natAbs) (C D x y : ℝ) (hC : 0 < C)
    (hN₀ : 0 < (n : ℝ)+(m : ℝ)*α) (hN₁ : (n : ℝ)+(m : ℝ)*α < 1)
    (Ef Eg : ℝ → ℝ)
    (hf₀ : Ef 0 = rowFreeEnergy (Real.pi*α) (1-n) m.natAbs C 0)
    (hg₀ : Eg 0 = rowFreeEnergy (Real.pi*α) (1-n) m.natAbs C 0)
    (hf : ContinuousAt Ef 0) (hg : ContinuousAt Eg 0)
    (hfEq : ∀ᶠ s in 𝓝 (0:ℝ), standingWaveEquation (Real.pi*α) (1-n) m.natAbs C D x y 1 (s,Ef s) = 0)
    (hgEq : ∀ᶠ s in 𝓝 (0:ℝ), standingWaveEquation (Real.pi*α) (1-n) m.natAbs C D x y (-1) (s,Eg s) = 0) :
    ∃ Q : ℝ, 0 < Q ∧ ∀ᶠ s in 𝓝 (0:ℝ), ∀ E : ℝ,
      min (Ef s) (Eg s) < E → E < max (Ef s) (Eg s) →
      Q*(|s|^(m.natAbs+2)+|s|^2*|Ef s-Eg s|) < min |E-Ef s| |E-Eg s| →
      E ∉ spectrum ℝ (diagonalJacobiOperator α (restoringHops C D x y s) 0) := by
  let h := m.natAbs
  let k := labelledPositiveMomentum α n m
  let v := carrierVelocity C k
  let w := Real.pi*α
  let f (s : ℝ) (j : ℤ) := labelledTrialScale true m *
    guardedStandingWave w (1-n) h C D x y (Ef s) s (trialWavePair true) j
  let g (s : ℝ) (j : ℤ) := labelledTrialScale false m *
    guardedStandingWave w (1-n) h C D x y (Eg s) s (trialWavePair false) j
  let H (s : ℝ) := |Ef s-Eg s|
  have hvk := labelledPositiveMomentum_mem α n m hN₀ hN₁
  have hv : 0 < v := carrierVelocity_pos C k hC hvk.1 hvk.2
  obtain ⟨_,Kf,Lf,hKf,hLf,hF⟩ := labelled_standing_wave_trial α hα n m hh C D x y hC.ne' true Ef hf₀ hf hfEq
  obtain ⟨_,Kg,Lg,hKg,hLg,hG⟩ := labelled_standing_wave_trial α hα n m hh C D x y hC.ne' false Eg hg₀ hg hgEq
  let K := max Kf Kg
  let L := max Lf Lg
  have hK : 0 ≤ K := hKf.trans (le_max_left _ _)
  have hL : 0 ≤ L := hLf.trans (le_max_left _ _)
  let U := |x|+|D|
  let B := |C|+U
  let M := 1+K
  let T := 2*B*K+2*U+v*K
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hH : ContinuousAt H (0:ℝ) := continuous_abs.continuousAt.comp (hf.sub hg)
  have hH₀ : H 0 = 0 := by dsimp [H]; rw [hf₀,hg₀,sub_self,abs_zero]
  let a := 8*M/v*(6*v)
  let b := 8*M/v*(3*T*Real.sqrt 2)
  let c := 8*M/v*(3*(2*B*M)/v)
  obtain ⟨Q,hQ,hQ'⟩ := schur_three_scales_small a b c
    (by dsimp [a]; positivity) (by dsimp [b]; positivity) (by dsimp [c]; positivity)
  let P := max L 1
  have hP : 0 < P := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨Q*P,mul_pos hQ hP,?_⟩
  have hsδ : ∀ᶠ s : ℝ in 𝓝 0, K*|s| ≤ 1 := by
    have hc : ContinuousAt (fun s : ℝ => K*|s|) 0 := by fun_prop
    apply hc.eventually (p := fun t : ℝ => t ≤ 1)
    simp only [abs_zero,mul_zero]
    exact mem_of_superset (Iio_mem_nhds (by norm_num : (0:ℝ) < 1)) (fun t ht => (show t < 1 from ht).le)
  have hHsmall : ∀ᶠ s in 𝓝 (0:ℝ), H s ≤ 2*v ∧ c*H s ≤ 1/4 := by
    have hcH := (show ContinuousAt (fun _ : ℝ => c) 0 from continuousAt_const).mul hH
    have hH' := hH.eventually (p := fun z : ℝ => z < 2*v)
      (Iio_mem_nhds (by rw [hH₀]; positivity))
    have hcH' := hcH.eventually (p := fun z : ℝ => z < 1/4)
      (Iio_mem_nhds (by change c*H 0 < 1/4; rw [hH₀,mul_zero]; norm_num))
    filter_upwards [hH',hcH'] with s hs hc
    exact ⟨hs.le,hc.le⟩
  let forceBound (s : ℝ) := 4*B*(2*M)^2*(H s/v) + 2*((U*|s|)*(1+6*(K*|s|))+|C| *(6*(K*|s|)))
  have hFc : ContinuousAt forceBound 0 := by unfold forceBound; fun_prop
  have hFsmall : ∀ᶠ s : ℝ in 𝓝 0, forceBound s ≤ v/2 := by
    have he : forceBound 0 = 0 := by simp [forceBound,hH₀]
    filter_upwards [hFc.eventually (p := fun z : ℝ => z < v/2) (Iio_mem_nhds (by rw [he]; positivity))] with s hs
    exact hs.le
  filter_upwards [hF,hG,abs_eventually_le_one,hsδ,hHsmall,hFsmall]
    with s hfs hgs hs hδ hHs hForce
  intro E hlow hhigh hdist
  obtain ⟨hE,hD⟩ := strict_between_abs_sum (Ef s) (Eg s) E ⟨hlow,hhigh⟩
  change |E-Ef s|+|E-Eg s| = H s at hD
  let t := restoringHops C D x y s
  let η := L*|s|^(h+2)
  let τ := T*|s|
  have hfc (j : ℤ) : ‖f s j-freeStandingWave true k j‖ ≤ K*|s| :=
    ((hfs j).1).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
  have hgc (j : ℤ) : ‖g s j-freeStandingWave false k j‖ ≤ K*|s| :=
    ((hgs j).1).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
  have hnorm (even : Bool) (u : ℤ → ℂ) (hu : ∀ j, ‖u j-freeStandingWave even k j‖ ≤ K*|s|) (j : ℤ) :
      ‖u j‖ ≤ M :=
    norm_le_one_add_of_freeStandingWave_close (even := even) (k := k) (j := j)
      ((hu j).trans (mul_le_of_le_one_right hK hs))
  have hβ' (j : ℤ) : ‖diagonalBond α t 0 j-(C : ℂ)‖ ≤ U*|s| :=
    diagonalBond_restoring_sub_bound α C D x y s j hs
  have hβ (j : ℤ) : ‖diagonalBond α t 0 j‖ ≤ B :=
    diagonalBond_restoring_norm_le α C D x y s j hs
  have hfτ (j : ℤ) : ‖rowSkew α t (f s) j-(v : ℂ)*g s j‖ ≤ τ := by
    simpa [t, τ, T, B, U, v, trialParity] using
      rowSkew_partner_comparison α C D x y s k K true (f s) (g s) hs hK hv.le hfc hgc j
  have hgτ (j : ℤ) : ‖rowSkew α t (g s) j+(v : ℂ)*f s j‖ ≤ τ := by
    simpa [t, τ, T, B, U, v, trialParity, sub_eq_add_neg] using
      rowSkew_partner_comparison α C D x y s k K false (g s) (f s) hs hK hv.le hgc hfc j
  have hγ : envelopeDecay v |E-Ef s| |E-Eg s| ≤ 1 := by
    have hd₁ : 0 < |E-Ef s| := abs_pos.mpr (by rcases hE with h|h <;> linarith only [h.1,h.2])
    have hd₂ : 0 < |E-Eg s| := abs_pos.mpr (by rcases hE with h|h <;> linarith only [h.1,h.2])
    apply (envelopeDecay_le_separation v _ _ hv hd₁ hd₂).trans
    rw [hD,div_le_one₀ (by positivity : 0 < 2*v)]
    exact hHs.1
  have hd' : Q*(η+|s|^2*H s) < min |E-Ef s| |E-Eg s| := by
    apply lt_of_le_of_lt _ hdist
    calc
      _ ≤ Q*(P*|s|^(h+2)+P*(|s|^2*H s)) := by
        apply mul_le_mul_of_nonneg_left _ hQ.le
        apply add_le_add
        · exact mul_le_mul_of_nonneg_right (le_max_left L 1) (by positivity)
        · exact le_mul_of_one_le_left (by positivity) (le_max_right L 1)
      _ = _ := by dsimp [H]; ring
  have hErr := hQ' s η (H s) (min |E-Ef s| |E-Eg s|) (by dsimp [η]; positivity)
    (abs_nonneg _) hHs.2 hd'
  apply spectrum.notMem_iff.mpr
  change IsUnit (rowEnergyOperator α t E)
  apply standingPair_excludes_energy α t C k E (Ef s) (Eg s) (f s) (g s)
    B M (U*|s|) (K*|s|) τ η hC hvk.1 hvk.2 hB hM (by positivity) (by positivity) hδ
    (by dsimp [τ]; positivity) (by dsimp [η]; positivity) hE hβ hβ'
    (hnorm true (f s) hfc) (hnorm false (g s) hgc) hfc hgc
    (fun j => (hfs j).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
    (fun j => (hgs j).2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
    hfτ hgτ hγ
  · rw [hD]
    exact hForce
  · dsimp only
    rw [hD,show 2*H s/min |E-Ef s| |E-Eg s| = 2*(H s/min |E-Ef s| |E-Eg s|) by ring,
      Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    convert hErr using 1 <;> dsimp [a,b,c,τ] <;> ring

#print axioms labelled_exclusion_between_tuned

end ExtendedHarper
