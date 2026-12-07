import ExtendedHarper.WeakGapCarrierLift
import ExtendedHarper.ResponseUniformGrowth

/-! The finite inverse is frozen at the common real offset and the decaying multipliers
are applied afterwards. Moving only the eliminated harmonics changes the demodulated
stencil by `O(|s| * |T-t|)`, since each guard entry has an exit-bond factor. -/

noncomputable section
namespace ExtendedHarper
open Filter Topology Set
open scoped ComplexConjugate
set_option maxHeartbeats 2000000

private theorem offset_norm (t μ v : ℝ) (Y : ℂ) (σ : Bool)
    (hμ : 0 ≤ μ) (hv : 0 < v) :
    ‖responseOffset t μ v Y σ-(t : ℂ)‖ = μ*‖Y‖/v := by
  have hEq : ‖Complex.I*(μ : ℂ)*Y/(v : ℂ)‖ = μ*‖Y‖/v := by
    rw [norm_div,norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,
      Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hμ,abs_of_pos hv]
  cases σ
  · rw [show responseOffset t μ v Y false-(t : ℂ) =
        -(Complex.I*(μ : ℂ)*Y/(v : ℂ)) by dsimp [responseOffset]; ring, norm_neg,hEq]
  · rw [show responseOffset t μ v Y true-(t : ℂ) =
        Complex.I*(μ : ℂ)*Y/(v : ℂ) by unfold responseOffset; simp, hEq]

private theorem carrier_bounds (T : ℂ) (hT : ‖T‖ ≤ 1) :
    ‖complexCarrier T 1‖ ≤ Real.exp 1 ∧
    ‖(complexCarrier T 1)⁻¹‖ ≤ Real.exp 1 := by
  have h := (Complex.abs_im_le_norm T).trans hT
  rw [abs_le] at h
  constructor
  · rw [complexCarrier_norm]
    apply Real.exp_le_exp.mpr
    simpa using (neg_le.mpr h.1)
  · rw [norm_inv,complexCarrier_norm,← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    simpa using h.2

private theorem bond_bound (α C s φ : ℝ) (u v : ℂ) (j : ℤ)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (hC : 0 < C) :
    ‖bondAt α C s φ u v j‖ ≤ C+‖u‖*‖v‖/C+‖u‖+‖v‖ := by
  apply (bondAt_norm_le α C s φ u v j).trans
  have h := norm_add_le (C : ℂ) ((s : ℂ)^2*u*conj v/(C : ℂ))
  simp only [norm_div,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg hs,abs_of_pos hC,Complex.norm_conj] at h
  have hs2 : s^2 ≤ 1 := by nlinarith [mul_nonneg hs (sub_nonneg.mpr hs')]
  have hprod : s^2*‖u‖*‖v‖/C ≤ ‖u‖*‖v‖/C :=
    div_le_div_of_nonneg_right (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hs2 (norm_nonneg u)) (norm_nonneg v)) hC.le
  have hu := mul_le_of_le_one_left (norm_nonneg u) hs'
  have hv := mul_le_of_le_one_left (norm_nonneg v) hs'
  rw [abs_of_nonneg hs]
  change ‖(C : ℂ)+(s : ℂ)^2*u*conj v/(C : ℂ)‖+s*‖u‖+s*‖v‖ ≤ _
  linarith only [h,hprod,hu,hv]

private theorem demodulated_stencil_diff
    (β : ℤ → ℂ) (V : ℤ → ℝ) (E T : ℂ) (W W' : ℤ → ℂ) (j : ℤ)
    (M B A D : ℝ) (hM : 0 ≤ M) (hB : 0 ≤ B) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hE : ‖E-(V j : ℂ)‖ ≤ M)
    (hb : ‖β (j-1)‖ ≤ B) (hb' : ‖β j‖ ≤ B)
    (ha : ‖complexCarrier T 1‖ ≤ A) (ha' : ‖(complexCarrier T 1)⁻¹‖ ≤ A)
    (hdelta : ∀ l, ‖W l / complexCarrier T l-W' l / complexCarrier T l‖ ≤ D) :
    ‖waveDefect β (fun l => (V l : ℂ)) E W j / complexCarrier T j -
      waveDefect β (fun l => (V l : ℂ)) E W' j / complexCarrier T j‖ ≤ (M+2*B*A)*D := by
  let a := complexCarrier T 1
  let U (l : ℤ) := W l / complexCarrier T l
  let U' (l : ℤ) := W' l / complexCarrier T l
  rw [response_demodulated_stencil β V E T W j,
      response_demodulated_stencil β V E T W' j]
  change ‖_‖ ≤ _
  have hEq : ((E-(V j : ℂ))*U j - conj (β (j-1))*(a⁻¹*U (j-1)) - β j*a*U (j+1)) -
      ((E-(V j : ℂ))*U' j - conj (β (j-1))*(a⁻¹*U' (j-1)) - β j*a*U' (j+1)) =
      (E-(V j : ℂ))*(U j-U' j) - conj (β (j-1))*a⁻¹*(U (j-1)-U' (j-1)) -
      β j*a*(U (j+1)-U' (j+1)) := by ring
  rw [hEq]
  apply (norm_sub_le _ _).trans
  apply ((add_le_add_left (norm_sub_le _ _) _)).trans
  simp only [norm_mul,Complex.norm_conj]
  have hp := mul_le_mul hE (hdelta j) (norm_nonneg _) hM
  have hm := mul_le_mul (mul_le_mul hb ha' (norm_nonneg _) hB) (hdelta (j-1))
    (norm_nonneg _) (mul_nonneg hB hA)
  have hq := mul_le_mul (mul_le_mul hb' ha (norm_nonneg _) hB) (hdelta (j+1))
    (norm_nonneg _) (mul_nonneg hB hA)
  apply (add_le_add (add_le_add hp hm) hq).trans_eq
  ring

/-- Reconstruct at the common offset, then attach the envelope. The
reconstruction shift changes only the guard amplitudes, each containing
a factor of the strength. The sharp omitted-force and decay orders survive. -/
theorem common_waves_sharp_of_graph (α : ℝ) (hα : Irrational α)
    (n m : ℤ) (hh : 0 < m.natAbs) (C D x y : ℝ) (hC : 0 < C)
    (u v : ℂ) (hxu : u+v = (x : ℂ)) (hpu : u*v = ((C*D : ℝ) : ℂ))
    (hN₀ : 0 < (n : ℝ)+(m : ℝ)*α) (hN₁ : (n : ℝ)+(m : ℝ)*α < 1)
    (hA : leadingAmplitude α n m C D x y ≠ 0)
    (e t : ℝ → ℝ)
    (he : e 0 = rowFreeEnergy (Real.pi*α) (1-n) m.natAbs C 0) (ht : t 0 = 0)
    (heA : AnalyticAt ℝ e 0) (htA : AnalyticAt ℝ t 0)
    (htuned : ∀ᶠ s in 𝓝 0,
      let B := effectivePair α C y s (t s) (1-n) m.natAbs u v (e s)
      B 0 0 = (e s : ℂ) ∧ B 1 1 = (e s : ℂ))
    (U : ℝ) (hU : 1 ≤ U) :
    SharpWaveEstimates α C D x y n m u v e t U true := by
  unfold SharpWaveEstimates
  intro h R w k vel A ε
  let E₀ := rowFreeEnergy w R h C 0
  let μ (s : ℝ) := |A| *s^h
  have hμContinuous : Continuous (fun s : ℝ => μ s*U) := by dsimp [μ]; fun_prop
  have hμ0 : μ 0*U = 0 := by dsimp [μ]; rw [zero_pow hh.ne',mul_zero,zero_mul]
  have hμT : Tendsto (fun s : ℝ => μ s*U) (𝓝 0) (𝓝 0) := by
    simpa only [hμ0] using (hμContinuous.continuousAt (x := (0 : ℝ))).tendsto
  have hT : Tendsto t (𝓝 0) (𝓝 0) := by
    simpa only [ht] using htA.continuousAt.tendsto
  have hE : Tendsto e (𝓝 0) (𝓝 E₀) := by
    simpa only [E₀,he] using heA.continuousAt.tendsto
  have hvel := (responseActual_order_speed α C n m hC hh hN₀ hN₁).1
  obtain ⟨P,K,hP,hK,hw⟩ :=
    actual_waves_sharp_of_graph α hα n m hh C D x y hC u v hxu hpu
      hN₀ hN₁ hA e t he ht heA htA htuned U hU
  obtain ⟨Kg,hKg,hg⟩ := guard_chart_factored_common_offsets α hα C y vel |A|
    hC.ne' hvel (abs_nonneg _) R h hh u v e t hE hT U hU
  let L := (Fintype.card (HarmonicInterior h) : ℝ)*Kg*(2*U)
  let M := |E₀|+2+2*|y|
  let B := C+‖u‖*‖v‖/C+‖u‖+‖v‖
  let Q := M+2*B*Real.exp 1
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hε : ‖(ε : ℂ)‖ = 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    simp [ε,abs_div,show A ≠ 0 from hA]
  have hspos : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s := self_mem_nhdsWithin
  have hsmall : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ≤ 1 :=
    (eventually_le_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  have hμb := (hμT.eventually (eventually_le_nhds (lt_min zero_lt_one (half_pos hvel)))).filter_mono
    (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have htb := ((hT.abs).eventually (eventually_le_nhds (by norm_num : |(0 : ℝ)| < 1/2))).filter_mono
    (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have heb : ∀ᶠ s in 𝓝[>] (0 : ℝ), |e s-E₀| ≤ 1 := by
    have hh := (hE.sub_const E₀).abs
    simp only [sub_self,abs_zero] at hh
    exact (hh.eventually (eventually_le_nhds zero_lt_one)).filter_mono nhdsWithin_le_nhds
  refine ⟨P+L,K+Q*L,by positivity,by positivity,?_⟩
  filter_upwards [hspos,hsmall,hμb,htb,heb,hw,hg] with s hs hs₁ hsμ hst hse hsW hsG
  obtain ⟨iPlus,iMinus,hdis,hord,hW⟩ := hsW
  refine ⟨iPlus,iMinus,hdis,hord,?_⟩
  intro X Y φ σ hX hY hXY
  let T := responseOffset (t s) (μ s) vel Y σ
  let E := (e s : ℂ)+(μ s : ℂ)*X
  let r := responseRatio X Y (ε : ℂ) σ
  let f (T : ℂ) := responseLiftCoefficients w C s y φ R h u v T E r iPlus iMinus
  let W (j : ℤ) := harmonicWave w R h T j (f (t s : ℂ))
  let W' (j : ℤ) := harmonicWave w R h T j (f T)
  let β := bondAt α C s φ u v
  let V (j : ℤ) := eastwardSiteEnergy α (restoringHops C D x y s) (φ : AddCircle PhasePeriod) j
  let ξ := ‖T-(t s : ℂ)‖
  have hμn : 0 ≤ μ s := by dsimp [μ]; positivity
  have hξ : ξ ≤ 1/2 := by
    dsimp only [ξ,T]
    rw [offset_norm _ _ _ _ _ hμn hvel, div_le_iff₀ hvel]
    exact (mul_le_mul_of_nonneg_left hY hμn).trans ((hsμ.trans (min_le_right _ _)).trans_eq (by ring))
  have hT₁ : ‖T‖ ≤ 1 := calc
    _ ≤ ξ+|t s| := by
      simpa only [ξ,sub_add_cancel,Complex.norm_real,Real.norm_eq_abs] using norm_add_le (T-(t s : ℂ)) (t s : ℂ)
    _ ≤ _ := by linarith only [hξ,hst]
  have hE₁ : ‖E‖ ≤ |E₀|+2 := by
    have he := norm_add_le (e s-E₀) E₀
    simp only [sub_add_cancel,Real.norm_eq_abs] at he
    have hsum := norm_add_le (e s : ℂ) ((μ s : ℂ)*X)
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hμn] at hsum
    have hx := (mul_le_mul_of_nonneg_left hX hμn).trans (hsμ.trans (min_le_left _ _))
    dsimp only [E]
    linarith only [he,hse,hsum,hx]
  have hV (j : ℤ) : ‖(V j : ℂ)‖ ≤ 2*|y| := by
    apply (eastwardSiteEnergy_norm_le α (restoringHops C D x y s) _ j).trans
    change 2*|s*y| ≤ 2*|y|
    rw [abs_mul,abs_of_pos hs]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg y) hs₁) (by norm_num)
  have hr : ‖r‖ ≤ 2*U := by
    cases σ
    · simpa only [r,responseRatio,norm_mul,hε,one_mul,Complex.norm_I] using
        (norm_sub_le X (Complex.I*Y)).trans (by rw [norm_mul,Complex.norm_I,one_mul]; linarith only [hX,hY])
    · simpa only [r,responseRatio,norm_mul,hε,one_mul,Complex.norm_I] using
        (norm_add_le X (Complex.I*Y)).trans (by rw [norm_mul,Complex.norm_I,one_mul]; linarith only [hX,hY])
  have hf (i : Fin 2) : ‖responsePair iPlus r i‖ ≤ 2*U := by
    by_cases hi : i = iPlus
    · simp [responsePair,hi]; linarith only [hU]
    · simpa [responsePair,hi] using hr
  have hdiff (j : ℤ) : ‖W j / complexCarrier T j-W' j / complexCarrier T j‖ ≤ L*s*ξ := by
    have hG := hsG X Y σ hX hY (responsePair iPlus r) (2*U) (by positivity) hf
    have hd := demodulated_offset_difference w C s y φ R h u v (t s : ℂ) T E r iPlus iMinus j
      (Kg*(2*U)*|s| *ξ) hG
    change ‖W' j / complexCarrier T j -
      harmonicWave w R h (t s : ℂ) j (f (t s : ℂ)) / complexCarrier (t s : ℂ) j‖ ≤ _ at hd
    rw [demodulated_carrier_independent w R h T (t s : ℂ) (f (t s : ℂ)) j,
      norm_sub_rev] at hd
    simpa only [L,abs_of_pos hs,mul_assoc] using hd
  obtain ⟨ha,ha'⟩ := carrier_bounds T hT₁
  dsimp only
  intro j
  have hWj := hW X Y φ σ hX hY hXY j
  change ‖W' j / complexCarrier T j - _‖ ≤ P*s ∧
    ‖waveDefect β (fun l => (V l : ℂ)) E W' j / complexCarrier T j‖ ≤
      K*(s^(h+2)+s*ξ+ξ^2) at hWj
  constructor
  · change ‖W j / complexCarrier T j - _‖ ≤ _
    have hξ₁ : ξ ≤ 1 := hξ.trans (by norm_num)
    calc
      _ ≤ ‖W j / complexCarrier T j-W' j / complexCarrier T j‖+
          ‖W' j / complexCarrier T j - _‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ L*s*ξ+P*s := add_le_add (hdiff j) hWj.1
      _ ≤ _ := by nlinarith only [mul_le_of_le_one_right (mul_nonneg hL hs.le) hξ₁]
  · change ‖waveDefect β (fun l => (V l : ℂ)) E W j / complexCarrier T j‖ ≤ _
    have hD := demodulated_stencil_diff β V E T W W' j M B (Real.exp 1) (L*s*ξ)
      hM hB (by positivity) (by positivity)
      ((norm_sub_le _ _).trans (by dsimp [M]; linarith only [hE₁,hV j]))
      (bond_bound α C s φ u v (j-1) hs.le hs₁ hC)
      (bond_bound α C s φ u v j hs.le hs₁ hC) ha ha' hdiff
    let f₁ := waveDefect β (fun l => (V l : ℂ)) E W j / complexCarrier T j
    let f₂ := waveDefect β (fun l => (V l : ℂ)) E W' j / complexCarrier T j
    have hnorm : ‖f₁‖ ≤ ‖f₁-f₂‖+‖f₂‖ := by
      simpa only [sub_add_cancel] using norm_add_le (f₁-f₂) f₂
    apply (hnorm.trans (add_le_add hD hWj.2)).trans
    change Q*(L*s*ξ)+K*(s^(h+2)+s*ξ+ξ^2) ≤ (K+Q*L)*(s^(h+2)+s*ξ+ξ^2)
    nlinarith only [mul_nonneg (mul_nonneg hQ hL) (pow_nonneg hs.le (h+2)),
      mul_nonneg (mul_nonneg hQ hL) (sq_nonneg ξ)]

/-- On bounded scaled energy sets the sharp common-offset bounds yield
the uniform fixed-interior stencil estimate. -/
theorem common_waves_uniform_of_graph (α : ℝ) (hα : Irrational α)
    (n m : ℤ) (hh : 0 < m.natAbs) (C D x y : ℝ) (hC : 0 < C)
    (u v : ℂ) (hxu : u+v = (x : ℂ)) (hpu : u*v = ((C*D : ℝ) : ℂ))
    (hN₀ : 0 < (n : ℝ)+(m : ℝ)*α) (hN₁ : (n : ℝ)+(m : ℝ)*α < 1)
    (hA : leadingAmplitude α n m C D x y ≠ 0)
    (e t : ℝ → ℝ)
    (he : e 0 = rowFreeEnergy (Real.pi*α) (1-n) m.natAbs C 0) (ht : t 0 = 0)
    (heA : AnalyticAt ℝ e 0) (htA : AnalyticAt ℝ t 0)
    (htuned : ∀ᶠ s in 𝓝 0,
      let B := effectivePair α C y s (t s) (1-n) m.natAbs u v (e s)
      B 0 0 = (e s : ℂ) ∧ B 1 1 = (e s : ℂ))
    (U : ℝ) (hU : 1 ≤ U) :
    ResponseUniformWaveEstimates α C D x y n m u v e t U true := by
  unfold ResponseUniformWaveEstimates
  intro h R w k vel A ε
  obtain ⟨P,K,hP,hK,hw⟩ :=
    common_waves_sharp_of_graph α hα n m hh C D x y hC u v hxu hpu
      hN₀ hN₁ hA e t he ht heA htA htuned U hU
  have hvel := (responseActual_order_speed α C n m hC hh hN₀ hN₁).1
  let J := |A| *U/vel
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hsmall : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ≤ 1 :=
    (eventually_le_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s := self_mem_nhdsWithin
  refine ⟨P,K*(1+J+J^2),hP,by positivity,?_⟩
  filter_upwards [hw,hsmall,hpos] with s hs hs₁ hs₀
  obtain ⟨ip,im,hd,ho,hs⟩ := hs
  refine ⟨ip,im,hd,ho,?_⟩
  intro X Y φ σ hX hY hXY
  dsimp only
  intro j
  let μ := |A| *s^h
  let ξ := ‖responseOffset (t s) μ vel Y σ-(t s : ℂ)‖
  have hξh : ξ ≤ J*s^h := calc
    _ = μ*‖Y‖/vel := offset_norm _ _ _ _ _ (by dsimp [μ]; positivity) hvel
    _ ≤ μ*U/vel := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hY (by dsimp [μ]; positivity)) hvel.le
    _ = _ := by dsimp [μ,J]; ring
  have hsh : s^h ≤ s := by
    simpa only [pow_one] using pow_le_pow_of_le_one hs₀.le hs₁ (show 1 ≤ h by omega)
  have hξs : ξ ≤ J*s := hξh.trans (mul_le_mul_of_nonneg_left hsh hJ)
  have hx1 : s*ξ ≤ J*s^(h+1) := calc
    _ ≤ s*(J*s^h) := mul_le_mul_of_nonneg_left hξh hs₀.le
    _ = _ := by rw [pow_succ]; ring
  have hx2 : ξ^2 ≤ J^2*s^(h+1) := calc
    _ ≤ (J*s^h)*(J*s) := by
      rw [pow_two]
      exact mul_le_mul hξh hξs (norm_nonneg _) (by positivity)
    _ = _ := by rw [pow_succ]; ring
  have hp : s^(h+2) ≤ s^(h+1) := pow_le_pow_of_le_one hs₀.le hs₁ (by omega)
  have hwave := hs X Y φ σ hX hY hXY j
  refine ⟨hwave.1,hwave.2.trans ?_⟩
  change K*(s^(h+2)+s*ξ+ξ^2) ≤ K*(1+J+J^2)*s^(h+1)
  apply (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hp hx1) hx2) hK).trans_eq
  ring

end ExtendedHarper
