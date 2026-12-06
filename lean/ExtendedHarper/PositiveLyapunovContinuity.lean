import ExtendedHarper.AvalanchePositiveApproximation
import ExtendedHarper.AvalancheScaleSeed

/-! Positive Lyapunov continuity at irrational frequency, following the
finite-scale approximation and the open seed conditions. -/

noncomputable section
namespace ExtendedHarper
open MeasureTheory Filter Topology Set GenContFract
open scoped Matrix Matrix.Norms.L2Operator
local notation "𝕋" => AddCircle PhasePeriod
local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)
set_option maxHeartbeats 1600000

theorem positive_normalized_continuousAt (A : (ℝ × ℂ) → JacobiCocycle)
    {Q : Set (ℝ × ℂ)} {p : ℝ × ℂ} (hQ : Q ∈ 𝓝 p) (hirr : Irrational p.1)
    {K H c : ℝ} (hK : 2 ≤ K) (hH : 8 ≤ H) (hc : 0 < c)
    (hA : Continuous (Function.uncurry A))
    (hD : ∀ z θ, (A z θ).det ≠ 0)
    (hP : ∀ z i j, PhasePolynomial 2 (fun θ => A z θ i j))
    (hB : Continuous (Function.uncurry (fun z => avalancheNormalize ∘ A z)))
    (hbound : ∀ z ∈ Q, ∀ θ, ‖avalancheNormalize (A z θ)‖ ≤ K)
    (hdev : ∀ z ∈ Q, ∀ {κ : ℝ}, 0 < κ → κ ≤ 1 →
      ∀ {q N : ℕ}, H ≤ (q : ℝ)*κ^2 → H*(q : ℝ) ≤ (N : ℝ)*κ^2 →
      ∀ {a : ℤ}, Int.gcd (q : ℤ) a = 1 → |z.1-(a : ℝ)/(q : ℝ)| < (q : ℝ)⁻¹^2 →
      (μ₀).real (badGrowth (avalancheNormalize ∘ A z) (longitudinalRotation z.1 1) N κ) ≤
        Real.exp (-c*κ*(q : ℝ)))
    (hpos : 0 < cocycleLyapunov (avalancheNormalize ∘ A p) (longitudinalRotation p.1 1)) :
    ContinuousAt (fun z => cocycleLyapunov (avalancheNormalize ∘ A z) (longitudinalRotation z.1 1)) p := by
  let B (z : ℝ × ℂ) := avalancheNormalize ∘ A z
  let ω (z : ℝ × ℂ) := longitudinalRotation z.1 1
  let F (z : ℝ × ℂ) := cocycleLyapunov (B z) (ω z)
  let L (z : ℝ × ℂ) := finiteGrowth (B z) (ω z)
  let l := F p
  have hl : 0 < l := hpos
  have hQp : p ∈ Q := mem_of_mem_nhds hQ
  let κ := min 1 (l/1000)
  have hκ : 0 < κ := lt_min zero_lt_one (by positivity)
  have hκ₁ : κ ≤ 1 := min_le_left .. 
  have hκl : 1000*κ ≤ l := by
    have h : κ ≤ l/1000 := min_le_right ..
    linarith only [h]
  let c' := min 1 c
  have hc' : 0 < c' := lt_min zero_lt_one hc
  have hc'₁ : c' ≤ 1 := min_le_left ..
  let d := min (1/32 : ℝ) (c'*κ/8)
  have hd : 0 < d := lt_min (by norm_num) (by positivity)
  have hd₁ : d ≤ 1/32 := min_le_left ..
  have hck : 8*d ≤ c'*κ := by
    have h : d ≤ c'*κ/8 := min_le_right ..
    linarith only [h]
  let G : ℕ := ⌈H/κ^2⌉₊+1
  have hG : 0 < G := by dsimp [G]; omega
  have hGH : H ≤ (G : ℝ)*κ^2 := by
    apply (div_le_iff₀ (sq_pos_of_pos hκ)).mp
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (by dsimp [G]; omega))
  obtain ⟨J,hJ⟩ := dyadic_flat_scale (f := L p) (b := Real.log K) hl
    (by norm_num : 0 < (19/20 : ℝ)) (by norm_num : (19/20 : ℝ) < 1)
  let M := 2^J*G
  have hGM : G ≤ M := Nat.le_mul_of_pos_left _ (by positivity)
  obtain ⟨W,hW,happrox⟩ := positive_finiteGrowth_approximation hK hκ hκ₁ hc' hc'₁ hd hd₁ hck 2 G M hG hGM
  have hdet (z : ℝ × ℂ) (θ : 𝕋) : ‖(B z θ).det‖ = 1 := by
    change ‖(avalancheNormalize (A z θ)).det‖ = 1
    exact avalancheNormalize_det_norm (A z θ) (hD z θ)
  have hAz (z : ℝ × ℂ) : Continuous (A z) := by
    have hh : Continuous (fun θ : 𝕋 => (z,θ)) := continuous_const.prodMk continuous_id
    exact hA.comp hh
  have hBz (z : ℝ × ℂ) : Continuous (B z) := continuous_avalancheNormalize_comp (hAz z) (hD z)
  have hω : Continuous ω := by
    have hw : Continuous (fun z : ℝ × ℂ => (2*Real.pi)*z.1*((1 : ℤ) : ℝ)) :=
      (continuous_const.mul continuous_fst).mul continuous_const
    exact (AddCircle.continuous_mk' PhasePeriod).comp hw
  have hcont (n : ℕ) : Continuous (fun z => L z n) :=
    continuous_finiteGrowth_family B ω hB hω
      (fun z θ => norm_ne_zero_iff.mp (by rw [hdet]; norm_num)) n
  have hLbounds (n : ℕ) (hn : 0 < n) : l ≤ L p n ∧ L p n ≤ Real.log K :=
    ⟨cocycleLyapunov_le_finiteGrowth_detOne _ _ (hBz p) (hdet p) hn,
      (le_abs_self _).trans (finiteGrowth_detOne_abs_le _ _ (hBz p) hK (hdet p) (hbound p hQp) hn)⟩
  have hCF := scaleCF_den_tendsto_of_not_terminates p.1 (fun ht => by
    obtain ⟨q,hq⟩ := (terminates_iff_rat p.1).mp ht
    exact hirr ⟨q,hq.symm⟩)
  have hsmall : Tendsto (fun q : ℕ => W*Real.exp (-d*(q : ℝ)/2)) atTop (𝓝 0) := by
    have h : Tendsto (fun q : ℕ => d*(q : ℝ)/2) atTop atTop :=
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by linarith : 0 < d/2)).congr (fun _ => by ring)
    simpa only [Function.comp_def,mul_zero,neg_div,neg_mul] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp h).const_mul W
  have hqH : ∀ᶠ q : ℕ in atTop, H ≤ (q : ℝ)*κ^2 := by
    have h := tendsto_natCast_atTop_atTop.const_mul_atTop (sq_pos_of_pos hκ)
    simpa only [mul_comm] using h.eventually_ge_atTop H
  change Tendsto F (𝓝 p) (𝓝 (F p))
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hlarge := hCF.eventually ((happrox.and hqH).and (hsmall.eventually
    (gt_mem_nhds (show 0 < ε/3 by positivity))))
  obtain ⟨i,hi,⟨haf,hqH'⟩,hsmall'⟩ := ((eventually_gt_atTop (0 : ℕ)).and hlarge).exists
  let q := scaleCFDenominator p.1 i
  have hq : 0 < q := scaleCFDenominator_pos p.1 i
  let Nbase := G*q
  obtain ⟨j,hj,hflat⟩ := hJ Nbase (Nat.mul_pos hG hq) hLbounds
  let N := 2^j*Nbase
  have hNbase : G*q ≤ N := Nat.le_mul_of_pos_left _ (by positivity)
  have hNmax : N ≤ M*q := by
    dsimp [N,Nbase,M]
    rw [mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hj.le)
  have hLb := (hLbounds N ((Nat.mul_pos hG hq).trans_le hNbase)).1
  have hπ : 100*κ < L p N := by linarith only [hκ,hκl,hLb]
  have hφ : (9/10 : ℝ)*L p N < L p (N+N) := by
    change (19/20 : ℝ)*L p N < L p (N+N) at hflat
    linarith only [hflat,hLb,hl]
  have hcenter : 121*κ < avalancheScaleCenter (L p) N := by
    change (19/20 : ℝ)*L p N < L p (N+N) at hflat
    unfold avalancheScaleCenter
    linarith only [hflat,hLb,hκl,hκ]
  have hcf : ∀ᶠ z : ℝ × ℂ in 𝓝 p, scaleCFDenominator z.1 i = q :=
    continuous_fst.continuousAt.tendsto.eventually ((scaleCF_pair_locally_eq p.1 hirr i).mono (fun _ h => h.2))
  have hπ' : ∀ᶠ z in 𝓝 p, 100*κ < L z N :=
    (hcont N).continuousAt.tendsto.eventually (lt_mem_nhds hπ)
  have hφ' : ∀ᶠ z in 𝓝 p, (9/10 : ℝ)*L z N < L z (N+N) := by
    have hh : Continuous (fun z => L z (N+N)-(9/10 : ℝ)*L z N) := (hcont _).sub ((hcont _).const_mul _)
    exact (hh.continuousAt.tendsto.eventually (lt_mem_nhds (show 0 < _ from sub_pos.mpr hφ))).mono
      (fun _ h => sub_pos.mp h)
  have hC : Continuous (fun z => avalancheScaleCenter (L z) N) := ((hcont (N+N)).const_mul 2).sub (hcont N)
  have hcenter' : ∀ᶠ z in 𝓝 p, 121*κ < avalancheScaleCenter (L z) N :=
    hC.continuousAt.tendsto.eventually (lt_mem_nhds hcenter)
  have hap (z : ℝ × ℂ) (hz : z ∈ Q) (hqz : scaleCFDenominator z.1 i = q)
      (hpz : 100*κ ≤ L z N) (hfz : (9/10 : ℝ)*L z N ≤ L z (N+N))
      (hcz : 121*κ ≤ avalancheScaleCenter (L z) N) :
      |F z-avalancheScaleCenter (L z) N| ≤ W*Real.exp (-d*(q : ℝ)/2) := by
    have hdv (j : ℕ) (hj : 0 < j) (hb : q ≤ scaleCFDenominator z.1 j)
        (n : ℕ) (hn : G*scaleCFDenominator z.1 j ≤ n) :
        (μ₀).real (badGrowth (B z) (ω z) n κ) ≤ Real.exp (-c'*κ*(scaleCFDenominator z.1 j : ℝ)) := by
      let Q' := scaleCFDenominator z.1 j
      have hQ'H : H ≤ (Q' : ℝ)*κ^2 := hqH'.trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hb) (sq_nonneg _))
      have hn' : (G : ℝ)*(Q' : ℝ) ≤ n := by exact_mod_cast hn
      have hN' : H*(Q' : ℝ) ≤ (n : ℝ)*κ^2 := by
        have h := mul_le_mul_of_nonneg_right hGH (Nat.cast_nonneg (α := ℝ) Q')
        nlinarith only [h,mul_le_mul_of_nonneg_right hn' (sq_nonneg κ)]
      refine (hdev z hz hκ hκ₁ hQ'H hN' (scaleCF_coprime z.1 j) (scaleCF_small_divisor z.1 hj)).trans ?_
      apply Real.exp_le_exp.mpr
      have hh := mul_le_mul_of_nonneg_right (show c' ≤ c from min_le_right ..)
        (show 0 ≤ κ*(Q' : ℝ) by positivity)
      nlinarith only [hh]
    exact haf (A z) z.1 (hP z) (hAz z) (hD z)
      (hbound z hz) hdv hi hqz hNbase hNmax hpz hfz hcz
  have hp := hap p hQp rfl hπ.le hφ.le hcenter.le
  filter_upwards [hQ,hcf,hπ',hφ',hcenter', Metric.tendsto_nhds.mp hC.continuousAt.tendsto _ (show 0 < ε/3 by positivity)] with
    z hz hqz hpz hfz hcz hclose
  have hz' := hap z hz hqz hpz.le hfz.le hcz.le
  rw [Real.dist_eq] at hclose ⊢
  have ht : F z - F p =
      (F z-avalancheScaleCenter (L z) N)+
      (avalancheScaleCenter (L z) N-avalancheScaleCenter (L p) N)-
      (F p-avalancheScaleCenter (L p) N) := by ring
  rw [ht]
  exact (abs_sub ..).trans_lt (by
    have hh := (abs_add_le (F z-avalancheScaleCenter (L z) N)
      (avalancheScaleCenter (L z) N-avalancheScaleCenter (L p) N)).trans (add_le_add hz' hclose.le)
    linarith only [hh,hp,hsmall'])

#print axioms positive_normalized_continuousAt
end ExtendedHarper
