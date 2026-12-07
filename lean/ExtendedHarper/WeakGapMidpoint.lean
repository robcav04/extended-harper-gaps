import ExtendedHarper.WeakGapResponseDiagonal

/-! The site resolvent at the midpoint of the weak gap (Proposition A.2). -/

noncomputable section
namespace ExtendedHarper
open Filter Set Topology
theorem midpoint_scaled_error (l r μ e d : ℝ) (hμ : 0 < μ)
    (hl : |l-(e-μ)| ≤ d*μ) (hr : |r-(e+μ)| ≤ d*μ) :
    |((l+r)/2-e)/μ| ≤ d := by
  rw [abs_div,abs_of_pos hμ,div_le_iff₀ hμ]
  have he : ((l+r)/2-e) = ((l-(e-μ))+(r-(e+μ)))/2 := by ring
  rw [he,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),div_le_iff₀ (by norm_num : (0:ℝ)<2)]
  exact (abs_add_le _ _).trans ((add_le_add hl hr).trans_eq (by ring))

theorem midpoint_response_algebra (x v ε : ℝ)
    (hx : |x| ≤ 1/2) (hv : 0 < v) (hε : |ε| = 1) :
    |(x+ε)/(v*Real.sqrt (1-x^2))-ε/v| ≤ (4/v)*|x| := by
  let y := Real.sqrt (1-x^2)
  have hx2 : x^2 ≤ (1/2 : ℝ)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) hx 2
  have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  have hy2 : y^2 = 1-x^2 := Real.sq_sqrt (by linarith)
  have hy : 1/2 ≤ y := by
    by_contra! h
    have hh := mul_nonneg (sub_nonneg.mpr h.le) (show 0 ≤ 1/2+y by linarith)
    nlinarith only [hh,hx2,hy2]
  have hy1 : y ≤ 1 := by
    by_contra! h
    have hh := mul_pos (sub_pos.mpr h) (show 0 < y+1 by linarith)
    nlinarith only [hh,hy2,sq_nonneg x]
  have hx' : x^2 ≤ |x| := by
    rw [← sq_abs,pow_two]
    exact mul_le_of_le_one_right (abs_nonneg _) (by linarith)
  have hdy : 1-y ≤ |x| := by
    nlinarith only [mul_nonneg hy0 (sub_nonneg.mpr hy1),hy2,hx']
  have hypos : 0 < y := by linarith
  have hvy : 0 < v*y := mul_pos hv hypos
  have hE : (x+ε)/(v*y)-ε/v = (x+ε*(1-y))/(v*y) := by
    field_simp
    ring
  change |(x+ε)/(v*y)-ε/v| ≤ _
  rw [hE,abs_div,abs_of_pos hvy,div_le_iff₀ hvy]
  have hb := (abs_add_le x (ε*(1-y))).trans (add_le_add_right
    (show |ε*(1-y)| ≤ |x| by rw [abs_mul,hε,one_mul,abs_of_nonneg (sub_nonneg.mpr hy1)];exact hdy) _)
  have hc := mul_le_mul_of_nonneg_left hy (abs_nonneg x)
  calc
    _ ≤ |x|+|x| := hb
    _ ≤ 4*|x| *y := by nlinarith only [hc]
    _ = _ := by field_simp <;> ring

/-- The response estimate applies at the quantile midpoint,
rather than just at the tuned centre. -/
theorem weakGap_midpoint_response
    (α : ℝ) (hα : Irrational α) (n m : ℤ) (hh : 0 < m.natAbs)
    (C D x y : ℝ) (hC : 0 < C) (hD : |D| ≤ C) (hx : |x| ≤ C+D)
    (u v : ℂ) (huv : u+v = (x : ℂ)) (hp : u*v = ((C*D : ℝ) : ℂ))
    (hN₀ : 0 < (n : ℝ)+(m : ℝ)*α) (hN₁ : (n : ℝ)+(m : ℝ)*α < 1)
    (hA : leadingAmplitude α n m C D x y ≠ 0)
    (e t : ℝ → ℝ)
    (he : e 0 = rowFreeEnergy (Real.pi*α) (1-n) m.natAbs C 0) (ht : t 0 = 0)
    (heA : AnalyticAt ℝ e 0) (htA : AnalyticAt ℝ t 0)
    (htuned : ∀ᶠ s in 𝓝 0,
      let B := effectivePair α C y s (t s) (1-n) m.natAbs u v (e s)
      B 0 0 = (e s : ℂ) ∧ B 1 1 = (e s : ℂ)) :
    ∃ K ≥ 0, ∀ᶠ s in 𝓝[>] (0 : ℝ),
      let T := restoringHops C D x y s
      let H := hamiltonian α T
      let N := (n : ℝ)+(m : ℝ)*α
      let l := leftEdge H N
      let r := rightEdge H N
      let mid := (l+r)/2
      let A := leadingAmplitude α n m C D x y
      let vel := responseVelocity α C n m
      mid ∈ Ioo l r ∧
        ‖restoringMidpointGreen α T mid+(((A/|A|)/vel : ℝ) : ℂ)‖ ≤ K*s := by
  let A := leadingAmplitude α n m C D x y
  let ε := A/|A|
  let vStar := responseVelocity α C n m
  have hv : 0 < vStar := responseVelocity_pos α C hα hC n m hh
  have hA₀ : 0 < |A| := abs_pos.mpr hA
  have hε : |ε| = 1 := by simp [ε,abs_div,hA₀.ne']
  obtain ⟨G,hG,hE⟩ := weakGap_edges α hα n m hh C D x y hC hD hx
    u v huv hp hN₀ hN₁ hA e t he ht heA htA htuned
  obtain ⟨K,hK,hR⟩ := uniform_diagonal_from_weak_edges α hα n m hh C D x y hC hD hx u v
    huv hp hN₀ hN₁ hA e t he ht heA htA htuned (1/2) 0 (by norm_num) (by norm_num) le_rfl
  let dK := G/|A|
  have hdK : 0 ≤ dK := div_nonneg hG hA₀.le
  have hsD : ∀ᶠ s in 𝓝[>] (0 : ℝ), dK*s^2 ≤ 1/2 := by
    have hc : Continuous (fun s : ℝ => dK*s^2) := by fun_prop
    have ht : Tendsto (fun s : ℝ => dK*s^2) (𝓝 0) (𝓝 0) := by
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto
    exact (ht.eventually (eventually_le_nhds (by norm_num : (0 : ℝ)<1/2))).filter_mono nhdsWithin_le_nhds
  refine ⟨K+(4/vStar)*dK,by positivity,?_⟩
  filter_upwards [hE,hR,hsD,
    (show ∀ᶠ s in 𝓝[>] (0 : ℝ), (0 : ℝ) < s from self_mem_nhdsWithin),
    (eventually_le_nhds zero_lt_one).filter_mono (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)] with
    s hsE hsR hDs hpos hs₁
  let T := restoringHops C D x y s
  let H := hamiltonian α T
  let N := (n : ℝ)+(m : ℝ)*α
  let l := leftEdge H N
  let r := rightEdge H N
  let mid := (l+r)/2
  let μ := |A| *s^m.natAbs
  let X := (mid-e s)/μ
  have hμ : 0 < μ := by dsimp [μ]; positivity
  have hsPow : G*s^(m.natAbs+2) = (dK*s^2)*μ := by
    dsimp [dK,μ]
    rw [pow_add]
    field_simp <;> ring
  have hX : |X| ≤ dK*s^2 :=
    midpoint_scaled_error l r μ (e s) (dK*s^2) hμ
      (hsPow ▸ hsE.2.2.2.2.1) (hsPow ▸ hsE.2.2.2.2.2.1)
  have hX' : |X| ≤ 1/2 := hX.trans hDs
  have hmid : e s+μ*X = mid := by dsimp [X]; field_simp; ring
  have hmidC : (e s : ℂ)+(μ : ℂ)*(X : ℂ) = (mid : ℂ) := by exact_mod_cast hmid
  have hR' := hsR (X : ℂ) (by simpa using hX') (by simp) 0
  change (_ : ℂ) ∉ spectrum ℂ (reflectedRow α C D x y s 0 u v) ∧ _ at hR'
  have hJ : (mid : ℂ) ∉ spectrum ℂ (reflectedRow α C D x y s 0 u v) := by
    rw [← hmidC]
    exact hR'.1
  have heq : resolvent (reflectedRow α C D x y s 0 u v) (mid : ℂ) rowOrigin 0 =
      restoringMidpointGreen α T mid := by
    rw [restoringMidpointGreen_eq_coordinate]
    exact (reflectedRow_spectrum_and_green α C D x y s 0 hC.ne' huv hp).2 _ hJ 0
  have hg' := hR'.2
  rw [show ((|leadingAmplitude α n m C D x y| *s^m.natAbs : ℝ) : ℂ) = (μ : ℂ) from rfl,
      hmidC,heq,responseBranch_real X (hX'.trans_lt (by norm_num))] at hg'
  simp only [Real.cos_zero,mul_zero,Complex.ofReal_one,mul_one] at hg'
  have hG' : ‖restoringMidpointGreen α T mid+(((X+ε)/(vStar*Real.sqrt (1-X^2)) : ℝ) : ℂ)‖ ≤ K*s := by
    simpa only [ε,A,vStar,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_add,sub_neg_eq_add,neg_div]
      using hg'
  have hYreal := midpoint_response_algebra X vStar ε hX' hv hε
  have hS : |X| ≤ dK*s := by
    exact hX.trans (mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hpos.le (sub_nonneg.mpr hs₁)]) hdK)
  have hZ (x y : ℝ) : ‖(x : ℂ)-(y : ℂ)‖ = |x-y| := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hmidgap : mid ∈ Ioo l r := by
    have hh := hsE.2.1.1
    exact ⟨by dsimp [mid];linarith,by dsimp [mid];linarith⟩
  refine ⟨hmidgap,?_⟩
  let u := (X+ε)/(vStar*Real.sqrt (1-X^2))
  change ‖restoringMidpointGreen α T mid+((ε/vStar : ℝ) : ℂ)‖ ≤ _
  rw [show restoringMidpointGreen α T mid+((ε/vStar : ℝ) : ℂ) =
    (restoringMidpointGreen α T mid+(u : ℂ))-((u : ℂ)-((ε/vStar : ℝ) : ℂ)) by ring]
  have hb : ‖(u : ℂ)-((ε/vStar : ℝ) : ℂ)‖ ≤ (4/vStar)*(dK*s) := by
    rw [hZ]
    exact hYreal.trans (mul_le_mul_of_nonneg_left hS (by positivity))
  exact (norm_sub_le _ _).trans ((add_le_add hG' hb).trans_eq (by ring))

end ExtendedHarper
