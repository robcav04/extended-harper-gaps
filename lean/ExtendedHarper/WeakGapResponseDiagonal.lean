import ExtendedHarper.WeakGapCommonWaves
import ExtendedHarper.WeakGapEdges
import ExtendedHarper.ResponseUniformDiagonal

/-! The appendix row response uses the exact weak edges for its spectral
distance; the separate point-force opening proof does not use these edges. -/

noncomputable section
namespace ExtendedHarper
open Set Filter Topology

/-- The two-edge estimate of Proposition A.1 controls the resolvent before the
joined-wave source calculation on the fixed complex tube (Proposition A.2). -/
theorem uniform_diagonal_from_weak_edges
    (α : ℝ) (hα : Irrational α) (n m : ℤ) (hh : 0 < m.natAbs)
    (C D x y : ℝ) (hC : 0 < C) (hD : |D| ≤ C) (hx : |x| ≤ C+D)
    (u v : ℂ) (huv : u+v = (x : ℂ))
    (hprod : u*v = ((C*D : ℝ) : ℂ))
    (hN₀ : 0 < (n : ℝ)+(m : ℝ)*α) (hN₁ : (n : ℝ)+(m : ℝ)*α < 1)
    (hA : leadingAmplitude α n m C D x y ≠ 0)
    (e t : ℝ → ℝ)
    (he : e 0 = rowFreeEnergy (Real.pi*α) (1-n) m.natAbs C 0) (ht : t 0 = 0)
    (heA : AnalyticAt ℝ e 0) (htA : AnalyticAt ℝ t 0)
    (htuned : ∀ᶠ s in 𝓝 0,
      let B := effectivePair α C y s (t s) (1-n) m.natAbs u v (e s)
      B 0 0 = (e s : ℂ) ∧ B 1 1 = (e s : ℂ))
    (a b : ℝ) (ha : 0 ≤ a) (ha₁ : a < 1) (hb : 0 ≤ b) :
    ∃ K ≥ 0, ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ (X : ℂ), |X.re| ≤ a → |X.im| ≤ b → ∀ φ : ℝ,
      let A := leadingAmplitude α n m C D x y
      let z := (e s : ℂ)+((|A| *s^m.natAbs : ℝ) : ℂ)*X
      let J := reflectedRow α C D x y s φ u v
      z ∉ spectrum ℂ J ∧
        ‖resolvent J z rowOrigin 0 -
          (-(X+((A/ |A| : ℝ) : ℂ)*(Real.cos ((m : ℝ)*φ) : ℂ)) /
            ((responseVelocity α C n m : ℂ)*responseBranch X))‖ ≤ K*s := by
  let A := leadingAmplitude α n m C D x y
  let h := m.natAbs
  obtain ⟨Ke,_,hedges⟩ := weakGap_edges α hα n m hh C D x y hC hD hx
    u v huv hprod hN₀ hN₁ hA e t he ht heA htA htuned
  unfold WeakEdgesAt at hedges
  have hwaves := common_waves_uniform_of_graph α hα n m hh C D x y hC
    u v huv hprod hN₀ hN₁ hA e t he ht heA htA htuned (1+a+b) (by linarith)
  apply response_uniform_diagonal_rectangle_from_waves_and_resolvent (commonOffset := true) α hα n m hh
    C D x y hC u v huv hprod hN₀ hN₁ hA e t he ht heA htA htuned
    a b ha ha₁ hb hwaves (2/(1-a)) (by positivity)
  have hA₀ : 0 < |A| := abs_pos.mpr hA
  have hpos : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s := self_mem_nhdsWithin
  have hsmall : ∀ᶠ s in 𝓝[>] (0 : ℝ), Ke*s^2 ≤ (1-a)*|A| /2 := by
    have hc : Continuous (fun s : ℝ => Ke*s^2) := by fun_prop
    have hlim : Tendsto (fun s : ℝ => Ke*s^2) (𝓝 0) (𝓝 0) := by
      simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero] using
        (hc.continuousAt (x := (0 : ℝ))).tendsto
    exact (hlim.eventually (eventually_le_nhds (by positivity))).filter_mono nhdsWithin_le_nhds
  filter_upwards [hedges,hpos,hsmall] with s hEs hs hsmall X hX _hXi φ
  let μ := |A| *s^h
  let κ := Ke*s^(h+2)
  have hμ : 0 < μ := mul_pos hA₀ (pow_pos hs _)
  have hκ : κ ≤ (1-a)*μ/2 := by
    dsimp [κ,μ]
    rw [pow_add]
    calc
      Ke*(s^h*s^2) = (Ke*s^2)*s^h := by ring
      _ ≤ ((1-a)*|A| /2)*s^h := mul_le_mul_of_nonneg_right hsmall (pow_nonneg hs.le _)
      _ = _ := by ring
  dsimp only at hEs
  obtain ⟨_,hg,_,_,hL,hR,_⟩ := hEs
  have hr := reflected_innerTube_resolvent_bound α C D x y s φ hα hC.ne' u v huv hprod
    _ _ (e s) μ κ a hg hμ ha₁ hκ hL hR X hX
  simpa only [div_div] using hr

/-- The same edge-fed response on the fixed tube used for the weak vacancy. -/
theorem uniformDiagonalResponse_checked : UniformDiagonalResponse := by
  intro α hα n m hh C D x y hC hD hx _hy u v huv hprod h R N A vel hN₀ hN₁ hA
    e t he ht heA htA htuned
  obtain ⟨K,hK,hfull⟩ := uniform_diagonal_from_weak_edges α hα n m hh C D x y hC hD hx
    u v huv hprod hN₀ hN₁ hA e t he ht heA htA htuned (3/4) (1/4)
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨K,hK,?_⟩
  filter_upwards [hfull] with s hs X hX φ
  simpa only [h,A,vel,responseBranch,responseSquareRoot,Complex.sqrt,one_div] using
    (hs X hX.1 hX.2 φ).2

end ExtendedHarper

