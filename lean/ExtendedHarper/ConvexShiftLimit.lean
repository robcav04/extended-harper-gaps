import Mathlib.Analysis.Convex.Function
import Mathlib.Topology.Instances.Real.Lemmas

/-! The convex extension step used for complexified Lyapunov exponents:
convergence on both sides of the real circle controls convergence at
the center by the two secants. This is separate from proving convexity
and continuity on the invertible shifted circles. -/

noncomputable section
namespace ExtendedHarper
open Filter Set Topology

private theorem convexOn_half (S : Set ℝ) (f : ℝ → ℝ) (hf : ConvexOn ℝ S f)
    {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) :
    f ((a+b)/2) ≤ (f a+f b)/2 := by
  have h := hf.2 ha hb (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num : 0 ≤ (1/2 : ℝ))
    (by norm_num : (1/2 : ℝ)+1/2 = 1)
  simp only [smul_eq_mul] at h
  convert h using 1 <;> ring_nf

theorem tendsto_at_center_of_convex_shift_limits {R : ℝ} (hR : 0 < R)
    {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hF : ∀ n, ConvexOn ℝ (Icc (-R) R) (F n)) (hf : ContinuousAt f 0)
    (hshift : ∀ x ∈ Ioo (-R) R, x ≠ 0 →
      Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    Tendsto (fun n => F n 0) atTop (𝓝 (f 0)) := by
  have hmid (n : ℕ) {x : ℝ} (hx : 0 < x) (hxR : 2*x < R) :
      2*F n x-F n (2*x) ≤ F n 0 ∧ F n 0 ≤ (F n x+F n (-x))/2 := by
    have h0 : (0 : ℝ) ∈ Icc (-R) R := ⟨by linarith, hR.le⟩
    have h2 : 2*x ∈ Icc (-R) R := ⟨by linarith,hxR.le⟩
    have h1 : x ∈ Icc (-R) R := ⟨by linarith,by linarith⟩
    have hneg : -x ∈ Icc (-R) R := ⟨by linarith,by linarith⟩
    have hl := convexOn_half _ _ (hF n) h0 h2
    have hh := convexOn_half _ _ (hF n) h1 hneg
    rw [show ((0 : ℝ)+2*x)/2 = x by ring] at hl
    rw [add_neg_cancel,zero_div] at hh
    exact ⟨by linarith,hh⟩
  have hchoose (ε : ℝ) (he : 0 < ε) :
      ∃ x : ℝ, 0 < x ∧ 2*x < R ∧
        |f x-f 0| < ε ∧ |f (2*x)-f 0| < ε ∧ |f (-x)-f 0| < ε := by
    obtain ⟨δ,hδ,hh⟩ := Metric.continuousAt_iff.mp hf ε he
    let x := min δ R / 4
    have hpos : 0 < x := div_pos (lt_min hδ hR) (by norm_num)
    have h1 : 4*x ≤ δ := by
      dsimp only [x]
      linarith [min_le_left δ R]
    have h2 : 4*x ≤ R := by
      dsimp only [x]
      linarith [min_le_right δ R]
    refine ⟨x,hpos,by linarith,?_,?_,?_⟩
    · simpa only [Real.dist_eq] using hh (show dist x 0 < δ by
        rw [Real.dist_eq,sub_zero,abs_of_pos hpos]; linarith)
    · simpa only [Real.dist_eq] using hh (show dist (2*x) 0 < δ by
        rw [Real.dist_eq,sub_zero,abs_of_pos (by linarith : 0 < 2*x)]; linarith)
    · simpa only [Real.dist_eq] using hh (show dist (-x) 0 < δ by
        rw [Real.dist_eq,sub_zero,abs_neg,abs_of_pos hpos]; linarith)
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have he : 0 < (f 0-a)/4 := by linarith
    obtain ⟨x,hx,hxR,hf₁,hf₂,_⟩ := hchoose _ he
    have ht₁ := hshift x ⟨by linarith,by linarith⟩ hx.ne'
    have ht₂ := hshift (2*x) ⟨by linarith,hxR⟩ (by positivity)
    have ht := (ht₁.const_mul 2).sub ht₂
    have hab : a < 2*f x-f (2*x) := by
      linarith [(abs_lt.mp hf₁).1,(abs_lt.mp hf₂).2]
    filter_upwards [(tendsto_order.mp ht).1 a hab] with n hn
    exact hn.trans_le (hmid n hx hxR).1
  · intro b hb
    have he : 0 < (b-f 0)/2 := by linarith
    obtain ⟨x,hx,hxR,hf₁,_,hf₂⟩ := hchoose _ he
    have ht₁ := hshift x ⟨by linarith,by linarith⟩ hx.ne'
    have ht₂ := hshift (-x) ⟨by linarith,by linarith⟩ (neg_ne_zero.mpr hx.ne')
    have ht := (ht₁.add ht₂).div_const 2
    have hab : (f x+f (-x))/2 < b := by
      linarith [(abs_lt.mp hf₁).2,(abs_lt.mp hf₂).2]
    filter_upwards [(tendsto_order.mp ht).2 b hab] with n hn
    exact (hmid n hx hxR).2.trans_lt hn

#print axioms tendsto_at_center_of_convex_shift_limits
end ExtendedHarper
