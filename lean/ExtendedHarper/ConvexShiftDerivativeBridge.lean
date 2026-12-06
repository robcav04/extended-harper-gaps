import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Instances.Real.Lemmas

/-! The real-variable portion of Jitomirskaya–Marx's passage from nonzero
imaginary shifts to the unshifted Lyapunov exponent, Lemma 2.17 and (2.38)–(2.40).
This does not assume analyticity or conclude continuity at any nonzero shift. -/

noncomputable section
open Set Filter Topology
namespace ExtendedHarper

/-- The two one-sided derivatives of a convex function on an inner interval
are bounded by the two exterior secants. This is the local-boundedness
mechanism of Jitomirskaya–Marx Lemma 2.17, for an arbitrary compact subinterval. -/
theorem jm_oneSidedDeriv_trapped {f : ℝ → ℝ} {l a b r : ℝ}
    (hf : ConvexOn ℝ (Icc l r) f) (hla : l < a) (hbr : b < r)
    {x : ℝ} (hx : x ∈ Icc a b) :
    slope f l a ≤ derivWithin f (Iio x) x ∧
      derivWithin f (Iio x) x ≤ derivWithin f (Ioi x) x ∧
      derivWithin f (Ioi x) x ≤ slope f b r := by
  have hx' : x ∈ interior (Icc l r) := by
    rw [interior_Icc]
    exact ⟨hla.trans_le hx.1,hx.2.trans_lt hbr⟩
  have ha' : a ∈ interior (Icc l r) := by
    rw [interior_Icc]
    exact ⟨hla,hx.1.trans_lt (hx.2.trans_lt hbr)⟩
  have hb' : b ∈ interior (Icc l r) := by
    rw [interior_Icc]
    exact ⟨(hla.trans_le hx.1).trans_le hx.2,hbr⟩
  have hlr : l ≤ r := hla.le.trans (hx.1.trans (hx.2.trans hbr.le))
  exact ⟨(hf.slope_le_leftDeriv_of_mem_interior ⟨le_rfl,hlr⟩ ha' hla).trans
      (hf.monotoneOn_leftDeriv ha' hx' hx.1),
    hf.leftDeriv_le_rightDeriv_of_mem_interior hx',
    (hf.monotoneOn_rightDeriv hx' hb' hx.2).trans
      (hf.rightDeriv_le_slope_of_mem_interior hb' ⟨hlr,le_rfl⟩ hbr)⟩

private theorem jm_abs_slope_le {f : ℝ → ℝ} {u v M d : ℝ}
    (hu : |f u| ≤ M) (hv : |f v| ≤ M) (hd : 0 < d) (hgap : d ≤ v-u) :
    |slope f u v| ≤ (2*M)/d := by
  have hpos : 0 < v-u := hd.trans_le hgap
  have hsub : |f v - f u| ≤ 2*M := (abs_sub _ _).trans (by linarith)
  rw [slope_def_field,abs_div,abs_of_pos hpos]
  exact (div_le_div_of_nonneg_right hsub hpos.le).trans
    (div_le_div_of_nonneg_left (by linarith [abs_nonneg (f u)]) hd hgap)

/-- Quantitative local bound for both one-sided derivatives. Control of
the four endpoint values suffices in place of a uniform-norm bound. -/
theorem jm_oneSidedDeriv_bound {f : ℝ → ℝ} {l a b r M d : ℝ}
    (hf : ConvexOn ℝ (Icc l r) f) (hd : 0 < d) (hla : d ≤ a-l) (hbr : d ≤ r-b)
    (hl : |f l| ≤ M) (ha : |f a| ≤ M) (hb : |f b| ≤ M) (hr : |f r| ≤ M)
    {x : ℝ} (hx : x ∈ Icc a b) :
    |derivWithin f (Iio x) x| ≤ (2*M)/d ∧ |derivWithin f (Ioi x) x| ≤ (2*M)/d := by
  have h := jm_oneSidedDeriv_trapped hf (sub_pos.mp (hd.trans_le hla)) (sub_pos.mp (hd.trans_le hbr)) hx
  have hL := (abs_le.mp (jm_abs_slope_le hl ha hd hla)).1
  have hR := (abs_le.mp (jm_abs_slope_le hb hr hd hbr)).2
  exact ⟨abs_le.mpr ⟨hL.trans h.1,h.2.1.trans (h.2.2.trans hR)⟩,
    abs_le.mpr ⟨hL.trans (h.1.trans h.2.1),h.2.2.trans hR⟩⟩

/-- The displacement estimate used in (2.40): uniform bounds on the one-sided
derivatives give a common Lipschitz estimate throughout the inner interval. -/
theorem jm_convex_abs_sub_le_of_oneSidedDeriv {f : ℝ → ℝ} {l a b r K : ℝ}
    (hf : ConvexOn ℝ (Icc l r) f) (hla : l < a) (hbr : b < r)
    (hK : ∀ x ∈ Icc a b, |derivWithin f (Iio x) x| ≤ K ∧
      |derivWithin f (Ioi x) x| ≤ K) {x y : ℝ}
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |f x-f y| ≤ K*|x-y| := by
  have haux : ∀ {u v : ℝ}, u ∈ Icc a b → v ∈ Icc a b → u < v →
      |f v-f u| ≤ K*|v-u| := by
    intro u v hu hv huv
    have hu' : u ∈ interior (Icc l r) := by
      rw [interior_Icc]
      exact ⟨hla.trans_le hu.1,hu.2.trans_lt hbr⟩
    have hv' : v ∈ interior (Icc l r) := by
      rw [interior_Icc]
      exact ⟨hla.trans_le hv.1,hv.2.trans_lt hbr⟩
    have hmin := (abs_le.mp (hK u hu).2).1
    have hmax := (abs_le.mp (hK v hv).1).2
    have h₁ := hmin.trans (hf.rightDeriv_le_slope_of_mem_interior hu' (interior_subset hv') huv)
    have h₂ := (hf.slope_le_leftDeriv_of_mem_interior (interior_subset hu') hv' huv).trans hmax
    have hS : |slope f u v| ≤ K := abs_le.mpr ⟨h₁,h₂⟩
    have hd := sub_pos.mpr huv
    rw [slope_def_field,abs_div,abs_of_pos hd] at hS
    rw [abs_of_pos hd]
    exact (div_le_iff₀ hd).mp hS
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · simpa only [abs_sub_comm (f y) (f x),abs_sub_comm y x] using haux hx hy hxy
  · simp
  · exact haux hy hx hyx

/-- The comparison inequality in JM (2.40), once both convex functions
obey a common one-sided derivative bound on the central interval. -/
theorem jm_unshifted_compare {f g : ℝ → ℝ} {l a b r K ε : ℝ}
    (hf : ConvexOn ℝ (Icc l r) f) (hg : ConvexOn ℝ (Icc l r) g)
    (hla : l < a) (hbr : b < r)
    (hKf : ∀ x ∈ Icc a b, |derivWithin f (Iio x) x| ≤ K ∧ |derivWithin f (Ioi x) x| ≤ K)
    (hKg : ∀ x ∈ Icc a b, |derivWithin g (Iio x) x| ≤ K ∧ |derivWithin g (Ioi x) x| ≤ K)
    (h0 : (0 : ℝ) ∈ Icc a b) (he : ε ∈ Icc a b) :
    |f 0-g 0| ≤ 2*K*|ε| + |f ε-g ε| := by
  have hd₁ := jm_convex_abs_sub_le_of_oneSidedDeriv hf hla hbr hKf h0 he
  have hd₂ := jm_convex_abs_sub_le_of_oneSidedDeriv hg hla hbr hKg he h0
  rw [zero_sub,abs_neg] at hd₁
  rw [sub_zero] at hd₂
  have ht : |f 0-g 0| ≤ |f 0-f ε| + |f ε-g ε| + |g ε-g 0| := by
    convert abs_add_le (f 0-f ε + (f ε-g ε)) (g ε-g 0) |>.trans
      (add_le_add (abs_add_le (f 0-f ε) (f ε-g ε)) le_rfl) using 1; ring_nf
  linarith

/-- At a converging family of shifted exponents, one-sided derivatives are
locally bounded uniformly on the central half-interval. This is the
filter formulation of the bound needed in (2.38)–(2.39).
The hypotheses require convergence at the four named nonzero shifts only. -/
theorem jm_eventually_oneSidedDeriv_bound {P : Type*} {L : Filter P} {R : ℝ} (hR : 0 < R)
    {F : P → ℝ → ℝ} {f : ℝ → ℝ}
    (hF : ∀ᶠ p in L, ConvexOn ℝ (Icc (-R) R) (F p))
    (hf : ConvexOn ℝ (Icc (-R) R) f)
    (hshift : ∀ ε ∈ ({-R,-(R/2),R/2,R} : Set ℝ),
      Tendsto (fun p => F p ε) L (𝓝 (f ε))) :
    ∃ K : ℝ, 0 ≤ K ∧
      (∀ x ∈ Icc (-(R/2)) (R/2),
        |derivWithin f (Iio x) x| ≤ K ∧ |derivWithin f (Ioi x) x| ≤ K) ∧
      ∀ᶠ p in L, ∀ x ∈ Icc (-(R/2)) (R/2),
        |derivWithin (F p) (Iio x) x| ≤ K ∧ |derivWithin (F p) (Ioi x) x| ≤ K := by
  let A := ({-R,-(R/2),R/2,R} : Set ℝ)
  let M := |f (-R)| + |f (-(R/2))| + |f (R/2)| + |f R| + 1
  have hM (ε : ℝ) (hε : ε ∈ A) : |f ε| + 1 ≤ M := by
    simp only [A,mem_insert_iff,mem_singleton_iff] at hε
    rcases hε with he | he | he | he <;> rw [he] <;> dsimp [M] <;> linarith [abs_nonneg (f (-R)),abs_nonneg (f (-(R/2))),abs_nonneg (f (R/2)),abs_nonneg (f R)]
  have hclose (ε : ℝ) (hε : ε ∈ A) : ∀ᶠ p in L, |F p ε| ≤ M := by
    have ht := Metric.tendsto_nhds.mp (hshift ε hε) 1 zero_lt_one
    filter_upwards [ht] with p hp
    rw [Real.dist_eq] at hp
    have hh : |F p ε| ≤ |F p ε-f ε| + |f ε| := by
      simpa only [sub_add_cancel] using abs_add_le (F p ε-f ε) (f ε)
    exact hh.trans (by linarith [hM ε hε])
  have hd : 0 < R/2 := by linarith
  have hgap₁ : R/2 ≤ -(R/2) - (-R) := by linarith
  have hgap₂ : R/2 ≤ R - (R/2) := by linarith
  refine ⟨2*M/(R/2),by dsimp [M]; positivity, ?_,?_⟩
  · intro x hx
    apply jm_oneSidedDeriv_bound hf hd hgap₁ hgap₂ _ _ _ _ hx
    all_goals first | exact (le_add_of_nonneg_right zero_le_one).trans (hM _ (by simp [A]))
  · filter_upwards [hF,hclose (-R) (by simp [A]),hclose (-(R/2)) (by simp [A]),
      hclose (R/2) (by simp [A]),hclose R (by simp [A])] with p hp h₁ h₂ h₃ h₄
    exact fun _ hx => jm_oneSidedDeriv_bound hp hd hgap₁ hgap₂ h₁ h₂ h₃ h₄ hx

/-- Continuity at the real circle via one-sided derivative bounds and
successive approximation, as in JM (2.38)–(2.40). This is the mathematical
bridge; continuity on nonzero shifts is a separate input. -/
theorem jm_tendsto_at_zero_of_convex_nonzeroShift_limits {P : Type*} {L : Filter P} {R : ℝ}
    (hR : 0 < R) {F : P → ℝ → ℝ} {f : ℝ → ℝ}
    (hF : ∀ᶠ p in L, ConvexOn ℝ (Icc (-R) R) (F p)) (hf : ConvexOn ℝ (Icc (-R) R) f)
    (hshift : ∀ ε ∈ Icc (-R) R, ε ≠ 0 → Tendsto (fun p => F p ε) L (𝓝 (f ε))) :
    Tendsto (fun p => F p 0) L (𝓝 (f 0)) := by
  have hfour (u : ℝ) (hu : u ∈ ({-R,-(R/2),R/2,R} : Set ℝ)) :
      Tendsto (fun p => F p u) L (𝓝 (f u)) := by
    apply hshift
    all_goals
      simp only [mem_insert_iff,mem_singleton_iff] at hu
      rcases hu with rfl | rfl | rfl | rfl
      all_goals first | constructor <;> linarith | exact ne_of_lt (by linarith) | exact ne_of_gt (by linarith)
  obtain ⟨K,hK,hKf,hKF⟩ := jm_eventually_oneSidedDeriv_bound hR hF hf hfour
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let t := min (R/2) (ε / (8*(K+1)))
  have ht : 0 < t := lt_min (by positivity) (by positivity)
  have htr : t ≤ R/2 := min_le_left .. 
  have htsmall : 2*K*t ≤ ε/4 := by
    have hden : 0 < 8*(K+1) := by positivity
    have ht' : t ≤ ε/(8*(K+1)) := min_le_right .. 
    have hmul := (le_div_iff₀ hden).mp ht'
    nlinarith
  have htR : t ∈ Icc (-R) R := ⟨by linarith,by linarith⟩
  have hts : t ∈ Icc (-(R/2)) (R/2) := ⟨by linarith,htr⟩
  have h0 : (0 : ℝ) ∈ Icc (-(R/2)) (R/2) := ⟨by linarith,by linarith⟩
  have hδ := Metric.tendsto_nhds.mp (hshift t htR ht.ne') (ε/2) (by positivity)
  filter_upwards [hF,hKF,hδ] with p hp hKn hd
  rw [Real.dist_eq] at hd ⊢
  have hcmp := jm_unshifted_compare hp hf (by linarith : -R < -(R/2))
    (by linarith : R/2 < R) hKn hKf h0 hts
  rw [abs_of_pos ht] at hcmp
  linarith

#print axioms jm_oneSidedDeriv_bound
#print axioms jm_unshifted_compare
#print axioms jm_tendsto_at_zero_of_convex_nonzeroShift_limits
end ExtendedHarper
