import Mathlib.Topology.ContinuousMap.Bounded.Normed
import ExtendedHarper.JMRegularPerturbations
import ExtendedHarper.TransferHilbertEnergy

/-! A sup-norm parameter space for analytic periodic determinant-one
cocycles on an open strip, and uniform rational trace separation near a
positive regular cocycle. -/

noncomputable section
namespace ExtendedHarper

open Set Filter Topology Real
open scoped Matrix Matrix.Norms.L2Operator

/-- Outside the strip the extension is irrelevant and set to zero. -/
def jmBoundedStripLift {l r : ℝ}
    (F : BoundedContinuousFunction (analyticDetStrip l r) TransferMatrix) (z : ℂ) :
    TransferMatrix := by
  classical
  exact if hz : z ∈ analyticDetStrip l r then F ⟨z,hz⟩ else 0

theorem jmBoundedStripLift_apply {l r : ℝ}
    (F : BoundedContinuousFunction (analyticDetStrip l r) TransferMatrix)
    {z : ℂ} (hz : z ∈ analyticDetStrip l r) :
    jmBoundedStripLift F z = F ⟨z,hz⟩ := by
  classical
  simp only [jmBoundedStripLift, dite_eq_left hz]

/-- The complete continuous-function structure is used only for its
sup-norm metric; analyticity, periodicity, and determinant one are explicit. -/
abbrev JMBoundedSL2Strip (l r : ℝ) :=
  {F : BoundedContinuousFunction (analyticDetStrip l r) TransferMatrix //
    AnalyticOnNhd ℂ (jmBoundedStripLift F) (analyticDetStrip l r) ∧
    Function.Periodic (jmBoundedStripLift F) (PhasePeriod : ℂ) ∧
    ∀ z ∈ analyticDetStrip l r, (jmBoundedStripLift F z).det = 1}

theorem jmBoundedSL2Strip_joint {l r : ℝ} :
    ContinuousOn (Function.uncurry (fun u : ℝ × JMBoundedSL2Strip l r =>
      jmBoundedStripLift u.2.1)) (univ ×ˢ analyticDetStrip l r) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let Q : Set ((ℝ × JMBoundedSL2Strip l r) × ℂ) := univ ×ˢ analyticDetStrip l r
  let B := BoundedContinuousFunction (analyticDetStrip l r) TransferMatrix
  let F (x : Q) : B × analyticDetStrip l r := (x.1.1.2.1, ⟨x.1.2,x.2.2⟩)
  have hF : Continuous F := by
    apply Continuous.prodMk
    · exact continuous_subtype_val.comp continuous_subtype_val.fst.snd
    · exact continuous_subtype_val.snd.subtype_mk _
  have hEval : Continuous (fun p : B × analyticDetStrip l r => p.1 p.2) := continuous_eval
  refine (hEval.comp hF).congr (fun x => ?_)
  exact jmBoundedStripLift_apply x.1.1.2.1 x.2.2 |>.symm

private theorem jmBoundedStrip_mem_add_real {l r : ℝ} {z : ℂ} (hz : z ∈ analyticDetStrip l r)
    (t : ℝ) : z + (t : ℂ) ∈ analyticDetStrip l r := by
  simpa [analyticDetStrip] using hz

/-- Package the restriction of a bounded analytic periodic determinant-one
matrix field, allowing the supplied periodicity only on the strip. -/
theorem jmBoundedSL2Strip_pack {l r M : ℝ} (hM : 0 ≤ M) (A : ℂ → TransferMatrix)
    (hA : AnalyticOnNhd ℂ A (analyticDetStrip l r))
    (hper : ∀ z ∈ analyticDetStrip l r, A (z+(PhasePeriod : ℂ)) = A z)
    (hdet : ∀ z ∈ analyticDetStrip l r, (A z).det = 1)
    (hB : ∀ z ∈ analyticDetStrip l r, ‖A z‖ ≤ M) :
    ∃ U : JMBoundedSL2Strip l r, ‖U.1‖ ≤ M ∧
      ∀ z ∈ analyticDetStrip l r, jmBoundedStripLift U.1 z = A z := by
  classical
  let S := analyticDetStrip l r
  have hS : IsOpen S :=
    (isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const)
  have hcont : Continuous (fun z : S => A z.1) :=
    continuousOn_iff_continuous_domRestrict.mp hA.continuousOn
  let F := BoundedContinuousFunction.ofNormedAddCommGroup (fun z : S => A z.1)
    hcont M (fun z => hB z.1 z.2)
  have he : ∀ z ∈ S, jmBoundedStripLift F z = A z := fun z hz =>
    jmBoundedStripLift_apply F hz
  have hP (z : ℂ) : jmBoundedStripLift F (z+(PhasePeriod : ℂ)) = jmBoundedStripLift F z := by
    by_cases hz : z ∈ S
    · rw [he z hz, he _ (jmBoundedStrip_mem_add_real hz PhasePeriod), hper z hz]
    · have hz' : z+(PhasePeriod : ℂ) ∉ S := by simpa [S,analyticDetStrip] using hz
      change z ∉ analyticDetStrip l r at hz
      change z+(PhasePeriod : ℂ) ∉ analyticDetStrip l r at hz'
      simp only [jmBoundedStripLift, dite_eq_right hz, dite_eq_right hz']
  have hD (z : ℂ) (hz : z ∈ S) : (jmBoundedStripLift F z).det = 1 := by
    rw [he z hz, hdet z hz]
  let U : JMBoundedSL2Strip l r := ⟨F,hA.congr hS (fun z hz => (he z hz).symm),hP,hD⟩
  refine ⟨U, ?_, he⟩
  change ‖F‖ ≤ M
  exact BoundedContinuousFunction.norm_ofNormedAddCommGroup_le hcont hM
    (fun z => hB z.1 z.2)

/-- The metric on strip parameters is controlled by a uniform pointwise
difference, with no endpoint loss. -/
theorem jmBoundedSL2Strip_dist_le {l r ε : ℝ} (hε : 0 ≤ ε)
    (U V : JMBoundedSL2Strip l r)
    (h : ∀ z ∈ analyticDetStrip l r,
      ‖jmBoundedStripLift U.1 z-jmBoundedStripLift V.1 z‖ ≤ ε) :
    dist U V ≤ ε := by
  change dist U.1 V.1 ≤ ε
  rw [dist_eq_norm, BoundedContinuousFunction.norm_le hε]
  intro z
  simpa only [BoundedContinuousFunction.sub_apply, jmBoundedStripLift_apply _ z.2] using h z.1 z.2

/-- Replacing a cocycle by its bounded strip extension changes neither
the shift growth nor the period trace inside the strip. -/
theorem jm_analyticShiftLyapunov_congr_strip {l r y ξ : ℝ} (hy : y ∈ Ioo l r)
    {A B : ℂ → TransferMatrix}
    (hA : ∀ z ∈ analyticDetStrip l r, A (z+(PhasePeriod : ℂ)) = A z)
    (hB : ∀ z ∈ analyticDetStrip l r, B (z+(PhasePeriod : ℂ)) = B z)
    (he : ∀ z ∈ analyticDetStrip l r, A z = B z) :
    analyticShiftLyapunov A ξ y hA = analyticShiftLyapunov B ξ y hB := by
  have hAB : analyticShiftCircleTransfer A y hy hA = analyticShiftCircleTransfer B y hy hB := by
    funext φ
    obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective φ
    rw [analyticShiftCircleTransfer_repr, analyticShiftCircleTransfer_repr]
    exact he _ (by simpa [analyticDetStrip, Complex.mul_im] using hy)
  simp only [analyticShiftLyapunov, dite_eq_left hy, hAB]

theorem jm_analyticPeriodTrace_congr_strip {l r : ℝ}
    {A B : ℂ → TransferMatrix}
    (he : ∀ z ∈ analyticDetStrip l r, A z = B z)
    (p : ℤ) (q : ℕ) {z : ℂ} (hz : z ∈ analyticDetStrip l r) :
    jmAnalyticPeriodTrace A p q z = jmAnalyticPeriodTrace B p q z := by
  unfold jmAnalyticPeriodTrace
  congr 1
  generalize PhasePeriod*rationalFlux p q = ξ
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [analyticDetOrbitProduct, analyticDetOrbitProduct, ih,
      he _ (jmBoundedStrip_mem_add_real hz _)]

/-- There is one sup-norm neighborhood and one denominator threshold
for separation of every reduced rational period root on the thinner strip. -/
theorem jm_regular_sl2_uniform_rational_separation {l r a b d : ℝ}
    (hla : l < -a) (har : a < r) (hab : b < a) (hd : 0 ≤ d) (hbd : d < b)
    (U : JMBoundedSL2Strip l r) {β : ℝ} (hβ : Irrational β)
    (L₀ : ℝ) (j : ℤ) (hpos : |(j : ℝ)| *d < L₀)
    (haff : ∀ y ∈ ({-b,0,b} : Finset ℝ),
      analyticShiftLyapunov (l := l) (r := r) (jmBoundedStripLift U.1) (PhasePeriod*β) y
        (fun z _ => U.2.2.1 z) = L₀ + (j : ℝ)*y) :
    ∃ ε > (0 : ℝ), ∃ N : ℕ, ∀ (p : ℤ) (q : ℕ) (V : JMBoundedSL2Strip l r),
      0 < q → N ≤ q → Int.gcd (q : ℤ) p = 1 →
      |rationalFlux p q - β| < ε → dist V U < ε →
      ∀ x y : ℝ, |y| ≤ d →
        2 < ‖jmAnalyticPeriodTrace (jmBoundedStripLift V.1) p q ((x : ℂ)+(y : ℂ)*Complex.I)‖ ∧
        (jmAnalyticPeriodTrace (jmBoundedStripLift V.1) p q ((x : ℂ)+(y : ℂ)*Complex.I))^2 - 4 ≠ 0 := by
  let δ (n : ℕ) := ((n : ℝ)+1)⁻¹
  have hδ (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have hδ₁ (n : ℕ) : δ n ≤ 1 := by
    dsimp [δ]
    exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hδlim : Tendsto δ atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ => n+1) atTop atTop :=
      tendsto_atTop.mpr fun b => eventually_atTop.mpr ⟨b,fun n hn => by omega⟩
    have h' : Tendsto (fun n : ℕ => ((((n+1 : ℕ) : ℝ)))⁻¹) atTop (𝓝 0) :=
      (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp ht
    simpa only [δ, Nat.cast_add, Nat.cast_one] using h'
  by_contra! h
  choose p q V hq hqN hc hβn hV x y hy hbad using fun n : ℕ => h (δ n) (hδ n) n
  have hqtop : Tendsto q atTop atTop :=
    tendsto_atTop.mpr fun b => eventually_atTop.mpr ⟨b,fun n hn => hn.trans (hqN n)⟩
  have hrat : Tendsto (fun n => rationalFlux (p n) (q n)) atTop (𝓝 β) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hδlim
    simpa only [Real.dist_eq] using (hβn n).le
  have hVlim : Tendsto V atTop (𝓝 U) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) (fun n => (hV n).le) hδlim)
  let u (n : ℕ) := (rationalFlux (p n) (q n),V n)
  let A (u : ℝ × JMBoundedSL2Strip l r) := jmBoundedStripLift u.2.1
  let B := ‖U.1‖+1
  have hB (n : ℕ) (z : ℂ) (hz : |z.im| ≤ a) (i j : Fin 2) :
      ‖A (u n) z i j‖ ≤ B := by
    have hz' : z ∈ analyticDetStrip l r :=
      ⟨hla.trans_le (abs_le.mp hz).1, (abs_le.mp hz).2.trans_lt har⟩
    apply (matrix_l2_entry_le (A (u n) z) i j).trans
    rw [show A (u n) z = (V n).1 ⟨z,hz'⟩ from jmBoundedStripLift_apply _ hz']
    refine (BoundedContinuousFunction.norm_coe_le_norm _ _).trans ?_
    have hdV : dist (V n).1 U.1 ≤ 1 := (hV n).le.trans (hδ₁ n)
    rw [dist_eq_norm] at hdV
    have htri := norm_sub_le (V n).1 U.1
    have hh := norm_add_le ((V n).1-U.1) U.1
    rw [sub_add_cancel] at hh
    dsimp [B]
    linarith
  have ht := jm_regular_sl2_rationalPerturbation_separation hla har hab hd hbd A Prod.fst u
    (β,U) (hrat.prodMk_nhds hVlim) continuous_fst hβ jmBoundedSL2Strip_joint
    (fun u => u.2.2.1) (fun u => u.2.2.2.1) (fun u => u.2.2.2.2) (by dsimp [B]; positivity)
    hB L₀ j hpos haff p q hq hc hqtop (fun _ => rfl)
  have ff : ∀ᶠ n in atTop, False := ht.mono fun n h => by
    have hj := h (x n) (y n) (hy n)
    exact hj.2 ((hbad n) hj.1)
  exact ff.exists.choose_spec

end ExtendedHarper
