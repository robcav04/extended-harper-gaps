import Mathlib.Analysis.Normed.Operator.Bilinear
import ExtendedHarper.JMUniformRotationAverages
import ExtendedHarper.CocycleLyapunov

/-! The positive full exponent of an invariant determinant-one splitting
forces a positive line exponent. We work on the ordered products. -/

noncomputable section
namespace ExtendedHarper
open Finset Filter MeasureTheory
open scoped BigOperators Topology

abbrev JMStateOperator := ℂ × ℂ →L[ℂ] ℂ × ℂ

private theorem jm_wedge_injective (A : JMStateOperator)
    (hA : ∀ x y, jmWedge (A x) (A y) = jmWedge x y)
    {x : ℂ × ℂ} (hx : A x = 0) : x = 0 := by
  apply Prod.ext
  · have h := hA x (0,1)
    simpa [hx,jmWedge] using h.symm
  · have h := hA x (1,0)
    simpa [hx,jmWedge] using h.symm

private theorem jm_rankOne_comp_norm (A P : JMStateOperator)
    (u : ℂ × ℂ) (hu : ‖u‖ = 1)
    (hline : ∀ x, ∃ a : ℂ, P x = a • u) :
    ‖A.comp P‖ = ‖A u‖ * ‖P‖ := by
  have he (x : ℂ × ℂ) : ‖(A.comp P) x‖ = ‖A u‖ * ‖P x‖ := by
    obtain ⟨a,ha⟩ := hline x
    simp [ha,norm_smul,hu,mul_comm]
  refine le_antisymm ?_ ?_
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro x
    rw [he,mul_assoc]
    exact mul_le_mul_of_nonneg_left (P.le_opNorm x) (norm_nonneg _)
  · by_cases hzero : ‖A u‖ = 0
    · simp [hzero]
    · have hpos : 0 < ‖A u‖ := norm_pos_iff.mpr (norm_ne_zero_iff.mp hzero)
      rw [mul_comm]
      apply (le_div_iff₀ hpos).mp
      apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      intro x
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ hpos).mpr
      rw [mul_comm ‖P x‖,← he]
      exact (A.comp P).le_opNorm x

/-- The line expansion logarithm without choosing a continuous generator. -/
def jmProjectedLineLog (A P : JMStateOperator) : ℝ :=
  Real.log (‖A.comp P‖ / ‖P‖)

private theorem jmProjectedLineLog_apply (A P : JMStateOperator)
    (hP : jmRankOneProjection P) (u : ℂ × ℂ) (hu : ‖u‖ = 1) (hPu : P u = u) :
    jmProjectedLineLog A P = Real.log ‖A u‖ := by
  obtain ⟨v,hv,hPv,hs⟩ := hP
  have hPn : ‖P‖ ≠ 0 := by
    intro h
    have hp := (norm_eq_zero.mp h : P = 0)
    rw [hp] at hPu
    change (0 : ℂ × ℂ) = u at hPu
    rw [← hPu,norm_zero] at hu
    norm_num at hu
  obtain ⟨b,hb⟩ := hs u
  rw [hPu] at hb
  have hbn : b ≠ 0 := by
    intro h
    rw [hb,h,zero_smul,norm_zero] at hu
    norm_num at hu
  have hline (z : ℂ × ℂ) : ∃ c : ℂ, P z = c • u := by
    obtain ⟨c,hc⟩ := hs z
    refine ⟨c/b,?_⟩
    rw [hc,hb, ← mul_smul, div_mul_cancel₀ _ hbn]
  rw [jmProjectedLineLog,jm_rankOne_comp_norm A P u hu hline,
    mul_div_cancel_right₀ _ hPn]

/-- The line logarithm is continuous because it is the log of the positive
ratio of two operator norms, even for a nontrivial line bundle. -/
theorem jmProjectedLineLog_continuous {X : Type*} [TopologicalSpace X]
    (A P : X → JMStateOperator) (hA : Continuous A) (hP : Continuous P)
    (hdet : ∀ p x y, jmWedge (A p x) (A p y) = jmWedge x y)
    (hrank : ∀ p, jmRankOneProjection (P p)) :
    Continuous (fun p => jmProjectedLineLog (A p) (P p)) := by
  have hPn (p : X) : ‖P p‖ ≠ 0 := by
    obtain ⟨u,hu,hPu,_⟩ := hrank p
    intro h
    have hz := (norm_eq_zero.mp h : P p = 0)
    rw [hz] at hPu
    change (0 : ℂ × ℂ) = u at hPu
    rw [← hPu,norm_zero] at hu
    norm_num at hu
  have hAn (p : X) : ‖(A p).comp (P p)‖ ≠ 0 := by
    obtain ⟨u,hu,hPu,hline⟩ := hrank p
    rw [jm_rankOne_comp_norm _ _ _ hu hline]
    refine mul_ne_zero ?_ (hPn p)
    intro h
    have h := jm_wedge_injective (A p) (hdet p) (norm_eq_zero.mp h)
    rw [h,norm_zero] at hu
    norm_num at hu
  have hn : Continuous (fun p => ‖(A p).comp (P p)‖) :=
    (hA.clm_comp hP).norm
  apply continuous_iff_continuousAt.mpr
  intro p
  change ContinuousAt (Real.log ∘ (fun x => ‖(A x).comp (P x)‖ / ‖P x‖)) p
  exact ContinuousAt.comp (f := fun x : X => ‖(A x).comp (P x)‖ / ‖P x‖)
    (Real.continuousAt_log (div_ne_zero (hAn p) (hPn p)))
    ((hn.div hP.norm hPn).continuousAt (x := p))

/-- The ordered continuous-linear operator cocycle product. -/
def jmProjectedProduct {X : Type*} (A : X → JMStateOperator) (σ : X → X) :
    ℕ → X → JMStateOperator
  | 0, _ => ContinuousLinearMap.id ℂ (ℂ × ℂ)
  | n+1, p => (A (σ^[n] p)).comp (jmProjectedProduct A σ n p)

private theorem jmProjectedProduct_continuous {X : Type*} [TopologicalSpace X]
    (A : X → JMStateOperator) (σ : X → X) (hA : Continuous A) (hσ : Continuous σ)
    (n : ℕ) : Continuous (jmProjectedProduct A σ n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => exact (hA.comp (hσ.iterate n)).clm_comp ih

private theorem jmProjectedProduct_wedge {X : Type*}
    (A : X → JMStateOperator) (σ : X → X)
    (hdet : ∀ p x y, jmWedge (A p x) (A p y) = jmWedge x y)
    (N : ℕ) (p : X) (x y : ℂ × ℂ) :
    jmWedge (jmProjectedProduct A σ N p x) (jmProjectedProduct A σ N p y) =
      jmWedge x y := by
  induction N with
  | zero => rfl
  | succ n ih => exact (hdet _ _ _).trans ih

private theorem jmProjectedProduct_line {X : Type*}
    (A P : X → JMStateOperator) (σ : X → X)
    (hrank : ∀ p, jmRankOneProjection (P p))
    (hdet : ∀ p x y, jmWedge (A p x) (A p y) = jmWedge x y)
    (hAP : ∀ p z, P (σ p) (A p z) = A p (P p z))
    (N : ℕ) (p : X) (u : ℂ × ℂ) (hu : P p u = u) :
    P (σ^[N] p) (jmProjectedProduct A σ N p u) = jmProjectedProduct A σ N p u ∧
    ‖jmProjectedProduct A σ N p u‖ =
      Real.exp (∑ j ∈ range N, jmProjectedLineLog (A (σ^[j] p)) (P (σ^[j] p))) * ‖u‖ := by
  induction N with
  | zero => exact ⟨hu,by simp [jmProjectedProduct]⟩
  | succ n ih =>
    let q := σ^[n] p
    let w := jmProjectedProduct A σ n p u
    change P (σ^[n+1] p) (A q w) = A q w ∧ ‖A q w‖ = _
    rw [Function.iterate_succ_apply', hAP, ih.1]
    refine ⟨rfl,?_⟩
    obtain ⟨v,hv,hPv,hspan⟩ := hrank q
    obtain ⟨c,hc⟩ := hspan w
    rw [ih.1] at hc
    change w = c • v at hc
    have hnv : 0 < ‖A q v‖ := by
      apply norm_pos_iff.mpr
      intro h
      have hvz := jm_wedge_injective (A q) (hdet q) h
      rw [hvz,norm_zero] at hv
      norm_num at hv
    have hrate : ‖A q w‖ = Real.exp (jmProjectedLineLog (A q) (P q)) * ‖w‖ := by
      rw [jmProjectedLineLog_apply _ _ (hrank q) v hv hPv,Real.exp_log hnv,hc,
        map_smul,norm_smul,norm_smul,hv,mul_one,mul_comm]
    rw [hrate,sum_range_succ,Real.exp_add,ih.2]
    ring

private theorem jmProjectedProduct_norm_le {X : Type*}
    (A P Q : X → JMStateOperator) (σ : X → X)
    (hP : ∀ p, jmRankOneProjection (P p)) (hQ : ∀ p, jmRankOneProjection (Q p))
    (hdet : ∀ p x y, jmWedge (A p x) (A p y) = jmWedge x y)
    (hAP : ∀ p z, P (σ p) (A p z) = A p (P p z))
    (hAQ : ∀ p z, Q (σ p) (A p z) = A p (Q p z))
    (hPQ : ∀ p z, P p z + Q p z = z)
    (N : ℕ) (p : X) :
    ‖jmProjectedProduct A σ N p‖ ≤
      Real.exp (∑ j ∈ range N, jmProjectedLineLog (A (σ^[j] p)) (P (σ^[j] p))) * ‖P p‖ +
      Real.exp (∑ j ∈ range N, jmProjectedLineLog (A (σ^[j] p)) (Q (σ^[j] p))) * ‖Q p‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  have hPP : P p (P p z) = P p z := by
    obtain ⟨u,_,hu,hs⟩ := hP p
    obtain ⟨c,hc⟩ := hs z
    nth_rw 1 [hc]
    rw [map_smul,hu,← hc]
  have hQQ : Q p (Q p z) = Q p z := by
    obtain ⟨u,_,hu,hs⟩ := hQ p
    obtain ⟨c,hc⟩ := hs z
    nth_rw 1 [hc]
    rw [map_smul,hu,← hc]
  have hp := (jmProjectedProduct_line A P σ hP hdet hAP N p (P p z) hPP).2
  have hq := (jmProjectedProduct_line A Q σ hQ hdet hAQ N p (Q p z) hQQ).2
  let G := jmProjectedProduct A σ N p
  change ‖G z‖ ≤ _
  nth_rw 1 [← hPQ p z]
  rw [map_add]
  refine (norm_add_le _ _).trans ?_
  change ‖jmProjectedProduct A σ N p (P p z)‖ +
    ‖jmProjectedProduct A σ N p (Q p z)‖ ≤ _
  rw [hp,hq,add_mul,mul_assoc,mul_assoc]
  exact add_le_add
    (mul_le_mul_of_nonneg_left ((P p).le_opNorm z) (Real.exp_pos _).le)
    (mul_le_mul_of_nonneg_left ((Q p).le_opNorm z) (Real.exp_pos _).le)

section Circle

variable {T : ℝ} [Fact (0 < T)]

/-- Full finite-time normalized mean growth in the operator norm on solution states. -/
def jmProjectedLogMean (A : AddCircle T → JMStateOperator)
    (σ : AddCircle T → AddCircle T) (N : ℕ) : ℝ :=
  (∫ p, Real.log ‖jmProjectedProduct A σ N p‖ ∂AddCircle.haarAddCircle) / (N : ℝ)

private theorem jmProjectedProduct_norm_pos {X : Type*}
    (A : X → JMStateOperator) (σ : X → X)
    (hdet : ∀ p x y, jmWedge (A p x) (A p y) = jmWedge x y)
    (N : ℕ) (p : X) : 0 < ‖jmProjectedProduct A σ N p‖ := by
  apply norm_pos_iff.mpr
  intro hz
  have h := jmProjectedProduct_wedge A σ hdet N p (1,0) (0,1)
  rw [hz] at h
  norm_num [jmWedge] at h

/-- Positive full Lyapunov exponent forces a positive Haar mean on one invariant line. -/
theorem jmProjectedLineLog_one_mean_pos (a : ℝ) (ha : Irrational (a/T))
    (A P Q : AddCircle T → JMStateOperator)
    (hA : Continuous A) (hPc : Continuous P) (hQc : Continuous Q)
    (hP : ∀ p, jmRankOneProjection (P p)) (hQ : ∀ p, jmRankOneProjection (Q p))
    (hdet : ∀ p x y, jmWedge (A p x) (A p y) = jmWedge x y)
    (hAP : ∀ p z, P (p+(a : AddCircle T)) (A p z) = A p (P p z))
    (hAQ : ∀ p z, Q (p+(a : AddCircle T)) (A p z) = A p (Q p z))
    (hPQ : ∀ p z, P p z + Q p z = z)
    (L : ℝ) (hL : 0 < L)
    (hlim : Tendsto (jmProjectedLogMean A (fun p => p+(a : AddCircle T)))
      atTop (𝓝 L)) :
    (0 < ∫ p, jmProjectedLineLog (A p) (P p) ∂AddCircle.haarAddCircle) ∨
    (0 < ∫ p, jmProjectedLineLog (A p) (Q p) ∂AddCircle.haarAddCircle) := by
  by_contra! hn
  let σ (p : AddCircle T) := p+(a : AddCircle T)
  let f (p : AddCircle T) := jmProjectedLineLog (A p) (P p)
  let g (p : AddCircle T) := jmProjectedLineLog (A p) (Q p)
  have hfc : Continuous f := jmProjectedLineLog_continuous A P hA hPc hdet hP
  have hgc : Continuous g := jmProjectedLineLog_continuous A Q hA hQc hdet hQ
  obtain ⟨N₁,h₁⟩ := jm_uniform_rotation_average_real a ha f hfc (L/4) (by positivity)
  obtain ⟨N₂,h₂⟩ := jm_uniform_rotation_average_real a ha g hgc (L/4) (by positivity)
  obtain ⟨KP,hKP⟩ := (isCompact_range hPc.norm).bddAbove
  obtain ⟨KQ,hKQ⟩ := (isCompact_range hQc.norm).bddAbove
  let K := max (1 : ℝ) (max KP KQ)
  have hK : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  have hPnorm (p : AddCircle T) : ‖P p‖ ≤ K :=
    (hKP ⟨p,rfl⟩).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hQnorm (p : AddCircle T) : ‖Q p‖ ≤ K :=
    (hKQ ⟨p,rfl⟩).trans ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨N₃,h₃⟩ := eventually_atTop.mp ((tendsto_order.mp hlim).1 (L/2) (by linarith))
  obtain ⟨N₄,h₄⟩ := exists_nat_gt (Real.log (2*K)/(L/4))
  let N := max (max 1 N₁) (max N₂ (max N₃ N₄))
  have hN₁ : N₁ ≤ N := (le_max_right _ _).trans (le_max_left _ _)
  have hN₂ : N₂ ≤ N := (le_max_left _ _).trans (le_max_right _ _)
  have hN₃ : N₃ ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hN₄ : N₄ ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hN : (0 : ℝ) < N := by
    exact_mod_cast zero_lt_one.trans_le ((le_max_left _ _).trans (le_max_left _ _))
  let b := (L/4)*(N : ℝ)
  have hsmall : Real.log (2*K) < b := by
    have hh := (div_lt_iff₀ (show 0 < L/4 by positivity)).mp h₄
    have hh' : (N₄ : ℝ) ≤ N := by exact_mod_cast hN₄
    dsimp only [b]
    nlinarith
  have hfN (p : AddCircle T) : ∑ j ∈ range N, f (σ^[j] p) ≤ b := by
    apply (div_le_iff₀ hN).mp
    have hh := (abs_le.mp (h₁ p N hN₁)).2
    have hz : (∫ p, f p ∂AddCircle.haarAddCircle) ≤ 0 := hn.1
    change (∑ j ∈ range N, f (σ^[j] p)) / (N : ℝ) - _ ≤ _ at hh
    linarith
  have hgN (p : AddCircle T) : ∑ j ∈ range N, g (σ^[j] p) ≤ b := by
    apply (div_le_iff₀ hN).mp
    have hh := (abs_le.mp (h₂ p N hN₂)).2
    have hz : (∫ p, g p ∂AddCircle.haarAddCircle) ≤ 0 := hn.2
    change (∑ j ∈ range N, g (σ^[j] p)) / (N : ℝ) - _ ≤ _ at hh
    linarith
  have hnorm (p : AddCircle T) : ‖jmProjectedProduct A σ N p‖ ≤ (2*K)*Real.exp b := by
    refine (jmProjectedProduct_norm_le A P Q σ hP hQ hdet hAP hAQ hPQ N p).trans ?_
    calc
      _ ≤ Real.exp b * K + Real.exp b * K :=
        add_le_add (mul_le_mul (Real.exp_le_exp.mpr (hfN p)) (hPnorm p) (norm_nonneg _) (Real.exp_pos _).le)
          (mul_le_mul (Real.exp_le_exp.mpr (hgN p)) (hQnorm p) (norm_nonneg _) (Real.exp_pos _).le)
      _ = _ := by ring
  have hlog (p : AddCircle T) : Real.log ‖jmProjectedProduct A σ N p‖ ≤ Real.log (2*K)+b := by
    have hh := Real.log_le_log (jmProjectedProduct_norm_pos A σ hdet N p) (hnorm p)
    rwa [Real.log_mul (by positivity) (Real.exp_pos _).ne',Real.log_exp] at hh
  have hcont : Continuous (fun p => Real.log ‖jmProjectedProduct A σ N p‖) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    have hh := (jmProjectedProduct_continuous A σ hA (continuous_id.add continuous_const) N).norm
    change ContinuousAt (Real.log ∘ (fun x => ‖jmProjectedProduct A σ N x‖)) p
    exact ContinuousAt.comp (f := fun x => ‖jmProjectedProduct A σ N x‖)
      (Real.continuousAt_log (jmProjectedProduct_norm_pos A σ hdet N p).ne') hh.continuousAt
  have hI := hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    (μ := (AddCircle.haarAddCircle : Measure (AddCircle T)))
  have hiv := integral_mono hI (integrable_const (Real.log (2*K)+b)) hlog
  rw [integral_const,probReal_univ,one_smul] at hiv
  have hlow : (L/2) * (N : ℝ) <
      ∫ p, Real.log ‖jmProjectedProduct A σ N p‖ ∂AddCircle.haarAddCircle :=
    (lt_div_iff₀ hN).mp (h₃ N hN₃)
  have hb : 2*b = (L/2)*(N : ℝ) := by dsimp [b]; ring
  linarith

/-- A continuous complementary line splitting and a positive full Lyapunov
exponent give explicit two-sided exponential propagators. -/
def jmStepDichotomy_of_positive_full_growth (a : ℝ) (ha : Irrational (a/T))
    (φ : AddCircle T) (A P Q : AddCircle T → JMStateOperator)
    (hA : Continuous A) (hPc : Continuous P) (hQc : Continuous Q)
    (hP : ∀ p, jmRankOneProjection (P p)) (hQ : ∀ p, jmRankOneProjection (Q p))
    (hdet : ∀ p x y, jmWedge (A p x) (A p y) = jmWedge x y)
    (hAP : ∀ p z, P (p+(a : AddCircle T)) (A p z) = A p (P p z))
    (hAQ : ∀ p z, Q (p+(a : AddCircle T)) (A p z) = A p (Q p z))
    (hPQ : ∀ p z, P p z + Q p z = z)
    (L : ℝ) (hL : 0 < L)
    (hlim : Tendsto (jmProjectedLogMean A (fun p => p+(a : AddCircle T)))
      atTop (𝓝 L)) :
    JMStepDichotomy (fun n : ℤ => A (φ+n • (a : AddCircle T))) := by
  have hmean := jmProjectedLineLog_one_mean_pos a ha A P Q hA hPc hQc hP hQ hdet
    hAP hAQ hPQ L hL hlim
  by_cases h : 0 < ∫ p, jmProjectedLineLog (A p) (P p) ∂AddCircle.haarAddCircle
  · exact jmStepDichotomy_of_irrational_phase_split a ha φ (fun p => A p)
      (fun p c z => (A p).map_smul c z) hdet Q P hQ hP (fun p z => by rw [add_comm]; exact hPQ p z)
      hAQ hAP hQc hPc _ (jmProjectedLineLog_continuous A P hA hPc hdet hP)
      (fun p => jmProjectedLineLog_apply (A p) (P p) (hP p)) h
  · exact jmStepDichotomy_of_irrational_phase_split a ha φ (fun p => A p)
      (fun p c z => (A p).map_smul c z) hdet P Q hP hQ hPQ hAP hAQ hPc hQc _
      (jmProjectedLineLog_continuous A Q hA hQc hdet hQ)
      (fun p => jmProjectedLineLog_apply (A p) (Q p) (hQ p)) (hmean.resolve_left h)

end Circle

section MatrixConvention

open scoped Matrix Matrix.Norms.L2Operator
local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)
local notation "U" => EuclideanSpace ℂ (Fin 2)

/-- The fixed coordinate identification, from the Euclidean carrier of
the matrix operator norm to the physical pair of solution-state entries. -/
def jmStateCoordinates : U ≃L[ℂ] ℂ × ℂ :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 2 => ℂ)).trans
    (ContinuousLinearEquiv.finTwoArrow ℂ ℂ)

/-- The action of a transfer matrix in the physical pair coordinates. -/
def jmMatrixStateOperator (M : Matrix (Fin 2) (Fin 2) ℂ) : JMStateOperator :=
  jmStateCoordinates.toContinuousLinearMap.comp
    ((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M).comp
      jmStateCoordinates.symm.toContinuousLinearMap)

theorem jmMatrixStateOperator_apply (M : Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ × ℂ) :
    jmMatrixStateOperator M z = ((M *ᵥ ![z.1,z.2]) 0,(M *ᵥ ![z.1,z.2]) 1) := by
  let w : U := jmStateCoordinates.symm z
  have hw : w.ofLp = ![z.1,z.2] := by
    funext i
    fin_cases i <;> rfl
  change (((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M) w).ofLp 0,
    ((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M) w).ofLp 1) = _
  rw [Matrix.ofLp_toEuclideanCLM,hw]

private theorem jmMatrixStateOperator_mul (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    jmMatrixStateOperator (M*N) =
      (jmMatrixStateOperator M).comp (jmMatrixStateOperator N) := by
  apply ContinuousLinearMap.ext
  intro z
  unfold jmMatrixStateOperator
  rw [map_mul]
  simp [mul_apply_eq_comp]

private theorem jmMatrixStateOperator_one :
    jmMatrixStateOperator 1 = ContinuousLinearMap.id ℂ (ℂ × ℂ) := by
  apply ContinuousLinearMap.ext
  intro z
  unfold jmMatrixStateOperator
  rw [map_one]
  simp

private theorem jmMatrixStateOperator_product (A : JacobiCocycle)
    (ω : AddCircle PhasePeriod) (n : ℕ) (p : AddCircle PhasePeriod) :
    jmProjectedProduct (fun x => jmMatrixStateOperator (A x)) (fun x => x+ω) n p =
      jmMatrixStateOperator (jacobiCocycleProduct A ω n p) := by
  have hrot (n : ℕ) : (fun x : AddCircle PhasePeriod => x+ω)^[n] p = p+n • ω := by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply',ih,succ_nsmul,add_assoc]
  induction n with
  | zero => exact jmMatrixStateOperator_one.symm
  | succ n ih =>
    simp only [jmProjectedProduct,jacobiCocycleProduct,hrot,ih,jmMatrixStateOperator_mul]

private def jmMatrixStateNormConstant : ℝ :=
  max 1 (‖jmStateCoordinates.toContinuousLinearMap‖ *
    ‖jmStateCoordinates.symm.toContinuousLinearMap‖)

private theorem jmMatrixStateNormConstant_pos : 0 < jmMatrixStateNormConstant :=
  zero_lt_one.trans_le (le_max_left _ _)

/-- The Euclidean matrix operator norm and the physical pair operator norm
are equivalent with a fixed constant, independently of word length. -/
theorem jmMatrixStateOperator_norm_compare (M : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖jmMatrixStateOperator M‖ ≤ jmMatrixStateNormConstant * ‖M‖ ∧
    ‖M‖ ≤ jmMatrixStateNormConstant * ‖jmMatrixStateOperator M‖ := by
  let e := jmStateCoordinates
  let N := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M
  let B := jmMatrixStateOperator M
  have hN : ‖M‖ = ‖N‖ := rfl
  have he : N = e.symm.toContinuousLinearMap.comp (B.comp e.toContinuousLinearMap) := by
    apply ContinuousLinearMap.ext
    intro z
    change N z = e.symm (e (N (e.symm (e z))))
    simp
  constructor
  · rw [hN]
    change ‖e.toContinuousLinearMap.comp (N.comp e.symm.toContinuousLinearMap)‖ ≤ _
    calc
      _ ≤ ‖e.toContinuousLinearMap‖ * ‖N.comp e.symm.toContinuousLinearMap‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖e.toContinuousLinearMap‖ * (‖N‖ * ‖e.symm.toContinuousLinearMap‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ = (‖e.toContinuousLinearMap‖*‖e.symm.toContinuousLinearMap‖)*‖N‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  · rw [hN,he]
    calc
      _ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖B.comp e.toContinuousLinearMap‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖e.symm.toContinuousLinearMap‖ * (‖B‖ * ‖e.toContinuousLinearMap‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ = (‖e.toContinuousLinearMap‖*‖e.symm.toContinuousLinearMap‖)*‖B‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

theorem jmMatrixStateOperator_continuous :
    Continuous jmMatrixStateOperator := by
  let f : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] JMStateOperator :=
    { toFun := jmMatrixStateOperator
      map_add' := by
        intro M N
        unfold jmMatrixStateOperator
        rw [map_add,ContinuousLinearMap.add_comp,ContinuousLinearMap.comp_add]
      map_smul' := by
        intro c M
        unfold jmMatrixStateOperator
        rw [map_smul,ContinuousLinearMap.smul_comp,ContinuousLinearMap.comp_smul]
        rfl }
  exact (f.mkContinuous jmMatrixStateNormConstant (fun M =>
    (jmMatrixStateOperator_norm_compare M).1)).continuous

theorem jmMatrixStateOperator_wedge (M : Matrix (Fin 2) (Fin 2) ℂ)
    (hM : M.det = 1) (x y : ℂ × ℂ) :
    jmWedge (jmMatrixStateOperator M x) (jmMatrixStateOperator M y) =
      jmWedge x y := by
  rw [jmMatrixStateOperator_apply,jmMatrixStateOperator_apply]
  calc
    _ = M.det * jmWedge x y := by
      simp only [jmWedge,Matrix.mulVec,dotProduct,Fin.sum_univ_two,
        Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.det_fin_two]
      ring
    _ = _ := by rw [hM,one_mul]

/-- Changing from the L² matrix norm to physical state-pair coordinates does
not change the Lyapunov limit. Conjugation introduces only a bounded difference
of unnormalized logarithms, divided by the word length. -/
theorem jmMatrixStateOperator_lyapunov (A : JacobiCocycle) (ω : AddCircle PhasePeriod)
    (hA : Continuous A) (hdet : ∀ p, (A p).det = 1) :
    Tendsto (jmProjectedLogMean (fun p => jmMatrixStateOperator (A p))
      (fun p => p+ω)) atTop (𝓝 (cocycleLyapunov A ω)) := by
  let B (p : AddCircle PhasePeriod) := jmMatrixStateOperator (A p)
  let σ (p : AddCircle PhasePeriod) := p+ω
  let K := jmMatrixStateNormConstant
  have hK : 0 < K := jmMatrixStateNormConstant_pos
  have hBd (p : AddCircle PhasePeriod) (x y : ℂ × ℂ) :
      jmWedge (B p x) (B p y) = jmWedge x y :=
    jmMatrixStateOperator_wedge (A p) (hdet p) x y
  have hB : Continuous B := jmMatrixStateOperator_continuous.comp hA
  have ha : ∀ᵐ p ∂μ₀, (A p).det ≠ 0 := Eventually.of_forall (by simp [hdet])
  have hi : Integrable (fun p => Real.log ‖(A p).det‖) μ₀ := by simp [hdet]
  let f (N : ℕ) := jacobiCocycleLogMean A ω N / (N : ℝ)
  let g := jmProjectedLogMean B σ
  have hf : Tendsto f atTop (𝓝 (cocycleLyapunov A ω)) :=
    tendsto_nhds_limUnder (shiftedCocycle_growth_limit A ω hA ha hi)
  have hdiff (N : ℕ) (hN : 0 < N) : |g N-f N| ≤ Real.log K/(N : ℝ) := by
    let F (p : AddCircle PhasePeriod) := Real.log ‖jmProjectedProduct B σ N p‖
    let G (p : AddCircle PhasePeriod) := Real.log ‖jacobiCocycleProduct A ω N p‖
    have hpoint (p : AddCircle PhasePeriod) : |F p-G p| ≤ Real.log K := by
      have hpos := jmProjectedProduct_norm_pos B σ hBd N p
      have hMdet : (jacobiCocycleProduct A ω N p).det = 1 := by
        rw [jacobiCocycleProduct_det]; simp [hdet]
      have hMpos : 0 < ‖jacobiCocycleProduct A ω N p‖ := by
        apply norm_pos_iff.mpr
        intro hh
        rw [hh,Matrix.det_zero] at hMdet
        norm_num at hMdet
      have hcmp := jmMatrixStateOperator_norm_compare (jacobiCocycleProduct A ω N p)
      have hp := jmMatrixStateOperator_product A ω N p
      change jmProjectedProduct B σ N p = _ at hp
      rw [← hp] at hcmp
      have h₁ := Real.log_le_log hpos hcmp.1
      have h₂ := Real.log_le_log hMpos hcmp.2
      change _ ≤ Real.log (K * ‖jacobiCocycleProduct A ω N p‖) at h₁
      change _ ≤ Real.log (K * ‖jmProjectedProduct B σ N p‖) at h₂
      rw [Real.log_mul hK.ne' hMpos.ne'] at h₁
      rw [Real.log_mul hK.ne' hpos.ne'] at h₂
      exact abs_le.mpr ⟨by dsimp [F,G]; linarith, by dsimp [F,G]; linarith⟩
    have hFc : Continuous F := by
      have hc := (jmProjectedProduct_continuous B σ hB (continuous_id.add continuous_const) N).norm
      exact hc.log (fun p => (jmProjectedProduct_norm_pos B σ hBd N p).ne')
    have hFi : Integrable F μ₀ := hFc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hGi : Integrable G μ₀ := jacobiCocycleProduct_log_norm_integrable A ω hA ha hi N
    have hin : |(∫ p, F p ∂μ₀)-(∫ p, G p ∂μ₀)| ≤ Real.log K := by
      rw [← integral_sub hFi hGi]
      simpa only [Real.norm_eq_abs,probReal_univ,mul_one] using
        (norm_integral_le_of_norm_le_const (μ := μ₀) (f := fun p => F p-G p)
          (Eventually.of_forall (fun p => by simpa only [Real.norm_eq_abs] using hpoint p)))
    have hNR : 0 < (N : ℝ) := by exact_mod_cast hN
    change |(∫ p, F p ∂μ₀)/(N : ℝ)-(∫ p, G p ∂μ₀)/(N : ℝ)| ≤ _
    rw [← sub_div,abs_div,abs_of_pos hNR]
    exact div_le_div_of_nonneg_right hin hNR.le
  have hv : Tendsto (fun N : ℕ => Real.log K/(N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (show Tendsto (fun N => f N - Real.log K/(N : ℝ)) atTop _ by simpa using hf.sub hv)
    (show Tendsto (fun N => f N + Real.log K/(N : ℝ)) atTop _ by simpa using hf.add hv)
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    have h := (abs_le.mp (hdiff N hN)).1
    change f N - _ ≤ g N
    linarith
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    have h := (abs_le.mp (hdiff N hN)).2
    change g N ≤ f N + _
    linarith

/-- The matrix convention used for the normalized Jacobi Lyapunov
exponent feeds directly into the state-pair dichotomy. -/
def jmStepDichotomy_of_positive_cocycleLyapunov
    (a : ℝ) (ha : Irrational (a/PhasePeriod)) (φ : AddCircle PhasePeriod)
    (A : JacobiCocycle) (hA : Continuous A) (hdet : ∀ p, (A p).det = 1)
    (P Q : AddCircle PhasePeriod → JMStateOperator)
    (hPc : Continuous P) (hQc : Continuous Q)
    (hP : ∀ p, jmRankOneProjection (P p)) (hQ : ∀ p, jmRankOneProjection (Q p))
    (hAP : ∀ p z, P (p+(a : AddCircle PhasePeriod)) (jmMatrixStateOperator (A p) z) =
      jmMatrixStateOperator (A p) (P p z))
    (hAQ : ∀ p z, Q (p+(a : AddCircle PhasePeriod)) (jmMatrixStateOperator (A p) z) =
      jmMatrixStateOperator (A p) (Q p z))
    (hPQ : ∀ p z, P p z + Q p z = z)
    (hL : 0 < cocycleLyapunov A (a : AddCircle PhasePeriod)) :
    JMStepDichotomy (fun n : ℤ =>
      jmMatrixStateOperator (A (φ+n • (a : AddCircle PhasePeriod)))) :=
  jmStepDichotomy_of_positive_full_growth a ha φ
    (fun p => jmMatrixStateOperator (A p)) P Q
    (jmMatrixStateOperator_continuous.comp hA) hPc hQc hP hQ
    (fun p => jmMatrixStateOperator_wedge (A p) (hdet p))
    hAP hAQ hPQ _ hL (jmMatrixStateOperator_lyapunov A (a : AddCircle PhasePeriod) hA hdet)

end MatrixConvention
end ExtendedHarper
