import ExtendedHarper.HarmonicMajorant
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Algebra.GelfandFormula

/-! The differentiated, absolutely controlled guarded walk expansion in §3.1. -/

noncomputable section

namespace ExtendedHarper

open Filter Set Topology
open scoped Matrix.Norms.Operator

variable {I : Type*} [Fintype I] [DecidableEq I]

private abbrev Mat (I : Type*) := Matrix I I ℂ

-- Use the operator norm topology explicitly, including for the tsum
-- and derivative typeclasses on a concrete guarded finite index set.
local instance guardedOperatorTopology : TopologicalSpace (Mat I) :=
  (Matrix.linftyOpSeminormedAddCommGroup (m := I) (n := I) (α := ℂ)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
local instance guardedOperatorUniformity : UniformSpace (Mat I) :=
  (Matrix.linftyOpSeminormedAddCommGroup (m := I) (n := I) (α := ℂ)).toPseudoMetricSpace.toUniformSpace


private def inverseWalkDerivative {A : Type*} [Ring A] (B P : A) : ℕ → A
  | 0 => -(B*B)
  | n+1 => -(B*P)*(P^n*B) + P*inverseWalkDerivative B P n

private theorem norm_matrix_pow_le (A : Mat I) (n : ℕ) : ‖A^n‖ ≤ ‖A‖^n := by
  induction n with
  | zero =>
    simp only [pow_zero, Matrix.linfty_opNorm_def]
    exact_mod_cast (Finset.sup_le (fun i _ => by
      simp only [Matrix.one_apply,apply_ite nnnorm, nnnorm_one, nnnorm_zero]
      rw [Finset.sum_ite_eq]; simp))
  | succ n ih =>
    rw [pow_succ,pow_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg _))

private theorem inverseWalk_term_bound (B P : Mat I) {U q : ℝ}
    (hb : ‖B‖ ≤ U) (hp : ‖P‖ ≤ q) (n : ℕ) :
    ‖P^n*B‖ ≤ q^n*U :=
  (norm_mul_le _ _).trans
    (mul_le_mul ((norm_matrix_pow_le P n).trans
      (pow_le_pow_left₀ (norm_nonneg _) hp _)) hb (norm_nonneg _) (pow_nonneg ((norm_nonneg P).trans hp) _))

private theorem inverseWalk_derivative_bound (B P : Mat I) {U q : ℝ}
    (hb : ‖B‖ ≤ U) (hp : ‖P‖ ≤ q) (n : ℕ) :
    ‖inverseWalkDerivative B P n‖ ≤ ((n : ℝ)+1) * U^2 * q^n := by
  have hU := (norm_nonneg B).trans hb
  have hq := (norm_nonneg P).trans hp
  induction n with
  | zero =>
    simp only [inverseWalkDerivative,norm_neg,Nat.cast_zero,zero_add,one_mul,pow_zero,mul_one,pow_two]
    exact (norm_mul_le _ _).trans (mul_le_mul hb hb (norm_nonneg _) hU)
  | succ n ih =>
    have hbp : ‖B*P‖ ≤ U*q :=
      (norm_mul_le _ _).trans (mul_le_mul hb hp (norm_nonneg _) hU)
    calc
      ‖inverseWalkDerivative B P (n+1)‖
          ≤ ‖-(B*P)*(P^n*B)‖ + ‖P*inverseWalkDerivative B P n‖ := norm_add_le _ _
      _ ≤ (U*q)*(q^n*U) + q*(((n : ℝ)+1)*U^2*q^n) := by
        apply add_le_add
        · simp only [neg_mul,norm_neg]
          exact (norm_mul_le _ _).trans
            (mul_le_mul hbp (inverseWalk_term_bound B P hb hp n) (norm_nonneg _) (by positivity))
        · exact (norm_mul_le _ _).trans (mul_le_mul hp ih (norm_nonneg _) hq)
      _ = (((n+1 : ℕ) : ℝ)+1) * U^2 * q^(n+1) := by push_cast; rw [pow_succ]; ring

private theorem inverseWalk_hasDerivAt {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (B : ℝ → A) (D : A) (e : ℝ)
    (hb : HasDerivAt B (-(B e*B e)) e) (n : ℕ) :
    HasDerivAt (fun x => (B x*D)^n*B x) (inverseWalkDerivative (B e) (B e*D) n) e := by
  induction n with
  | zero => simpa only [pow_zero,one_mul,inverseWalkDerivative] using hb
  | succ n ih =>
    have hp : HasDerivAt (F := A) (fun x => B x*D) (-(B e*(B e*D))) e := by
      simpa only [neg_mul,mul_assoc] using hb.mul_const D
    convert hp.mul ih using 1
    · funext x
      simp only [Pi.mul_apply, pow_succ', mul_assoc]
    · rfl

private theorem absWalk_term_summable (B P : Mat I) (hp : ‖P‖ < 1) :
    Summable (fun n : ℕ => P^n*B) := by
  apply Summable.of_norm_bounded (g := fun n => ‖absoluteHarmonicEntries P ^ n‖*‖B‖)
  · exact ((absolute_harmonic_geometric_summable P hp).norm).mul_right _
  · intro n
    refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [Matrix.linfty_opNorm_def, Matrix.linfty_opNorm_def, NNReal.coe_le_coe]
    apply Finset.sup_le
    intro i hi
    apply le_trans _ (Finset.le_sup (f := fun j =>
      ∑ k, ‖(absoluteHarmonicEntries P ^ n) j k‖₊) hi)
    apply Finset.sum_le_sum
    intro j _
    exact_mod_cast (norm_harmonic_power_entry_le P n i j).trans (le_abs_self _)

private theorem summable_derivative_majorant (U : ℝ) :
    Summable (fun n : ℕ => ((n : ℝ)+1)*U^2*(1/2 : ℝ)^n) := by
  have hq : ‖(1/2 : ℝ)‖ < 1 := by norm_num
  have h := (summable_pow_mul_geometric_of_norm_lt_one 1 hq).add
    (summable_geometric_of_norm_lt_one hq)
  refine (h.mul_left (U^2)).congr ?_
  intro n
  simp only [pow_one]
  ring

/-- Termwise differentiation of the guarded expansion, with a single
summable bound throughout the open energy interval. -/
theorem guardedWalk_hasDerivAt_series (B : ℝ → Mat I) (D : Mat I) (S : Set ℝ)
    (hS : IsOpen S) (hSc : Convex ℝ S) {U e : ℝ} (he : e ∈ S)
    (hB : ∀ x ∈ S, HasDerivAt B (-(B x*B x)) x)
    (hU : ∀ x ∈ S, ‖B x‖ ≤ U)
    (hP : ∀ x ∈ S, ‖B x*D‖ ≤ (1/2 : ℝ)) :
    HasDerivAt (fun x => ∑' n : ℕ, (B x*D)^n*B x)
      (∑' n : ℕ, inverseWalkDerivative (B e) (B e*D) n) e ∧
      ‖(∑' n : ℕ, inverseWalkDerivative (B e) (B e*D) n)‖ ≤
        ∑' n : ℕ, ((n : ℝ)+1)*U^2*(1/2 : ℝ)^n := by
  have hsum := summable_derivative_majorant U
  have hbd (n : ℕ) (x : ℝ) (hx : x ∈ S) :=
    inverseWalk_derivative_bound (B x) (B x*D) (hU x hx) (hP x hx) n
  exact ⟨hasDerivAt_tsum_of_isPreconnected hsum hS hSc.isPreconnected
      (fun n x hx => inverseWalk_hasDerivAt B D x (hB x hx) n) hbd he
      (absWalk_term_summable (B e) (B e*D) ((hP e he).trans_lt (by norm_num))) he,
    (norm_tsum_le_tsum_norm (Summable.of_norm_bounded hsum (fun n => hbd n e he)).norm).trans <|
      (Summable.of_norm_bounded hsum (fun n => hbd n e he)).norm.tsum_le_tsum
        (fun n => hbd n e he) hsum⟩

/-- On a single rectangular neighbourhood of the resonance, the actual
guarded inverse is the absolutely converging walk sum and its energy
derivative is uniformly controlled by the differentiated majorants. -/
theorem guardedDetuning_derivative_near (α : ℝ) (hα : Irrational α) (R : ℤ)
    (h : ℕ) (C D x y : ℝ) (hC : C ≠ 0) :
    let w := Real.pi*α
    let E₀ := rowFreeEnergy w R h C 0
    ∃ ρ U : ℝ, 0 < ρ ∧ 0 ≤ U ∧ ∀ s ∈ Metric.ball (0 : ℝ) ρ,
      ∀ E ∈ Metric.ball E₀ ρ,
        let G := fun e => Ring.inverse (interiorDetuning w R h C D x y e s)
        DifferentiableAt ℝ G E ∧ ‖deriv G E‖ ≤ U := by
  dsimp only
  let w := Real.pi*α
  let E₀ := rowFreeEnergy w R h C 0
  let T (e s : ℝ) := interiorDetuning w R h C D x y e s
  let B (e : ℝ) := Ring.inverse (T e 0)
  let L (s : ℝ) := interiorHarmonicMatrix w R h C D x y s -
    interiorHarmonicMatrix w R h C D x y 0
  let U := ‖B E₀‖+1
  let bound := ∑' n : ℕ, ((n : ℝ)+1)*U^2*(1/2 : ℝ)^n
  have hTalg (e : ℝ) : T e 0 = algebraMap ℝ (Mat (HarmonicInterior h)) e -
      interiorHarmonicMatrix w R h C D x y 0 := by
    rw [Algebra.algebraMap_eq_smul_one]
    rfl
  have hcontT : Continuous (fun e => T e 0) := by
    simp_rw [hTalg]
    exact (continuous_algebraMap ℝ (Mat (HarmonicInterior h))).sub continuous_const
  obtain ⟨b,hb⟩ := interiorDetuning_isUnit_at_resonance α hα R h C D x y hC
  have hcontB : ContinuousAt B E₀ := by
    have hh : ContinuousAt (fun A : Mat (HarmonicInterior h) => Ring.inverse A) (T E₀ 0) := by
      change ContinuousAt Ring.inverse (T E₀ 0)
      rw [← show (b : Mat (HarmonicInterior h)) = T E₀ 0 from hb]
      exact NormedRing.inverse_continuousAt b
    change ContinuousAt ((fun M : Mat (HarmonicInterior h) => Ring.inverse M) ∘ (fun e : ℝ => T e 0)) E₀
    exact ContinuousAt.comp (x := E₀) hh hcontT.continuousAt
  have hballB : ∀ᶠ e in 𝓝 E₀, ‖B e‖ ≤ U :=
    (hcontB.norm.eventually (Iio_mem_nhds (show ‖B E₀‖ < U by dsimp [U]; linarith))).mono
      (fun e he => (show ‖B e‖ < U from he).le)
  obtain ⟨r₁,hr₁,h₁⟩ := Metric.eventually_nhds_iff_ball.mp hballB
  obtain ⟨r₂,hr₂,h₂⟩ := Metric.eventually_nhds_iff_ball.mp
    (interior_detuning_neumann α hα R h C D x y hC)
  let ρ := min r₁ r₂
  let S := Metric.ball E₀ ρ
  have hρ : 0 < ρ := lt_min hr₁ hr₂
  have hB (E : ℝ) (he : E ∈ S) : ‖B E‖ ≤ U :=
    h₁ E (Metric.ball_subset_ball (min_le_left _ _) he)
  have hnear (s : ℝ) (hs : s ∈ Metric.ball (0:ℝ) ρ) (E : ℝ) (he : E ∈ S) :
      IsUnit (T E 0) ∧ ‖B E*L s‖ < (1:ℝ)/2 ∧
        Ring.inverse (T E s) = (∑' n : ℕ, (B E*L s)^n)*B E := by
    apply h₂ (E,s)
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨(Metric.mem_ball.mp he).trans_le (min_le_right _ _),
      (Metric.mem_ball.mp hs).trans_le (min_le_right _ _)⟩
  have hDB (s : ℝ) (hs : s ∈ Metric.ball (0:ℝ) ρ) (E : ℝ) (he : E ∈ S) :
      HasDerivAt B (-(B E*B E)) E := by
    let M := interiorHarmonicMatrix w R h C D x y 0
    have hT (e : ℝ) : T e 0 = algebraMap ℝ (Mat (HarmonicInterior h)) e - M := by
      rw [Algebra.algebraMap_eq_smul_one]
      rfl
    have hres : E ∈ resolventSet ℝ M := by
      rw [spectrum.mem_resolventSet_iff, ← hT]
      exact (hnear s hs E he).1
    have hh (e : ℝ) : B e = resolvent M e := by simp only [B,hT,resolvent]
    rw [show B = resolvent M from funext hh]
    simpa only [pow_two] using spectrum.hasDerivAt_resolvent_const_left hres
  refine ⟨ρ,bound,hρ,tsum_nonneg (fun _ => by positivity),?_⟩
  intro s hs E he
  let G := fun e => Ring.inverse (T e s)
  have hcon (e : ℝ) (hh : e ∈ S) :
      (∑' n : ℕ, (B e*L s)^n*B e) = G e := by
    change _ = Ring.inverse (T e s)
    rw [(hnear s hs e hh).2.2]
    exact (summable_geometric_of_norm_lt_one ((hnear s hs e hh).2.1.trans (by norm_num))).tsum_mul_right (B e)
  obtain ⟨hd,hbd⟩ := guardedWalk_hasDerivAt_series B (L s) S Metric.isOpen_ball
    (convex_ball _ _) he (hDB s hs) hB (fun e hh => (hnear s hs e hh).2.1.le)
  have hdG := hd.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
    (Metric.isOpen_ball.mem_nhds he) (fun e hh => (hcon e hh).symm))
  exact ⟨hdG.differentiableAt, hdG.deriv ▸ hbd⟩

/-- The derivative of the absolutely convergent walk expansion bounds
the finite energy difference on the same rectangle. -/
theorem guardedDetuning_energy_difference_near (α : ℝ) (hα : Irrational α) (R : ℤ)
    (h : ℕ) (C D x y : ℝ) (hC : C ≠ 0) :
    let w := Real.pi*α
    let E₀ := rowFreeEnergy w R h C 0
    ∃ ρ U : ℝ, 0 < ρ ∧ 0 ≤ U ∧ ∀ s ∈ Metric.ball (0 : ℝ) ρ,
      ∀ E₁ ∈ Metric.ball E₀ ρ, ∀ E₂ ∈ Metric.ball E₀ ρ,
        let G := fun e => Ring.inverse (interiorDetuning w R h C D x y e s)
        ‖G E₁-G E₂‖ ≤ U*|E₁-E₂| := by
  dsimp only
  obtain ⟨ρ,U,hρ,hU,hD⟩ := guardedDetuning_derivative_near α hα R h C D x y hC
  refine ⟨ρ,U,hρ,hU,?_⟩
  intro s hs E₁ h₁ E₂ h₂
  simpa only [Real.norm_eq_abs] using
    (convex_ball (rowFreeEnergy (Real.pi*α) R h C 0) ρ).norm_image_sub_le_of_norm_deriv_le
      (fun E he => (hD s hs E he).1) (fun E he => (hD s hs E he).2) h₂ h₁

#print axioms guardedDetuning_energy_difference_near
#print axioms guardedDetuning_derivative_near
#print axioms guardedWalk_hasDerivAt_series

end ExtendedHarper
