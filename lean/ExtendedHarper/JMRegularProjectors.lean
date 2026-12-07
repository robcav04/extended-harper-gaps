import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import ExtendedHarper.CocycleLyapunov
import ExtendedHarper.JMTraceRadius
import ExtendedHarper.JMPeriodTrace

/-! Gauge-free periodic projection and expanding-multiplier variation,
following Avila §3.2 (24)–(27). -/

noncomputable section
namespace ExtendedHarper

open Matrix Filter Topology Set
open scoped Matrix Matrix.Norms.L2Operator ENNReal
local notation "PhaseCircle" => AddCircle PhasePeriod

/-- Explicit reciprocal root using the principal square root about 1.
For `‖t‖ > 2`, the square root argument has positive real part. -/
def jmTraceSquareRoot (t : ℂ) : ℂ := (1 - 4 / t^2) ^ ((2 : ℂ)⁻¹)

/-- The expanding multiplier as a single-valued holomorphic branch on
the region `‖t‖>2`. -/
def jmTraceExpandingRoot (t : ℂ) : ℂ := t * (1 + jmTraceSquareRoot t) / 2

private theorem jmTraceSquareRoot_argument_re_pos {t : ℂ} (ht : 2 < ‖t‖) :
    0 < (1 - 4 / t^2).re := by
  have hn : ‖(4 : ℂ)/t^2‖ < 1 := by
    rw [norm_div, norm_pow, Complex.norm_ofNat, div_lt_one (by positivity)]
    nlinarith
  rw [Complex.sub_re, Complex.one_re]
  have hu := Complex.re_le_norm ((4 : ℂ)/t^2)
  linarith

private theorem jmTraceSquareRoot_re_pos {t : ℂ} (ht : 2 < ‖t‖) :
    0 < (jmTraceSquareRoot t).re := by
  let w : ℂ := 1 - 4 / t^2
  have hw : 0 < w.re := jmTraceSquareRoot_argument_re_pos ht
  have hw₀ : w ≠ 0 := by intro h; simp [h] at hw
  have ha := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw))
  have he : (Complex.log w * (2 : ℂ)⁻¹).im = w.arg / 2 := by
    rw [show (2 : ℂ)⁻¹ = ((1/2 : ℝ) : ℂ) by norm_num]
    simp [Complex.mul_im, Complex.log_im, div_eq_mul_inv]
  have hc : 0 < Real.cos ((Complex.log w * (2 : ℂ)⁻¹).im) := by
    rw [he]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [ha.1, Real.pi_pos],
      by linarith [ha.2, Real.pi_pos]⟩
  change 0 < (w ^ ((2 : ℂ)⁻¹)).re
  rw [Complex.cpow_def_of_ne_zero hw₀, Complex.exp_re]
  exact mul_pos (Real.exp_pos _) hc

/-- The branch is differentiable wherever the trace is outside the closed
disk of radius two. -/
theorem jmTraceExpandingRoot_differentiableAt {t : ℂ} (ht : 2 < ‖t‖) :
    DifferentiableAt ℂ jmTraceExpandingRoot t := by
  have ht₀ : t ≠ 0 := by intro h; norm_num [h] at ht
  have hw : (1 - 4 / t^2) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (jmTraceSquareRoot_argument_re_pos ht))
  have harg : DifferentiableAt ℂ (fun z => 1 - 4 / z^2) t :=
    (differentiableAt_const _).sub ((differentiableAt_const _).div (differentiableAt_id.pow 2) (pow_ne_zero _ ht₀))
  unfold jmTraceExpandingRoot jmTraceSquareRoot
  exact (differentiableAt_id.mul ((differentiableAt_const _).add (harg.cpow_const hw))).div_const 2

/-- The second multiplier is its reciprocal, and the chosen branch expands. -/
theorem jmTraceExpandingRoot_spec {t : ℂ} (ht : 2 < ‖t‖) :
    1 < ‖jmTraceExpandingRoot t‖ ∧
      t = jmTraceExpandingRoot t + (jmTraceExpandingRoot t)⁻¹ := by
  let s := jmTraceSquareRoot t
  let u := jmTraceExpandingRoot t
  let v := t * (1 - s) / 2
  have ht₀ : t ≠ 0 := by intro h; norm_num [h] at ht
  have hs : 0 < s.re := jmTraceSquareRoot_re_pos ht
  have hs₂ : s^2 = 1 - 4 / t^2 := Complex.cpow_nat_inv_pow _ (by decide : (2 : ℕ) ≠ 0)
  have huv : u*v = 1 := by
    change (t*(1+s)/2) * (t*(1-s)/2) = 1
    calc
      _ = (t^2)*(1-s^2)/4 := by ring
      _ = 1 := by rw [hs₂]; field_simp; ring
  have huv' : v = u⁻¹ := (inv_eq_of_mul_eq_one_right huv).symm
  have hnorm : ‖v‖ < ‖u‖ := by
    have h₀ : ‖1-s‖ < ‖1+s‖ := by
      have h₂ : ‖1-s‖^2 < ‖1+s‖^2 := by
        simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.add_re,
          Complex.sub_im, Complex.add_im, Complex.one_re, Complex.one_im]
        nlinarith
      nlinarith [norm_nonneg (1-s), norm_nonneg (1+s)]
    change ‖t*(1-s)/2‖ < ‖t*(1+s)/2‖
    simpa only [norm_div, norm_mul, Complex.norm_ofNat] using
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_left h₀ (norm_pos_iff.mpr ht₀)) (by norm_num : (0 : ℝ) < 2)
  have hprod : ‖u‖ * ‖v‖ = 1 := by simpa only [norm_mul, norm_one] using congrArg norm huv
  refine ⟨by nlinarith [norm_nonneg u, norm_nonneg v], ?_⟩
  rw [← huv']
  change t = t*(1+s)/2 + t*(1-s)/2
  ring

/-- The projector onto the first eigenspace, with kernel the reciprocal one. -/
def jmExpandingProjector (M : TransferMatrix) (ℓ : ℂ) : TransferMatrix :=
  (ℓ-ℓ⁻¹)⁻¹ • (M - ℓ⁻¹ • (1 : TransferMatrix))

private theorem jm_root_sub_inv_ne {ℓ : ℂ} (hℓ : 1 < ‖ℓ‖) : ℓ-ℓ⁻¹ ≠ 0 := by
  intro h
  have hh := congrArg norm (sub_eq_zero.mp h)
  rw [norm_inv] at hh
  have h' : ‖ℓ‖ * ‖ℓ‖ = 1 := by
    conv_lhs => arg 1; rw [hh]
    exact inv_mul_cancel₀ (show ‖ℓ‖ ≠ 0 by linarith)
  nlinarith

private theorem jm_sl2_cayley (M : TransferMatrix) (hd : M.det = 1) :
    M^2 - M.trace • M + 1 = 0 := by
  have h := M.aeval_self_charpoly
  rw [Matrix.charpoly_fin_two] at h
  simpa [hd, Algebra.algebraMap_eq_smul_one, sub_eq_add_neg] using h

/-- The explicit projector is nonzero, proper and idempotent, and
the matrix acts on it by the expanding multiplier. Trace one
certifies it is rank one for a two-dimensional idempotent. -/
theorem jmExpandingProjector_spec (M : TransferMatrix) {ℓ : ℂ}
    (hd : M.det = 1) (ht : M.trace = ℓ+ℓ⁻¹) (hℓ : 1 < ‖ℓ‖) :
    (jmExpandingProjector M ℓ).trace = 1 ∧
      M * jmExpandingProjector M ℓ = ℓ • jmExpandingProjector M ℓ ∧
      jmExpandingProjector M ℓ * jmExpandingProjector M ℓ = jmExpandingProjector M ℓ := by
  let P := jmExpandingProjector M ℓ
  have hδ := jm_root_sub_inv_ne hℓ
  have hℓ₀ : ℓ ≠ 0 := by intro h; norm_num [h] at hℓ
  have hch := jm_sl2_cayley M hd
  have hsq : M*M = (ℓ+ℓ⁻¹) • M - 1 := by
    rw [pow_two, ht] at hch
    have hh := eq_neg_of_add_eq_zero_left hch
    calc
      M*M = (M*M - (ℓ+ℓ⁻¹) • M) + (ℓ+ℓ⁻¹) • M := by abel
      _ = _ := by rw [hh]; abel
  have hcore : M*(M-ℓ⁻¹ • (1 : TransferMatrix)) = ℓ • (M-ℓ⁻¹ • (1 : TransferMatrix)) := by
    rw [mul_sub, mul_smul_comm, mul_one, hsq, add_smul, smul_sub, smul_smul,
      mul_inv_cancel₀ hℓ₀, one_smul]
    abel
  have hproj : M*P = ℓ • P := by
    dsimp only [P, jmExpandingProjector]
    rw [mul_smul_comm, hcore, smul_comm]
  refine ⟨?_,hproj,?_⟩
  · change P.trace = 1
    dsimp only [P,jmExpandingProjector]
    rw [Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_smul, ht]
    simp only [Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul]
    rw [show ℓ + ℓ⁻¹ - ℓ⁻¹ * 2 = ℓ - ℓ⁻¹ by ring, inv_mul_cancel₀ hδ]
  · change P*P = P
    calc
      P*P = (ℓ-ℓ⁻¹)⁻¹ • ((M - ℓ⁻¹ • (1 : TransferMatrix))*P) := by
        rw [← smul_mul_assoc]; rfl
      _ = P := by
        rw [sub_mul, smul_mul_assoc, one_mul, hproj, ← sub_smul,
          smul_smul, inv_mul_cancel₀ hδ, one_smul]

private def jmMatrixTraceCLM : TransferMatrix →L[ℂ] ℂ :=
  ⟨Matrix.traceLinearMap (Fin 2) ℂ ℂ,
    (Matrix.traceLinearMap (Fin 2) ℂ ℂ).continuous_of_finiteDimensional⟩

/-- Holomorphic rank-one expanding projectors on the separated trace region.
It makes no choice of eigenvectors or frame. -/
theorem jm_expanding_projector_differentiableAt {M : ℂ → TransferMatrix} {z : ℂ}
    (hM : DifferentiableAt ℂ M z) (ht : 2 < ‖(M z).trace‖) :
    DifferentiableAt ℂ (fun w => jmExpandingProjector (M w)
      (jmTraceExpandingRoot (M w).trace)) z := by
  let L := fun w => jmTraceExpandingRoot (M w).trace
  have htrace : DifferentiableAt ℂ (fun w => (M w).trace) z :=
    jmMatrixTraceCLM.differentiableAt.comp z hM
  have hL : DifferentiableAt ℂ L z := by
    have hh := jmTraceExpandingRoot_differentiableAt ht
    simpa only [Function.comp_def, L] using hh.comp z htrace
  have hLnorm : 1 < ‖L z‖ := (jmTraceExpandingRoot_spec ht).1
  have hL₀ : L z ≠ 0 := fun h => by norm_num [h] at hLnorm
  have hInv := hL.inv hL₀
  exact ((hL.sub hInv).inv (jm_root_sub_inv_ne hLnorm)).smul
    (hM.sub (hInv.smul (differentiableAt_const (1 : TransferMatrix))))

/-- Linearization of the reciprocal-root equation. Applying this to the
trace of a monodromy gives the derivative of the expanding multiplier. -/
theorem jmTraceExpandingRoot_hasDerivAt {T : ℂ → ℂ} {T' : ℂ}
    (hT : HasDerivAt T T' 0) (ht : 2 < ‖T 0‖) :
    HasDerivAt (fun s => jmTraceExpandingRoot (T s))
      ((jmTraceExpandingRoot (T 0)) * T' /
        (jmTraceExpandingRoot (T 0) - (jmTraceExpandingRoot (T 0))⁻¹)) 0 := by
  let L := fun s => jmTraceExpandingRoot (T s)
  let ℓ := L 0
  have hL : DifferentiableAt ℂ L 0 :=
    jmTraceExpandingRoot_differentiableAt ht |>.comp 0 hT.differentiableAt
  have hℓ : 1 < ‖ℓ‖ := (jmTraceExpandingRoot_spec ht).1
  have hℓ₀ : ℓ ≠ 0 := fun h => by norm_num [h] at hℓ
  have hnear : ∀ᶠ s in 𝓝 0, 2 < ‖T s‖ :=
    hT.continuousAt.norm.eventually (lt_mem_nhds ht)
  have hiden : (fun s => L s + (L s)⁻¹) =ᶠ[𝓝 0] T :=
    hnear.mono fun s hs => (jmTraceExpandingRoot_spec hs).2.symm
  have hh := hL.hasDerivAt.add (hL.hasDerivAt.inv hℓ₀)
  have he := (hh.congr_of_eventuallyEq hiden.symm).unique hT
  have he' : deriv L 0 * (ℓ-ℓ⁻¹) = ℓ*T' := by
    change deriv L 0 + -(deriv L 0) / ℓ^2 = T' at he
    field_simp [hℓ₀] at he ⊢
    linear_combination he
  have hval : deriv L 0 = ℓ*T'/(ℓ-ℓ⁻¹) := (eq_div_iff (jm_root_sub_inv_ne hℓ)).mpr he'
  exact hval ▸ hL.hasDerivAt

/-- For a trace-free right logarithmic derivative `W`, the expanding
logarithmic multiplier reads `trace (P W)`, the frame-free version of
Avila's upper-left entry in (25). -/
theorem jmExpandingProjector_trace_variation (M W : TransferMatrix) {ℓ : ℂ}
    (hW : W.trace = 0) :
    (M*W).trace / (ℓ-ℓ⁻¹) = (jmExpandingProjector M ℓ * W).trace := by
  simp only [jmExpandingProjector, smul_mul_assoc, sub_mul, Matrix.trace_smul, Matrix.trace_sub,
    one_mul, hW, smul_eq_mul, div_eq_mul_inv]
  ring

/-- In a determinant-one monodromy path with right logarithmic derivative
`W`, the expanding eigenvalue derivative equals the eigenvalue times
the trace of the expanding projector against `W`. -/
theorem jmExpandingRoot_hasDerivAt_of_matrix {M : ℂ → TransferMatrix} {W : TransferMatrix}
    (hM : HasDerivAt M (M 0 * W) 0) (ht : 2 < ‖(M 0).trace‖) (hW : W.trace = 0) :
    let ℓ := jmTraceExpandingRoot (M 0).trace
    HasDerivAt (fun s => jmTraceExpandingRoot (M s).trace)
      (ℓ * (jmExpandingProjector (M 0) ℓ * W).trace) 0 := by
  have hT : HasDerivAt (fun s => (M s).trace) (M 0 * W).trace 0 := by
    exact jmMatrixTraceCLM.hasFDerivAt.comp_hasDerivAt 0 hM
  have h := jmTraceExpandingRoot_hasDerivAt hT ht
  dsimp only
  rw [← jmExpandingProjector_trace_variation (M 0) W hW]
  convert h using 1
  ring

/-- Right logarithmic derivative of a finite ordered product under right
multiplication by infinitesimal matrix exponentials. -/
def jmPeriodLogVariation (A W : JacobiCocycle) (ω : PhaseCircle) (q : ℕ) (φ : PhaseCircle) :
    TransferMatrix :=
  ∑ j ∈ Finset.range q, (jacobiCocycleProduct A ω j φ)⁻¹ * W (φ+j • ω) *
    jacobiCocycleProduct A ω j φ

/-- Product rule with the intermediate transfers conjugating each perturbation,
as in Avila (26). -/
theorem jmPeriodExpProduct_hasDerivAt (A W : JacobiCocycle) (ω : PhaseCircle)
    (hA : ∀ φ, IsUnit (A φ).det) (q : ℕ) (φ : PhaseCircle) :
    HasDerivAt (fun t : ℂ => jacobiCocycleProduct
        (fun ψ => A ψ * NormedSpace.exp (t • W ψ)) ω q φ)
      (jacobiCocycleProduct A ω q φ * jmPeriodLogVariation A W ω q φ) 0 := by
  have hunit (n : ℕ) : IsUnit (jacobiCocycleProduct A ω n φ).det := by
    rw [jacobiCocycleProduct_det]
    exact IsUnit.prod_iff.mpr (fun j _ => hA _)
  induction q with
  | zero => simpa [jacobiCocycleProduct, jmPeriodLogVariation] using (hasDerivAt_const (0 : ℂ) (1 : TransferMatrix))
  | succ n ih =>
    let x := φ+n • ω
    let P := jacobiCocycleProduct A ω n φ
    let V := jmPeriodLogVariation A W ω n φ
    have h0' : HasDerivAt (fun t : ℂ => NormedSpace.exp (t • W x)) (W x) 0 := by
      simpa using (hasDerivAt_exp_smul_const (W x) (0 : ℂ))
    have hfirst := h0'.const_mul (A x)
    have hs : jacobiCocycleProduct (fun ψ => A ψ * NormedSpace.exp ((0 : ℂ) • W ψ)) ω n φ = P := by
      simp [P]
    have hh := hfirst.mul ih
    rw [hs, zero_smul, NormedSpace.exp_zero, mul_one] at hh
    have hc : P * (P⁻¹ * W x * P) = W x * P := by
      rw [← mul_assoc, ← mul_assoc, Matrix.mul_nonsing_inv P (hunit n), one_mul]
    have he : (A x * W x)*P + A x*(P*V) = (A x*P)*(V + P⁻¹ * W x * P) := by
      rw [mul_add, mul_assoc (A x) P V, mul_assoc (A x) P, hc,
        ← mul_assoc (A x) (W x) P, add_comm]
    have hnvar : jmPeriodLogVariation A W ω (n+1) φ = V + P⁻¹ * W x * P := by
      simp only [jmPeriodLogVariation, Finset.sum_range_succ, V, P, x]
    rw [hnvar]
    change HasDerivAt _ ((A x*P)*(V + P⁻¹ * W x * P)) 0
    rw [← he]
    exact hh

/-- For a trace-free local perturbation all conjugated summands, and hence
the whole right logarithmic derivative, have zero trace. -/
theorem jmPeriodLogVariation_trace_zero (A W : JacobiCocycle) (ω : PhaseCircle)
    (hA : ∀ φ, IsUnit (A φ).det) (hW : ∀ φ, (W φ).trace = 0) (q : ℕ) (φ : PhaseCircle) :
    (jmPeriodLogVariation A W ω q φ).trace = 0 := by
  rw [jmPeriodLogVariation, Matrix.trace_sum]
  apply Finset.sum_eq_zero
  intro j _
  let P := jacobiCocycleProduct A ω j φ
  have hunit : IsUnit P.det := by
    rw [show P.det = _ from jacobiCocycleProduct_det A ω j φ]
    exact IsUnit.prod_iff.mpr (fun i _ => hA _)
  change ((P⁻¹ * W (φ+j • ω))*P).trace = 0
  rw [Matrix.trace_mul_comm, ← mul_assoc, Matrix.mul_nonsing_inv P hunit, one_mul, hW]

/-- Phase-local expanding period projector. The strip separation guarantees
the root used here is the expanding one. -/
def jmPeriodExpandingProjector (A : JacobiCocycle) (ω : PhaseCircle) (q : ℕ)
    (φ : PhaseCircle) : TransferMatrix :=
  let M := jacobiCocycleProduct A ω q φ
  jmExpandingProjector M (jmTraceExpandingRoot M.trace)

/-- The projector intertwines with transport along an integer number of
steps of the rational orbit. -/
theorem jmPeriodExpandingProjector_intertwines (A : JacobiCocycle) (ω : PhaseCircle)
    (q : ℕ) (hω : q • ω = 0) (j : ℕ) (φ : PhaseCircle) :
    jacobiCocycleProduct A ω j φ * jmPeriodExpandingProjector A ω q φ =
      jmPeriodExpandingProjector A ω q (φ+j • ω) * jacobiCocycleProduct A ω j φ := by
  let C := jacobiCocycleProduct A ω j φ
  let M := jacobiCocycleProduct A ω q φ
  let N := jacobiCocycleProduct A ω q (φ+j • ω)
  have he : N*C = C*M := by
    rw [← jacobiCocycleProduct_add, Nat.add_comm j q, jacobiCocycleProduct_add, hω, add_zero]
  have ht : N.trace = M.trace :=
    (jacobiCocycleProduct_trace_periodic A ω q hω).nsmul j φ
  let ℓ := jmTraceExpandingRoot M.trace
  let ℓ' := jmTraceExpandingRoot N.trace
  have hℓ : ℓ' = ℓ := congrArg jmTraceExpandingRoot ht
  change C * jmExpandingProjector M ℓ = jmExpandingProjector N ℓ' * C
  rw [hℓ, jmExpandingProjector, jmExpandingProjector, mul_smul_comm, smul_mul_assoc,
    mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, he]

/-- Cyclic trace and projector intertwining remove all intermediate
conjugations from the finite logarithmic derivative sum, as in (27). -/
theorem jmPeriod_projector_trace_variation (A W : JacobiCocycle) (ω : PhaseCircle)
    (hA : ∀ φ, IsUnit (A φ).det) (q : ℕ) (hω : q • ω = 0) (φ : PhaseCircle) :
    (jmPeriodExpandingProjector A ω q φ * jmPeriodLogVariation A W ω q φ).trace =
      ∑ j ∈ Finset.range q, (jmPeriodExpandingProjector A ω q (φ+j • ω) * W (φ+j • ω)).trace := by
  unfold jmPeriodLogVariation
  rw [Finset.mul_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro j _
  let C := jacobiCocycleProduct A ω j φ
  let P := jmPeriodExpandingProjector A ω q φ
  let P' := jmPeriodExpandingProjector A ω q (φ+j • ω)
  have hunit : IsUnit C.det := by
    rw [show C.det = _ from jacobiCocycleProduct_det A ω j φ]
    exact IsUnit.prod_iff.mpr (fun i _ => hA _)
  have he := jmPeriodExpandingProjector_intertwines A ω q hω j φ
  change (P*(C⁻¹*W (φ+j • ω)*C)).trace = (P'*W (φ+j • ω)).trace
  rw [← mul_assoc, Matrix.trace_mul_comm _ C, ← mul_assoc,
    he, mul_assoc P' C, ← mul_assoc C, Matrix.mul_nonsing_inv C hunit, one_mul]

/-- Expanding multiplier differential for the exponentially
perturbed periodic product. This is the pointwise complex identity
behind Avila's phase-averaged real derivative. -/
theorem jmPeriod_expandingRoot_hasDerivAt_exp (A W : JacobiCocycle) (ω : PhaseCircle)
    (hA : ∀ φ, IsUnit (A φ).det) (hW : ∀ φ, (W φ).trace = 0)
    (q : ℕ) (hω : q • ω = 0) (φ : PhaseCircle)
    (ht : 2 < ‖(jacobiCocycleProduct A ω q φ).trace‖) :
    let ℓ := jmTraceExpandingRoot (jacobiCocycleProduct A ω q φ).trace
    HasDerivAt (fun t : ℂ => jmTraceExpandingRoot (jacobiCocycleProduct
      (fun ψ => A ψ * NormedSpace.exp (t • W ψ)) ω q φ).trace)
      (ℓ * ∑ j ∈ Finset.range q,
        (jmPeriodExpandingProjector A ω q (φ+j • ω) * W (φ+j • ω)).trace) 0 := by
  let M (t : ℂ) := jacobiCocycleProduct (fun ψ => A ψ * NormedSpace.exp (t • W ψ)) ω q φ
  have h₀ : M 0 = jacobiCocycleProduct A ω q φ := by simp [M]
  have hM : HasDerivAt M (M 0 * jmPeriodLogVariation A W ω q φ) 0 := by
    rw [h₀]
    exact jmPeriodExpProduct_hasDerivAt A W ω hA q φ
  have h := jmExpandingRoot_hasDerivAt_of_matrix hM (h₀ ▸ ht)
    (jmPeriodLogVariation_trace_zero A W ω hA hW q φ)
  rw [h₀] at h
  exact (jmPeriod_projector_trace_variation A W ω hA q hω φ) ▸ h

open MeasureTheory
local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)

/-- Haar translation collapses the normalized finite orbit sum to the
phase mean of a single projector trace. -/
theorem jm_normalized_orbit_derivative_mean (g : PhaseCircle → ℝ) (hg : Integrable g μ₀)
    (ω : PhaseCircle) (q : ℕ) (hq : 0 < q) :
    (q : ℝ)⁻¹ * (∫ φ, ∑ j ∈ Finset.range q, g (φ+j • ω) ∂μ₀) = ∫ φ, g φ ∂μ₀ := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [integral_finsetSum]
  · simp_rw [integral_add_right_eq_self (μ := μ₀) g]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ hq', one_mul]
  · intro j _
    exact (measurePreserving_add_right μ₀ (j • ω)).integrable_comp_of_integrable hg

/-- Under determinant one, the expanding branch represents the
spectral radius, so log modulus is the periodic spectral growth integrand. -/
theorem jmTraceExpandingRoot_norm_eq_spectralRadius (M : TransferMatrix)
    (hd : M.det = 1) (ht : 2 < ‖M.trace‖) :
    ‖jmTraceExpandingRoot M.trace‖ = (spectralRadius ℂ M).toReal := by
  let ℓ := jmTraceExpandingRoot M.trace
  obtain ⟨hℓ,he⟩ := jmTraceExpandingRoot_spec ht
  change 1 < ‖ℓ‖ at hℓ
  change M.trace = ℓ+ℓ⁻¹ at he
  have hℓ₀ : ℓ ≠ 0 := fun h => by norm_num [h] at hℓ
  have hm : ℓ ∈ spectrum ℂ M := by
    apply transferMatrix_spectral_mem_of_det_zero M
    rw [transferMatrix_det_characteristic, hd, he]
    field_simp
    ring
  obtain ⟨w,hw,hwρ⟩ := spectrum.exists_nnnorm_eq_spectralRadius M
  have hw₁ := transferMatrix_spectral_det_zero M hw
  rw [transferMatrix_det_characteristic, hd, he] at hw₁
  have hw₂ : (w-ℓ)*(w-ℓ⁻¹) = 0 := by
    rw [show (w-ℓ)*(w-ℓ⁻¹) = w^2 - (ℓ+ℓ⁻¹)*w + 1 by field_simp; ring]
    exact hw₁
  have hnn : ‖ℓ‖₊ ≤ ‖w‖₊ := ENNReal.coe_le_coe.mp (by
    rw [hwρ, spectralRadius_eq_of_unital]
    exact le_iSup_of_le ℓ (le_iSup_of_le hm le_rfl))
  have hlower : ‖ℓ‖ ≤ ‖w‖ := hnn
  change ‖ℓ‖ = (spectralRadius ℂ M).toReal
  rcases mul_eq_zero.mp hw₂ with h | h
  · rw [sub_eq_zero.mp h] at hwρ
    rw [← hwρ, ENNReal.coe_toReal]
    rfl
  · rw [sub_eq_zero.mp h, norm_inv] at hlower
    have hf : ‖ℓ‖⁻¹ < 1 := (inv_lt_one₀ (by linarith)).mpr hℓ
    linarith

private def jmMatrixEntryCLM (i j : Fin 2) : TransferMatrix →L[ℂ] ℂ :=
  let lin : TransferMatrix →ₗ[ℂ] ℂ :=
    ⟨⟨fun M => M i j, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  ⟨lin, lin.continuous_of_finiteDimensional⟩

/-- Jacobi's determinant variation for a two-dimensional right logarithmic
matrix derivative, without needing to assume the matrix is invertible. -/
theorem jmMatrixDet_hasDerivAt_right (M : ℂ → TransferMatrix) (W : TransferMatrix)
    (t : ℂ) (hM : HasDerivAt M (M t * W) t) :
    HasDerivAt (fun u => (M u).det) ((M t).det * W.trace) t := by
  have hentry (i j : Fin 2) : HasDerivAt (fun u => M u i j) ((M t*W) i j) t :=
    (jmMatrixEntryCLM i j).hasFDerivAt.comp_hasDerivAt t hM
  simp_rw [Matrix.det_fin_two]
  convert ((hentry 0 0).mul (hentry 1 1)).sub ((hentry 0 1).mul (hentry 1 0)) using 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace, Matrix.diag_apply]
  ring

/-- Trace-free exponential perturbations preserve determinant one. -/
theorem jm_det_exp_trace_zero (W : TransferMatrix) (hW : W.trace = 0) (t : ℂ) :
    (NormedSpace.exp (t • W)).det = 1 := by
  let D (t : ℂ) := (NormedSpace.exp (t • W)).det
  have h (u : ℂ) : HasDerivAt D 0 u := by
    have hp := jmMatrixDet_hasDerivAt_right (fun s : ℂ => NormedSpace.exp (s • W)) W u
      (hasDerivAt_exp_smul_const W u)
    simpa only [hW, mul_zero, D] using hp
  have hconst := is_const_of_deriv_eq_zero (fun u => (h u).differentiableAt)
    (fun u => (h u).deriv) t 0
  simpa [D] using hconst

end ExtendedHarper
