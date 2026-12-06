import ExtendedHarper.RationalBlochIntertwining
import Mathlib.Analysis.CStarAlgebra.Matrix

/-! Matrix realization of the boundary fibres and the exact similarity
to the distributed wraps printed in the manuscript. -/

noncomputable section
namespace ExtendedHarper
open scoped Matrix
open MeasureTheory Filter

theorem BlochIntertwines.one {q : ℕ} (hq : 0 < q) :
    BlochIntertwines hq (1 : RowOperator) (fun _ => (1 : Matrix (Fin q) (Fin q) ℂ)) := by
  intro f j
  simp

theorem BlochIntertwines.mul {q : ℕ} {hq : 0 < q} {A B : RowOperator}
    {M N : AddCircle PhasePeriod → Matrix (Fin q) (Fin q) ℂ}
    (hA : BlochIntertwines hq A M) (hB : BlochIntertwines hq B N) :
    BlochIntertwines hq (A*B) (fun ψ => M ψ*N ψ) := by
  intro f j
  rw [show (A*B) f = A (B f) from rfl]
  have h : ∀ᵐ ψ ∂(@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos),
      ∀ k, longitudinalBloch hq (B f) k ψ = (N ψ *ᵥ fun l => longitudinalBloch hq f l ψ) k :=
    ae_all_iff.mpr (hB f)
  filter_upwards [hA (B f) j,h] with ψ ha hb
  rw [ha,show (fun l => longitudinalBloch hq (B f) l ψ) =
    N ψ *ᵥ (fun l => longitudinalBloch hq f l ψ) from funext hb,Matrix.mulVec_mulVec]

theorem BlochIntertwines.pow {q : ℕ} {hq : 0 < q} {A : RowOperator}
    {M : AddCircle PhasePeriod → Matrix (Fin q) (Fin q) ℂ}
    (hA : BlochIntertwines hq A M) (n : ℕ) :
    BlochIntertwines hq (A^n) (fun ψ => (M ψ)^n) := by
  induction n with
  | zero => simpa using BlochIntertwines.one hq
  | succ n ih => simpa only [pow_succ] using ih.mul hA

theorem BlochIntertwines.residual {q : ℕ} {hq : 0 < q} {A : RowOperator}
    {M : AddCircle PhasePeriod → Matrix (Fin q) (Fin q) ℂ}
    (hA : BlochIntertwines hq A M) (E : ℝ) :
    BlochIntertwines hq ((E : ℂ) • 1-A) (fun ψ => (E : ℂ) • 1-M ψ) := by
  have hn : (-1 : ℂ) • A = -A := by
    ext f
    simp
  simpa only [hn,neg_one_smul,sub_eq_add_neg] using
    (((BlochIntertwines.one hq).smul (E : ℂ)).add (hA.smul (-1 : ℂ)))

theorem continuous_boundaryCircleHop (p : ℤ) (q : ℕ) (hq : 0 < q) (φ : ℝ) (v : Site) :
    Continuous (boundaryCircleHop p q hq φ v) := by
  apply continuous_pi
  intro j
  apply continuous_pi
  intro l
  unfold boundaryCircleHop
  split_ifs
  · exact (fourier _).continuous.mul continuous_const
  · exact continuous_const

theorem continuous_boundaryCircleBlock (p : ℤ) (q : ℕ) (hq : 0 < q) (φ : ℝ) (t : Hoppings) :
    Continuous (fun ψ => boundaryCircleBlock p q hq ψ φ t) := by
  have h (r : ℝ) (v : Site) :
      Continuous (fun ψ => boundaryCirclePair p q hq ψ φ r v) :=
    (continuous_const (y := (r : ℂ))).smul ((continuous_boundaryCircleHop p q hq φ v).add
      (continuous_boundaryCircleHop p q hq φ (-v)))
  exact (((h _ _).add (h _ _)).add (h _ _)).add (h _ _)

def cellGaugeMatrix (q : ℕ) (θ : ℝ) : Matrix (Fin q) (Fin q) ℂ :=
  Matrix.diagonal (rationalCellGauge q θ)

def cellGaugeInverse (q : ℕ) (θ : ℝ) : Matrix (Fin q) (Fin q) ℂ :=
  Matrix.diagonal (fun j => (rationalCellGauge q θ j)⁻¹)

theorem cellGauge_nonzero (q : ℕ) (θ : ℝ) (j : Fin q) : rationalCellGauge q θ j ≠ 0 :=
  Reflection.phase_ne_zero _

theorem cellGauge_left_inverse (q : ℕ) (θ : ℝ) :
    cellGaugeInverse q θ * cellGaugeMatrix q θ = 1 := by
  unfold cellGaugeInverse cellGaugeMatrix
  rw [Matrix.diagonal_mul_diagonal]
  simp [cellGauge_nonzero]

theorem cellGauge_right_inverse (q : ℕ) (θ : ℝ) :
    cellGaugeMatrix q θ * cellGaugeInverse q θ = 1 := by
  unfold cellGaugeInverse cellGaugeMatrix
  rw [Matrix.diagonal_mul_diagonal]
  simp [cellGauge_nonzero]

theorem rationalMagneticBlock_distribute (p : ℤ) (q : ℕ) (hq : 0 < q)
    (θ φ : ℝ) (t : Hoppings) :
    rationalMagneticBlock p q hq θ φ t =
      cellGaugeInverse q θ * rationalBoundaryBlock p q hq ((q : ℝ)*θ) φ t * cellGaugeMatrix q θ := by
  ext j l
  simp only [cellGaugeInverse,cellGaugeMatrix,Matrix.mul_diagonal,Matrix.diagonal_mul,
    rationalMagneticBlock,rationalBlockPair,rationalBoundaryBlock,rationalBoundaryPair,
    Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,rationalBoundaryHop_distribute p q hq θ φ]
  ring

theorem rationalBoundaryBlock_residual_det (p : ℤ) (q : ℕ) (hq : 0 < q)
    (θ φ : ℝ) (t : Hoppings) (z : ℂ) :
    ((z : ℂ) • 1-rationalBoundaryBlock p q hq ((q : ℝ)*θ) φ t).det =
      rationalCharacteristic p q hq θ φ t z := by
  unfold rationalCharacteristic
  rw [rationalMagneticBlock_distribute]
  have hM :
      z • 1-cellGaugeInverse q θ * rationalBoundaryBlock p q hq ((q : ℝ)*θ) φ t * cellGaugeMatrix q θ =
      cellGaugeInverse q θ * (z • 1-rationalBoundaryBlock p q hq ((q : ℝ)*θ) φ t) * cellGaugeMatrix q θ := by
    simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,
      cellGauge_left_inverse]
  rw [hM,Matrix.det_mul,Matrix.det_mul,mul_right_comm,← Matrix.det_mul,cellGauge_left_inverse,
    Matrix.det_one,one_mul]

private theorem cellGauge_conj (q : ℕ) (θ : ℝ) (j : Fin q) :
    star (rationalCellGauge q θ j) = (rationalCellGauge q θ j)⁻¹ := by
  unfold rationalCellGauge
  rw [Reflection.phase_inv]
  unfold Reflection.phase
  change (starRingEnd ℂ) _ = _
  rw [← Complex.exp_conj]
  simp

theorem cellGauge_conjTranspose (q : ℕ) (θ : ℝ) :
    (cellGaugeMatrix q θ)ᴴ = cellGaugeInverse q θ := by
  rw [cellGaugeMatrix,cellGaugeInverse,Matrix.diagonal_conjTranspose]
  exact congrArg Matrix.diagonal (funext (cellGauge_conj q θ))

theorem rationalBoundaryBlock_isHermitian (p : ℤ) (q : ℕ) (hq : 0 < q)
    (ψ φ : ℝ) (t : Hoppings) :
    (rationalBoundaryBlock p q hq ψ φ t).IsHermitian := by
  let θ := ψ/q
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hθ : (q : ℝ)*θ = ψ := by
    dsimp [θ]
    rw [mul_comm,div_mul_cancel₀ _ hq']
  have h := rationalMagneticBlock_distribute p q hq θ φ t
  rw [hθ] at h
  have he : rationalBoundaryBlock p q hq ψ φ t =
      cellGaugeMatrix q θ * rationalMagneticBlock p q hq θ φ t * cellGaugeInverse q θ := by
    rw [h]
    rw [Matrix.mul_assoc (cellGaugeMatrix q θ),Matrix.mul_assoc _ (cellGaugeMatrix q θ),
      cellGauge_right_inverse,Matrix.mul_one,← Matrix.mul_assoc,cellGauge_right_inverse,Matrix.one_mul]
  rw [he,← cellGauge_conjTranspose]
  exact Matrix.isHermitian_mul_mul_conjTranspose _ (rationalMagneticBlock_isHermitian p q hq θ φ t)

#print axioms rationalBoundaryBlock_residual_det
#print axioms rationalBoundaryBlock_isHermitian

end ExtendedHarper
