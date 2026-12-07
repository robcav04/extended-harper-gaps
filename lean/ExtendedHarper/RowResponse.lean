import ExtendedHarper.DiagonalSpectrum
import ExtendedHarper.PlaneGreenDerivative
import ExtendedHarper.JacobiBondGauge

/-! Quantitative ingredients for the complex, all-phase weak response.
The error is paired with the adjoint resolvent column, not bounded by
the full resolvent norm at the source. -/

noncomputable section
namespace ExtendedHarper

open scoped InnerProductSpace Ring

/-- The central displacement error is bounded by the product of the
defect norm and the norm of the true resolvent column. -/
theorem response_source_error {R : RowOperator} (hR : IsStarNormal R)
    {f d : Row} (heq : R rowOrigin = f - R d) :
    ‖inner ℂ rowOrigin (R rowOrigin) - inner ℂ rowOrigin f‖ ≤
      ‖R rowOrigin‖ * ‖d‖ := by
  calc
    _ = ‖inner ℂ (ContinuousLinearMap.adjoint R rowOrigin) d‖ := by
      rw [heq, inner_sub_right, sub_sub_cancel_left, norm_neg,
        ContinuousLinearMap.adjoint_inner_left]
    _ ≤ ‖ContinuousLinearMap.adjoint R rowOrigin‖ * ‖d‖ :=
      norm_inner_le_norm _ _
    _ = _ := by
      rw [ContinuousLinearMap.isStarNormal_iff_norm_eq_adjoint.mp hR rowOrigin]

/-- The inverse of a complex spectral shift of a self-adjoint row
is normal even when the spectral parameter is not real. -/
theorem response_resolvent_normal {J : RowOperator} (hJ : IsSelfAdjoint J) (E : ℂ) :
    IsStarNormal (resolvent J E) := by
  let B := algebraMap ℂ RowOperator E - J
  have hs : star B = algebraMap ℂ RowOperator (star E) - J := by
    change (algebraMap ℂ RowOperator E - J).adjoint = _
    rw [map_sub, ← ContinuousLinearMap.star_eq_adjoint J, hJ.star_eq]
    congr 1
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smulₛₗ]
    simp [ContinuousLinearMap.one_def, ContinuousLinearMap.adjoint_id]
  have hB : Commute (star B) B := by
    rw [hs]
    dsimp only [B]
    exact (Algebra.commute_algebraMap_left _ _).sub_left
      ((Algebra.commute_algebraMap_right _ _).sub_right (Commute.refl _))
  change IsStarNormal B⁻¹ʳ
  constructor
  rw [← Ring.inverse_star]
  exact hB.ringInverse_ringInverse

/-- Quantitative Green correction for a normalized splice whose source
equation is exact up to a defect. No assumption of real energy is used. -/
theorem response_splice_green_error {J : RowOperator} (hJ : IsSelfAdjoint J)
    {E : ℂ} (hE : E ∉ spectrum ℂ J) {f d : Row}
    (heq : (algebraMap ℂ RowOperator E - J) f = rowOrigin + d) :
    ‖inner ℂ rowOrigin (resolvent J E rowOrigin) - inner ℂ rowOrigin f‖ ≤
      (‖f‖ + ‖resolvent J E‖ * ‖d‖) * ‖d‖ := by
  let R := resolvent J E
  have hunit := spectrum.notMem_iff.mp hE
  have hinv : R * (algebraMap ℂ RowOperator E - J) = 1 :=
    Ring.inverse_mul_cancel _ hunit
  have happly := congrArg (fun A : RowOperator => A f) hinv
  change R ((algebraMap ℂ RowOperator E - J) f) = f at happly
  rw [heq, map_add] at happly
  have hcol : R rowOrigin = f - R d := eq_sub_of_add_eq happly
  apply (response_source_error (response_resolvent_normal hJ E) hcol).trans
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg d)
  rw [hcol]
  exact (norm_sub_le _ _).trans (add_le_add_right (R.le_opNorm d) _)

/-- The two leading resonant vectors `(1,rPlus)`, `(1,rMinus)` use the
complex energy branch relation, not a real-frequency specialization. -/
theorem response_resonant_ratios (X Y ε : ℂ)
    (hXY : X^2 + Y^2 = 1) (hε : ε^2 = 1) :
    let rPlus := ε * (X + Complex.I * Y)
    let rMinus := ε * (X - Complex.I * Y)
    rPlus * rMinus = 1 ∧ rPlus + rMinus = 2 * ε * X ∧
      (-X - Complex.I * Y) + ε * rPlus = 0 ∧
      ε + (-X + Complex.I * Y) * rPlus = 0 ∧
      (-X + Complex.I * Y) + ε * rMinus = 0 ∧
      ε + (-X - Complex.I * Y) * rMinus = 0 := by
  dsimp only
  have hI := Complex.I_sq
  have hprod : (X + Complex.I * Y) * (X - Complex.I * Y) = 1 := by
    linear_combination hXY - Y^2 * hI
  have hprod' : ε * (X + Complex.I * Y) * (ε * (X - Complex.I * Y)) = 1 := by
    calc
      _ = ε^2 * ((X + Complex.I * Y) * (X - Complex.I * Y)) := by ring
      _ = _ := by rw [hε, hprod, one_mul]
  refine ⟨hprod', by ring, ?_, ?_, ?_, ?_⟩
  · linear_combination (X + Complex.I * Y) * hε
  · linear_combination -ε * hprod
  · linear_combination (X - Complex.I * Y) * hε
  · linear_combination -ε * hprod

/-- Source jump for the two leading carriers, in the convention
`E - J`. The normalization never divides by either source amplitude. -/
theorem response_leading_force (X Y ε ρ C v p q : ℂ)
    (hgroup : C * (p - q) = Complex.I * v) :
    C * ((1 + ρ * (ε * (X + Complex.I * Y))) *
            (p + ρ * (ε * (X - Complex.I * Y)) * q) -
          (1 + ρ * (ε * (X - Complex.I * Y))) *
            (p + ρ * (ε * (X + Complex.I * Y)) * q)) =
      -2 * ε * v * ρ * Y := by
  calc
    _ = 2 * ρ * ε * Complex.I * Y * (C * (p - q)) := by ring
    _ = _ := by
      rw [hgroup]
      linear_combination 2 * ρ * ε * Y * v * Complex.I_sq

open scoped ComplexConjugate in
/-- The reciprocal phase pair is twice its real part. -/
theorem response_unit_phase_cosine {ρ : ℂ} (hρ : ‖ρ‖ = 1) :
    (ρ + ρ⁻¹) / 2 = (ρ.re : ℂ) := by
  have h : ρ⁻¹ = conj ρ := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hρ]
    simp
  rw [h, Complex.add_conj]
  push_cast
  ring

/-- Exact limiting central Green expression after inserting the lifted
resonant components. The ratio of phase factors is kept until this
step, so it supplies a cosine rather than a phase-zero constant. -/
theorem response_leading_green (X Y ε ρ v : ℂ)
    (hXY : X^2 + Y^2 = 1) (hε : ε^2 = 1)
    (hY : Y ≠ 0) (hρ : ρ ≠ 0) (hv : v ≠ 0) :
    ((1 + ρ * (ε * (X + Complex.I * Y))) * (1 + ρ * (ε * (X - Complex.I * Y)))) /
        (-2 * ε * v * ρ * Y) =
      -(X + ε * ((ρ + ρ⁻¹) / 2)) / (v * Y) := by
  obtain ⟨hmul, hadd, -⟩ := response_resonant_ratios X Y ε hXY hε
  have he : ε ≠ 0 := by intro h; simp [h] at hε
  have hnum : (1 + ρ * (ε * (X + Complex.I * Y))) *
      (1 + ρ * (ε * (X - Complex.I * Y))) = 1 + 2 * ρ * ε * X + ρ^2 := by
    linear_combination ρ^2 * hmul + ρ * hadd
  rw [hnum]
  field_simp
  linear_combination (1 + ρ^2) * hε

/-- One step of the cone argument: at most two entry errors can
reduce the expanding coordinate or increase the contracting one. -/
theorem response_cone_step {a b u v e₀ e₁ e₂ e₃ : ℂ} {η : ℝ}
    (huv : ‖v‖ ≤ ‖u‖)
    (h₀ : ‖e₀‖ ≤ η) (h₁ : ‖e₁‖ ≤ η)
    (h₂ : ‖e₂‖ ≤ η) (h₃ : ‖e₃‖ ≤ η) :
    (‖a‖ - 2 * η) * ‖u‖ ≤ ‖(a + e₀) * u + e₁ * v‖ ∧
    ‖e₂ * u + (b + e₃) * v‖ ≤ (‖b‖ + 2 * η) * ‖u‖ := by
  have hη : 0 ≤ η := (norm_nonneg e₀).trans h₀
  have bound (e : ℂ) (he : ‖e‖ ≤ η) (z : ℂ) (hz : ‖z‖ ≤ ‖u‖) :
      ‖e * z‖ ≤ η * ‖u‖ := by
    rw [norm_mul]
    exact mul_le_mul he hz (norm_nonneg _) hη
  have htri : ‖a * u‖ ≤ ‖(a + e₀) * u + e₁ * v‖ + ‖e₀ * u + e₁ * v‖ := by
    have hh := norm_sub_le ((a + e₀) * u + e₁ * v) (e₀ * u + e₁ * v)
    convert hh using 2; ring
  have he : ‖e₀ * u + e₁ * v‖ ≤ η * ‖u‖ + η * ‖u‖ :=
    (norm_add_le _ _).trans (add_le_add (bound e₀ h₀ u le_rfl) (bound e₁ h₁ v huv))
  constructor
  · rw [norm_mul] at htri
    nlinarith
  · calc
      _ = ‖e₂ * u + b * v + e₃ * v‖ := by congr 1; ring
      _ ≤ ‖e₂ * u‖ + ‖b * v‖ + ‖e₃ * v‖ :=
        (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ ≤ η * ‖u‖ + ‖b‖ * ‖u‖ + η * ‖u‖ := by
        rw [norm_mul b]
        exact add_le_add (add_le_add (bound e₂ h₂ u le_rfl)
          (mul_le_mul_of_nonneg_left huv (norm_nonneg _))) (bound e₃ h₃ v huv)
      _ = _ := by ring

/-- Cone invariance and quantitative growth along every finite product. -/
theorem response_cone_iterate (a b : ℂ) (η : ℝ) (e₀ e₁ e₂ e₃ : ℕ → ℂ)
    (h₀ : ∀ n, ‖e₀ n‖ ≤ η) (h₁ : ∀ n, ‖e₁ n‖ ≤ η)
    (h₂ : ∀ n, ‖e₂ n‖ ≤ η) (h₃ : ∀ n, ‖e₃ n‖ ≤ η)
    (hgap : ‖b‖ + 2 * η ≤ ‖a‖ - 2 * η)
    (u v : ℕ → ℂ) (hstart : ‖v 0‖ ≤ ‖u 0‖)
    (hu : ∀ n, u (n + 1) = (a + e₀ n) * u n + e₁ n * v n)
    (hv : ∀ n, v (n + 1) = e₂ n * u n + (b + e₃ n) * v n) (n : ℕ) :
    ‖v n‖ ≤ ‖u n‖ ∧ (‖a‖ - 2 * η)^n * ‖u 0‖ ≤ ‖u n‖ := by
  have hη : 0 ≤ η := (norm_nonneg _).trans (h₀ 0)
  have hg : 0 ≤ ‖a‖ - 2 * η := (by positivity : 0 ≤ ‖b‖ + 2 * η).trans hgap
  induction n with
  | zero => exact ⟨hstart, by simp⟩
  | succ n ih =>
    obtain ⟨ha,hb⟩ := response_cone_step ih.1 (h₀ n) (h₁ n) (h₂ n) (h₃ n)
    rw [hu, hv]
    refine ⟨hb.trans ((mul_le_mul_of_nonneg_right hgap (norm_nonneg _)).trans ha), ?_⟩
    rw [pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih.2 hg).trans ha

end ExtendedHarper
