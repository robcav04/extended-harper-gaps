import ExtendedHarper.JacobiLabelModulus
import ExtendedHarper.ReflectedBond

/-! Common-modulus gauges for the rephased row. The modulus and both unitary maps exist
also at cuts. -/

noncomputable section

namespace ExtendedHarper
open scoped ComplexConjugate Ring

private theorem gauge_resolvent_diagonal {J R : RowOperator} (β : ℤ → ℂ)
    (h : bondGaugeOperator β * J = R * bondGaugeOperator β)
    (z : ℂ) (hz : z ∉ spectrum ℂ J) (hr : z ∉ spectrum ℂ R) (j : ℤ) :
    resolvent J z (lp.single 2 j 1) j = resolvent R z (lp.single 2 j 1) j := by
  let A : RowOperator := algebraMap ℂ RowOperator z - J
  let B : RowOperator := algebraMap ℂ RowOperator z - R
  let U := bondGaugeOperator β
  have hA : IsUnit A := by simpa only [spectrum, Set.mem_compl_iff, not_not, spectrum.mem_resolventSet_iff] using hz
  have hB : IsUnit B := by simpa only [spectrum, Set.mem_compl_iff, not_not, spectrum.mem_resolventSet_iff] using hr
  have he : U * A = B * U := by
    dsimp only [U, A, B]
    rw [mul_sub, sub_mul, h, Algebra.commutes]
  have hi : U * A⁻¹ʳ = B⁻¹ʳ * U := by
    calc
      _ = B⁻¹ʳ * (B * U) * A⁻¹ʳ := by rw [Ring.inverse_mul_cancel_left _ _ hB]
      _ = B⁻¹ʳ * (U * A) * A⁻¹ʳ := by rw [he]
      _ = _ := by rw [mul_assoc, Ring.mul_inverse_cancel_right _ _ hA]
  let d : Row := lp.single 2 j 1
  have hi' := congrArg (fun Q : RowOperator => Q d j) hi
  change bondGaugeOperator β (A⁻¹ʳ d) j = B⁻¹ʳ (bondGaugeOperator β d) j at hi'
  rw [bondGaugeOperator_apply, bondGaugeOperator_single, map_smul] at hi'
  change bondGauge β j * A⁻¹ʳ d j = bondGauge β j * B⁻¹ʳ d j at hi'
  exact mul_left_cancel₀ (norm_ne_zero_iff.mp (by rw [bondGauge_norm]; exact one_ne_zero)) hi'

private theorem gauge_spectrum {J R : RowOperator} (β : ℤ → ℂ)
    (h : bondGaugeOperator β * J = R * bondGaugeOperator β) :
    spectrum ℂ J = spectrum ℂ R := by
  let u := bondGaugeUnit β
  change (u : RowOperator) * J = R * u at h
  have h' := congrArg (fun A : RowOperator => A * (↑u⁻¹ : RowOperator)) h
  simp only [mul_assoc, Units.mul_inv, mul_one] at h'
  rw [← h', ← mul_assoc, spectrum.units_conjugate]

/-- Two Jacobi rows with the same diagonal and the same bond moduli have
the same spectrum and diagonal Green functions, including when both have cuts. -/
theorem same_moduli_spectrum_and_green {J J' R : RowOperator}
    (β β' : ℤ → ℂ) (V : ℤ → ℝ) (hn : ∀ j, ‖β j‖ = ‖β' j‖)
    (hJ : ∀ f j, J f j = conj (β (j-1))*f (j-1)+(V j : ℂ)*f j+β j*f (j+1))
    (hJ' : ∀ f j, J' f j = conj (β' (j-1))*f (j-1)+(V j : ℂ)*f j+β' j*f (j+1))
    (hR : ∀ f j, R f j = (‖β (j-1)‖ : ℂ)*f (j-1)+(V j : ℂ)*f j+(‖β j‖ : ℂ)*f (j+1)) :
    spectrum ℂ J = spectrum ℂ J' ∧
      ∀ z : ℂ, z ∉ spectrum ℂ J → ∀ j : ℤ,
        resolvent J z (lp.single 2 j 1) j = resolvent J' z (lp.single 2 j 1) j := by
  have h := bondGauge_intertwines β V hJ hR
  have h' := bondGauge_intertwines β' V hJ' (fun f j => by simpa only [← hn] using hR f j)
  have hS := gauge_spectrum β h
  have hS' := gauge_spectrum β' h'
  refine ⟨hS.trans hS'.symm, ?_⟩
  intro z hz j
  have hr : z ∉ spectrum ℂ R := hS ▸ hz
  exact (gauge_resolvent_diagonal β h z hz hr j).trans
    (gauge_resolvent_diagonal β' h' z (hS'.symm ▸ hr) hr j).symm

end ExtendedHarper
