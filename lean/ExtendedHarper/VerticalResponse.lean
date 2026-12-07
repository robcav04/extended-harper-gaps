import ExtendedHarper.DiagonalSpectrum
import ExtendedHarper.PlaneGreenDerivative

/-! Fourier coefficients of the southeast row Green function give the
physical plane response along the vertical axis. -/

noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace
namespace ExtendedHarper

local notation "𝕋" => AddCircle PhasePeriod
local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)

private def verticalLandauResponse (α : ℝ) (v : Plane) : Plane :=
  landauGauge (-α) (useDiagonalBasis v)

private theorem verticalLandauResponse_apply (α : ℝ) (v : Plane) (k : ℤ) :
    verticalLandauResponse α v (0,k) = v (0,k) := by
  simp [verticalLandauResponse, gaugeExponent, diagonalBasis, intMagneticPhase]

private theorem verticalLandauResponse_intertwine (α : ℝ) (t : Hoppings) (v : Plane) :
    verticalLandauResponse α (hamiltonian α t v) =
      diagonalLandauHamiltonian α t (verticalLandauResponse α v) := by
  have hi : landauGauge α * landauGauge (-α) = 1 := by
    simpa only [neg_neg] using landauGauge_inverse (-α)
  have hj := congrArg (fun A : PlaneOperator => landauGauge (-α) * A * landauGauge (-α))
    (landauGauge_intertwines_diagonal α t)
  simp only [mul_assoc, ← mul_assoc (landauGauge (-α)) (landauGauge α), landauGauge_inverse,
    hi, one_mul, mul_one] at hj
  unfold verticalLandauResponse
  rw [diagonalBasis_intertwines]
  exact DFunLike.congr_fun hj.symm (useDiagonalBasis v)

private theorem vertical_resolvent_column_fourier_ae (α : ℝ) (hα : Irrational α)
    (t : Hoppings) {E : ℝ} (hE : (E : ℂ) ∉ spectrum ℂ (hamiltonian α t)) :
    let v := resolvent (hamiltonian α t) (E : ℂ) origin
    ∀ᵐ φ ∂μ₀, ∀ j, transverseFourier (verticalLandauResponse α v) j φ =
      resolvent (diagonalJacobiOperator α t φ) (E : ℂ) rowOrigin j := by
  intro v
  let w := verticalLandauResponse α v
  have hv := (planeGapEquiv (hamiltonian α t) (E : ℂ) hE).apply_symm_apply origin
  rw [planeGapEquiv_symm_apply, planeGapEquiv_apply] at hv
  change (E : ℂ) • v - hamiltonian α t v = origin at hv
  have hw : (E : ℂ) • w - diagonalLandauHamiltonian α t w = origin := by
    have h := congrArg (verticalLandauResponse α) hv
    change verticalLandauResponse α ((E : ℂ) • v - hamiltonian α t v) =
      verticalLandauResponse α origin at h
    have hh : verticalLandauResponse α ((E : ℂ) • v - hamiltonian α t v) =
      (E : ℂ) • w - verticalLandauResponse α (hamiltonian α t v) := by
      unfold w verticalLandauResponse
      rw [map_sub, map_sub, map_smul, map_smul]
    rw [hh, verticalLandauResponse_intertwine] at h
    simpa only [w, verticalLandauResponse, diagonalBasis_origin, landauGauge_origin] using h
  have hh (j : ℤ) :
      (E : ℂ) • transverseFourier w j - transverseFourier (diagonalLandauHamiltonian α t w) j =
      transverseFourier origin j := by
    have h := congrArg (fun x : Plane => transverseFourier x j) hw
    simpa only [map_sub, map_smul, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply] using h
  have hhAE : ∀ᵐ φ ∂μ₀, ∀ j : ℤ,
      (E : ℂ) * transverseFourier w j φ - transverseFourier (diagonalLandauHamiltonian α t w) j φ =
      transverseFourier origin j φ := by
    apply ae_all_iff.mpr
    intro j
    filter_upwards [Lp.coeFn_sub ((E : ℂ) • transverseFourier w j)
        (transverseFourier (diagonalLandauHamiltonian α t w) j),
      Lp.coeFn_smul (E : ℂ) (transverseFourier w j)] with φ h₁ h₂
    rw [hh j] at h₁
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h₁ h₂
    rw [h₂] at h₁
    exact h₁.symm
  have hsource : ∀ᵐ φ ∂μ₀, ∀ j : ℤ, transverseFourier origin j φ = rowOrigin j := by
    apply ae_all_iff.mpr
    intro j
    rw [transverseFourier_origin]
    by_cases hj : j = 0
    · subst j
      rw [lp.single_apply_self]
      filter_upwards [@coeFn_fourierLp PhasePeriod phasePeriod_pos 2 _ 0] with φ hφ
      rw [hφ, fourier_zero]
      simp [rowOrigin]
    · rw [lp.single_apply_ne _ _ _ hj]
      filter_upwards [Lp.coeFn_zero (E := ℂ) (p := 2) (μ := μ₀)] with φ hφ
      simp [rowOrigin, hj]
  filter_upwards [fourierRows_ae_mem (transverseFourier w),
    diagonal_transverseActsBy α t w, hhAE, hsource] with φ hm ht hhφ hs
  let z : Row := ⟨fun j => transverseFourier w j φ, hm⟩
  let J := diagonalJacobiOperator α t φ
  have hJ : (E : ℂ) ∉ spectrum ℂ J := by
    rw [show J = diagonalJacobiOperator α t φ from rfl, diagonalJacobi_spectrum_eq_plane α hα]
    exact hE
  have hz : ((algebraMap ℂ RowOperator (E : ℂ) - J) : RowOperator) z = rowOrigin := by
    ext j
    change (E : ℂ) * transverseFourier w j φ - J z j = rowOrigin j
    rw [← ht z (fun _ => rfl) j, hhφ j, hs j]
  let U := (spectrum.notMem_iff.mp hJ).unit
  have hU : (U : RowOperator) = algebraMap ℂ RowOperator (E : ℂ) - J := IsUnit.unit_spec _
  have hz' : z = resolvent J (E : ℂ) rowOrigin := by
    rw [spectrum.resolvent_eq (spectrum.notMem_iff.mp hJ)]
    change z = (↑U⁻¹ : RowOperator) rowOrigin
    rw [← hz, ← hU]
    change z = ((↑U⁻¹ : RowOperator) * ↑U) z
    rw [Units.inv_mul]
    rfl
  intro j
  exact congrArg (fun q : Row => q j) hz'

/-- The axis site (0,k) corresponds to the Fourier coefficient at -k. -/
theorem vertical_plane_column_eq_southeast_green_fourierCoeff (α : ℝ) (hα : Irrational α)
    (t : Hoppings) {E : ℝ} (hE : (E : ℂ) ∉ spectrum ℂ (hamiltonian α t)) (k : ℤ) :
    resolvent (hamiltonian α t) (E : ℂ) origin (0,k) =
      fourierCoeff (T := PhasePeriod)
        (fun φ : 𝕋 => resolvent (diagonalJacobiOperator α t φ) (E : ℂ) rowOrigin 0) (-k) := by
  let v := resolvent (hamiltonian α t) (E : ℂ) origin
  let w := verticalLandauResponse α v
  change v (0,k) = _
  rw [← verticalLandauResponse_apply α v k]
  change w (0,k) = _
  have hcol : ⇑(transverseFourier w 0) =ᵐ[μ₀]
      fun φ => resolvent (diagonalJacobiOperator α t φ) (E : ℂ) rowOrigin 0 := by
    filter_upwards [vertical_resolvent_column_fourier_ae α hα t hE] with φ hφ
    exact hφ 0
  rw [← fourierCoeff_congr_ae hcol, ← fourierBasis_repr]
  calc
    _ = inner ℂ (siteVector (0,k)) w := by simp [siteVector, lp.inner_single_left]
    _ = inner ℂ (transverseFourier (siteVector (0,k))) (transverseFourier w) :=
      (transverseFourier.inner_map_map _ _).symm
    _ = _ := by
      rw [transverseFourier_siteVector, lp.inner_single_left, HilbertBasis.repr_apply_apply,
        coe_fourierBasis]

/-- At a real gap energy the plane Green value is the phase mean of
the southeast row Green values. -/
theorem planeGreen_eq_southeast_phase_mean (α : ℝ) (hα : Irrational α) (t : Hoppings)
    {E : ℝ} (hE : (E : ℂ) ∉ spectrum ℂ (hamiltonian α t)) :
    originTrace (resolvent (hamiltonian α t) (E : ℂ)) =
      ∫ φ : 𝕋, resolvent (diagonalJacobiOperator α t φ) (E : ℂ) rowOrigin 0 ∂μ₀ := by
  simpa [originTrace_apply,fourierCoeff] using
    vertical_plane_column_eq_southeast_green_fourierCoeff α hα t hE 0

/-- The vanishing mean at the vacancy and the nonzero phase-zero response
force a nonzero Fourier coefficient away from the origin. -/
theorem vacancy_nonzero_vertical_response (α : ℝ) (hα : Irrational α)
    (t : Hoppings) {E : ℝ} (hE : (E : ℂ) ∉ spectrum ℂ (hamiltonian α t))
    (hzero : originTrace (resolvent (hamiltonian α t) (E : ℂ)) = 0) :
    ∃ k : ℤ, k ≠ 0 ∧ resolvent (hamiltonian α t) (E : ℂ) origin (0,k) ≠ 0 := by
  let v := resolvent (hamiltonian α t) (E : ℂ) origin
  let x : PhaseFibre := transverseFourier (verticalLandauResponse α v) 0
  let J := diagonalJacobiOperator α t
  let g (φ : 𝕋) := resolvent (J φ) (E : ℂ) rowOrigin 0
  have hcol : ⇑x =ᵐ[μ₀] g := by
    filter_upwards [vertical_resolvent_column_fourier_ae α hα t hE] with φ hφ
    exact hφ 0
  by_contra! hs
  have hx : x = 0 := by
    apply (@fourierBasis PhasePeriod phasePeriod_pos).repr.injective
    rw [map_zero]
    ext n
    change (@fourierBasis PhasePeriod phasePeriod_pos).repr x n = 0
    rw [fourierBasis_repr, fourierCoeff_congr_ae hcol]
    by_cases hn : n = 0
    · subst n
      have hgm : (∫ φ, g φ ∂μ₀) = 0 :=
        (planeGreen_eq_southeast_phase_mean α hα t hE).symm.trans hzero
      simpa [fourierCoeff] using hgm
    · have h := vertical_plane_column_eq_southeast_green_fourierCoeff α hα t hE (-n)
      rw [neg_neg] at h
      change v (0,-n) = fourierCoeff (T := PhasePeriod) g n at h
      rw [← h]
      exact hs (-n) (neg_ne_zero.mpr hn)

  have hgae : g =ᵐ[μ₀] fun _ => 0 := by
    rw [hx] at hcol
    exact hcol.symm.trans (Lp.coeFn_zero (E := ℂ) (p := 2) (μ := μ₀))
  have hJ (φ : 𝕋) : (E : ℂ) ∉ spectrum ℂ (J φ) := by
    rw [show J φ = diagonalJacobiOperator α t φ from rfl, diagonalJacobi_spectrum_eq_plane α hα]
    exact hE
  have hRc : Continuous (fun φ => resolvent (J φ) (E : ℂ)) := by
    apply continuous_iff_continuousAt.mpr
    intro φ
    let A : 𝕋 → RowOperator := fun ψ => algebraMap ℂ RowOperator (E : ℂ) - J ψ
    have hc : Continuous A := continuous_const.sub (diagonalJacobiOperator_continuous α t)
    have hh : IsUnit (A φ) := spectrum.notMem_iff.mp (hJ φ)
    have hr : ContinuousAt Ring.inverse (A φ) := hh.unit_spec ▸ NormedRing.inverse_continuousAt hh.unit
    exact hr.comp hc.continuousAt
  have hg : Continuous g :=
    (lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 0).continuous.comp (hRc.clm_apply continuous_const)
  have hz : g 0 = 0 := congrFun (Measure.eq_of_ae_eq hgae hg continuous_const) 0
  apply diagonalJacobi_origin_resolvent_ne_zero α t (E : ℂ) (hJ 0)
  simpa [g, J, rowOrigin, lp.inner_single_left] using hz

end ExtendedHarper
