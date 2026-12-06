import ExtendedHarper.JacobiOperator
import ExtendedHarper.FermiProjection

/-! The origin vector transforms into the constant phase vector on row
zero. The phase-averaged diagonal power identity is the moment form of
the manuscript's site-measure identity. -/

noncomputable section

namespace ExtendedHarper

open Set Filter MeasureTheory
open scoped InnerProductSpace


private def gaugeIsometry (α : ℝ) : Plane →ₗᵢ[ℂ] Plane where
  __ := (landauGauge α).toLinearMap
  norm_map' f := twistedShiftLinear_norm (Equiv.refl Site)
    (fun p => intMagneticPhase α (gaugeExponent p)) (fun p => intMagneticPhase_norm α (gaugeExponent p)) f

private theorem landauGauge_intertwines_pow_apply (α : ℝ) (t : Hoppings)
    (n : ℕ) (f : Plane) :
    landauGauge α (((landauHamiltonian α t)^n) f) =
      ((hamiltonian α t)^n) (landauGauge α f) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' (landauHamiltonian α t), pow_succ' (hamiltonian α t)]
    change landauGauge α (landauHamiltonian α t (((landauHamiltonian α t)^n) f)) =
      hamiltonian α t (((hamiltonian α t)^n) (landauGauge α f))
    rw [← ih]
    exact congrArg (fun A : PlaneOperator => A (((landauHamiltonian α t)^n) f))
      (landauGauge_intertwines_H α t)

private theorem transverse_origin_ae (j : ℤ) :
    ⇑(transverseFourier origin j) =ᵐ[AddCircle.haarAddCircle] fun _ => rowOrigin j := by
  classical
  rw [transverseFourier_origin, rowOrigin]
  by_cases h : j = 0
  · subst j
    rw [lp.single_apply_self, lp.single_apply_self]
    filter_upwards [@coeFn_fourierLp PhasePeriod phasePeriod_pos 2 _ 0] with φ hφ
    rw [hφ, fourier_zero]
  · rw [lp.single_apply_ne (E := fun _ : ℤ => PhaseFibre) 2 0 _ h,
      lp.single_apply_ne (E := fun _ : ℤ => ℂ) 2 0 _ h]
    exact Lp.coeFn_zero _ _ _

/-- Powers applied to the origin intertwine with the actual bounded
rows, pointwise in a longitudinal site and almost everywhere in phase. -/
theorem transverse_power_origin_ae (α : ℝ) (t : Hoppings) (n : ℕ) (j : ℤ) :
    ⇑(transverseFourier (((landauHamiltonian α t)^n) origin) j) =ᵐ[AddCircle.haarAddCircle]
      fun φ => (((eastwardJacobiOperator α t φ)^n) rowOrigin) j := by
  induction n generalizing j with
  | zero => simpa using transverse_origin_ae j
  | succ n ih =>
    simp only [pow_succ']
    change ⇑(transverseFourier (landauHamiltonian α t (((landauHamiltonian α t)^n) origin)) j)
      =ᵐ[AddCircle.haarAddCircle]
        fun φ => eastwardJacobiOperator α t φ (((eastwardJacobiOperator α t φ)^n) rowOrigin) j
    filter_upwards [transverse_jacobi_row α t (((landauHamiltonian α t)^n) origin) j,
      ih (j-1), ih j, ih (j+1)] with φ hφ h₁ h₂ h₃
    rw [hφ, eastwardJacobiOperator_apply, jacobiRowAction, jacobiRowAction]
    exact congrArg₂ (· + ·)
      (congrArg₂ (· + ·) (congrArg (_ * ·) h₁) (congrArg (_ * ·) h₂))
      (congrArg (_ * ·) h₃)

/-- The plane site's power moment is the phase mean of the true row
site moments in the symmetric model of the theorem. -/
theorem originTrace_pow_eq_phase_mean (α : ℝ) (t : Hoppings) (n : ℕ) :
    originTrace ((hamiltonian α t)^n) =
      ∫ φ : AddCircle PhasePeriod, (((eastwardJacobiOperator α t φ)^n) rowOrigin) 0
        ∂AddCircle.haarAddCircle := by
  rw [originTrace_eq_inner]
  have hg := (gaugeIsometry α).inner_map_map origin (((landauHamiltonian α t)^n) origin)
  change inner ℂ (landauGauge α origin)
    (landauGauge α (((landauHamiltonian α t)^n) origin)) =
      inner ℂ origin (((landauHamiltonian α t)^n) origin) at hg
  rw [landauGauge_intertwines_pow_apply, landauGauge_origin] at hg
  rw [hg, ← transverseFourier.inner_map_map, transverseFourier_origin, lp.inner_single_left,
    MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [@coeFn_fourierLp PhasePeriod phasePeriod_pos 2 _ 0,
    transverse_power_origin_ae α t n 0] with φ hφ hn
  rw [hφ, fourier_zero, hn]
  simp

#print axioms originTrace_pow_eq_phase_mean

end ExtendedHarper
