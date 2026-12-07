import ExtendedHarper.QuadrantAllFlux
import ExtendedHarper.QuadrantHeightPrinted

/-! The differentiated weighted force is used directly in the
moving-energy trace derivative. Irrationality only enters the strictness
argument (through the vertical-axis Fourier coefficients). -/

noncomputable section
namespace ExtendedHarper
open scoped InnerProductSpace

theorem restoringGap_height_derivative_all_flux {α : ℝ}
    (C D x y : ℝ) {s : ℝ} {F : ℝ → ℝ} {F' : ℝ} (hF : HasDerivAt F F' s)
    (hE : (F s : ℂ) ∉ spectrum ℂ (hamiltonian α (restoringHops C D x y (Real.exp s))))
    (hG : planeRealGreen (hamiltonian α (restoringHops C D x y (Real.exp s))) (F s) = 0) :
    let v := resolvent (hamiltonian α (restoringHops C D x y (Real.exp s))) (F s : ℂ) origin
    HasDerivAt (fun t =>
      gapLogPotential (hamiltonian α (restoringHops C D x y (Real.exp t)))
        (hamiltonian_selfAdjoint α _) (F t) - Real.log C)
      (2 * (inner ℂ (quadrantSiteOperator v) v).re / ‖v‖^2) s := by
  intro v
  let H := fun t => hamiltonian α (restoringHops C D x y (Real.exp t))
  let W := fun t => hamiltonian α (restoringVelocity C D x y (Real.exp t))
  let t := restoringHops C D x y (Real.exp s)
  have hm := hasDerivAt_gapLogPotential_moving α (H := H) (D := W)
    (fun t => hamiltonian_selfAdjoint α _) (fun t => hamiltonian_mem_magneticAlgebra α _)
    (fun t => hamiltonian_mem_magneticAlgebra α _) (restoringVelocity_hasDerivAt α C D x y)
    (restoringVelocity_continuous α C D x y) (restoringLogPath_contDiff α C D x y).contDiffAt hF hE
  rw [show planeRealGreen (H s) (F s) = 0 from hG, mul_zero, add_zero] at hm
  change HasDerivAt _ (-(originTrace (hamiltonian α (restoringVelocity C D x y (Real.exp s)) *
    resolvent (hamiltonian α t) (F s : ℂ))).re) s at hm
  rw [restoringVelocity_trace_force] at hm
  have hQ := congrArg Complex.re (quadrantForce_at_stationary_differentiated α t hE hG)
  change (quadrantForce α t (F s : ℂ)).re =
    (-(inner ℂ (quadrantSiteOperator v) v) / ((‖v‖^2 : ℝ) : ℂ)).re at hQ
  rw [Complex.div_ofReal_re, Complex.neg_re] at hQ
  have hs : -(2 * quadrantForce α t (F s : ℂ)).re =
      2 * (inner ℂ (quadrantSiteOperator v) v).re / ‖v‖^2 := by
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero, hQ]
    ring
  exact (hs ▸ hm).sub_const _

end ExtendedHarper
