import ExtendedHarper.ScalarThoulessReal
import ExtendedHarper.SignTransport

/-! Theorem 4.1 from its steps: the scalar Thouless formula with mean logarithmic bond
`log C` and nonnegativity of the exponent (Step 1), the free chain, and the zero
exponent on the spectrum for a coupled path (Steps 2 and 3), which is the hypothesis
`PhysicalNonfreeVanishing` here. -/

noncomputable section
namespace ExtendedHarper
open MeasureTheory Filter Topology
open scoped Matrix Matrix.Norms.L2Operator
local notation "𝕋" => AddCircle PhasePeriod
local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)

def physicalDividedLyapunov (α C D x y s : ℝ) (E : ℂ) : ℝ :=
  dividedScalarLyapunov
    (fun φ => diagonalBond α (restoringHops C D x y s) φ 0)
    (fun φ => eastwardSiteEnergy α (restoringHops C D x y s) φ 0)
    (longitudinalRotation α 1) E

theorem physicalDividedLyapunov_nonneg (α C D x y s E : ℝ)
    (hC : 0 < C) (hD : |D| ≤ C) (hx : |x| ≤ C+D) (hs : s ∈ Set.Icc 0 1) :
    0 ≤ physicalDividedLyapunov α C D x y s (E : ℂ) := by
  let t := restoringHops C D x y s
  let b (φ : 𝕋) := diagonalBond α t φ 0
  let V (φ : 𝕋) := eastwardSiteEnergy α t φ 0
  let ω := longitudinalRotation α 1
  have hb : ∀ᵐ φ ∂μ₀, b φ ≠ 0 := by
    filter_upwards [restoringCircleBond_ae_ne_zero hC D x s α] with φ hφ
    change diagonalBond α (restoringHops C D x y s) φ 0 ≠ 0
    rw [← norm_ne_zero_iff, restoringDiagonalBond_norm]
    exact norm_ne_zero_iff.mpr hφ
  have hlog : Integrable (fun φ => Real.log ‖b φ‖) μ₀ := by
    change Integrable (fun φ : 𝕋 =>
      Real.log ‖diagonalBond α (restoringHops C D x y s) φ 0‖) μ₀
    simp_rw [restoringDiagonalBond_norm]
    exact restoringCircleBond_log_integrable C D x s α
  have hc : Continuous b := by
    change Continuous (fun φ : 𝕋 => diagonalBond α t φ 0)
    unfold diagonalBond eastwardWeight
    exact (continuous_const.add (((fourier 1).continuous.const_mul _).const_mul _)).add
      (((fourier 2).continuous.const_mul _).const_mul _)
  have hV : Continuous V := eastwardSite_continuous_phase α t 0
  exact dividedJacobi_growth_nonneg b V ω (E : ℂ) hb hlog _ rfl
    (fun n => (dividedScalarProduct_log_integrable b V ω (E : ℂ) hc hV hb hlog n).1)
    (southeastThouless_real α C D x y s E hC hD hx hs).1

/-- The all-energy lower bound requires no on-spectrum theorem. -/
theorem physicalPotential_logC_le (α C D x y s E : ℝ)
    (hC : 0 < C) (hD : |D| ≤ C) (hx : |x| ≤ C+D) (hs : s ∈ Set.Icc 0 1) :
    (Real.log C : EReal) ≤ siteLogPotential
      (siteEnergyMeasure (hamiltonian α (restoringHops C D x y s))
        (hamiltonian_selfAdjoint α (restoringHops C D x y s))) E := by
  rw [(southeastThouless_real α C D x y s E hC hD hx hs).2, EReal.coe_le_coe_iff]
  have hn := physicalDividedLyapunov_nonneg α C D x y s E hC hD hx hs
  unfold physicalDividedLyapunov at hn
  linarith

/-- This is the non-free physical on-spectrum vanishing still supplied
by the real-phase Jitomirskaya–Marx argument. The free case is not assumed. -/
def PhysicalNonfreeVanishing (α C D x y : ℝ) : Prop :=
  ∀ s ∈ Set.Icc (0 : ℝ) 1, ¬ (s*x = 0 ∧ s*y = 0 ∧ s^2*D = 0) →
    ∀ E : ℝ, (E : ℂ) ∈ spectrum ℂ (hamiltonian α (restoringHops C D x y s)) →
      physicalDividedLyapunov α C D x y s (E : ℂ) = 0

theorem restoringFloor_of_nonfreeVanishing {α C D x y : ℝ}
    (hC : 0 < C) (hD : |D| ≤ C) (hx : |x| ≤ C+D)
    (hJM : PhysicalNonfreeVanishing α C D x y) :
    RestoringFloor α C D x y := by
  intro t ht E
  let s := Real.exp t
  have hs : s ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(Real.exp_pos t).le, Real.exp_le_one_iff.mpr ht⟩
  refine ⟨physicalPotential_logC_le α C D x y s E hC hD hx hs, ?_⟩
  intro hE
  have hT := southeastThouless_real α C D x y s E hC hD hx hs
  have hzero : physicalDividedLyapunov α C D x y s (E : ℂ) = 0 := by
    by_cases hf : s*x = 0 ∧ s*y = 0 ∧ s^2*D = 0
    · exact tendsto_nhds_unique hT.1 (freeSoutheast_spectral_zero_growth
        hC hf.1 hf.2.1 hf.2.2 hE)
    · exact hJM s hs hf E hE
  change siteLogPotential (siteEnergyMeasure (hamiltonian α (restoringHops C D x y s))
    (hamiltonian_selfAdjoint α (restoringHops C D x y s))) E = _
  rw [hT.2]
  change ((physicalDividedLyapunov α C D x y s (E : ℂ) + Real.log C : ℝ) : EReal) = _
  rw [hzero, zero_add]

theorem floorInputs_of_nonfreeVanishing
    (hJM : ∀ (α : ℝ), Irrational α → ∀ (C D x y : ℝ),
      0 < C → |D| ≤ C → |x| ≤ C+D → |y| ≤ C+D →
        PhysicalNonfreeVanishing α C D x y) : FloorInputs := by
  intro α hα C D x y hC hD hx hy
  exact restoringFloor_of_nonfreeVanishing hC hD hx (hJM α hα C D x y hC hD hx hy)

end ExtendedHarper
