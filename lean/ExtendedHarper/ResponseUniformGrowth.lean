import ExtendedHarper.ResponseUniformWaves
import ExtendedHarper.ResponseGrowthScale
import ExtendedHarper.ResponseLyapunovGauge
import ExtendedHarper.ResponseWeakHeight

/-! Real Lyapunov response of the weak waves, on the same tuned
graph as the physical opening. The phase-orbit products are reflected
ordinary divided row transfers. -/

noncomputable section
namespace ExtendedHarper

open MeasureTheory Filter Topology Set
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate
local notation "𝕋" => AddCircle PhasePeriod
local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℂ

private theorem growthCarrier_next (t : ℂ) (j : ℤ) :
    complexCarrier t (j+1) =
      complexCarrier t j * complexCarrier t 1 := by
  unfold complexCarrier
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem growthCarrier_prev (t : ℂ) (j : ℤ) :
    complexCarrier t (j-1) =
      complexCarrier t j * (complexCarrier t 1)⁻¹ := by
  unfold complexCarrier
  rw [← Complex.exp_neg, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Dividing the physical defect by the same complex exponential as
the wave gives exactly the normalized residual consumed by the cone. -/
theorem response_demodulated_stencil (β : ℤ → ℂ) (V : ℤ → ℝ)
    (E t : ℂ) (W : ℤ → ℂ) (j : ℤ) :
    let a := complexCarrier t 1
    let u := fun j => W j / complexCarrier t j
    waveDefect β (fun l => (V l : ℂ)) E W j / complexCarrier t j =
      (E-(V j : ℂ))*u j - conj (β (j-1))*(a⁻¹*u (j-1)) - β j*a*u (j+1) := by
  intro a u
  have hz (l : ℤ) : complexCarrier t l ≠ 0 := Complex.exp_ne_zero _
  have ha : a ≠ 0 := hz 1
  unfold waveDefect
  dsimp only [u]
  rw [growthCarrier_prev, growthCarrier_next]
  change _ = (E-(V j : ℂ))*(W j / complexCarrier t j) -
    conj (β (j-1))*(a⁻¹*(W (j-1)/(complexCarrier t j*a⁻¹))) -
    β j*a*(W (j+1)/(complexCarrier t j*a))
  field_simp [hz j,ha]
  ring

theorem growth_velocity_eq (α C : ℝ) (n m : ℤ) (hC : 0 < C)
    (hh : 0 < m.natAbs) (hN₀ : 0 < (n : ℝ)+(m : ℝ)*α) (hN₁ : (n : ℝ)+(m : ℝ)*α < 1) :
    responseVelocity α C n m = 2*C*Real.sin (Real.pi*(1-((n : ℝ)+(m : ℝ)*α))) := by
  obtain ⟨hv, iPlus, iMinus, hd, -, hp, hm⟩ :=
    responseActual_order_speed α C n m hC hh hN₀ hN₁
  have hs : 0 < Real.sin (Real.pi*(1-((n : ℝ)+(m : ℝ)*α))) :=
    pos_of_mul_pos_right hv (show 0 ≤ 2*C by positivity)
  unfold responseVelocity
  fin_cases iPlus <;> fin_cases iMinus
  · exact (hd rfl).elim
  · change Real.sin (harmonicMomentum (Real.pi*α) (1-n) m.natAbs 0) = _ at hp
    rw [hp, abs_of_pos hs]
  · change Real.sin (harmonicMomentum (Real.pi*α) (1-n) m.natAbs 0) = _ at hm
    rw [hm, abs_neg, abs_of_pos hs]
  · exact (hd rfl).elim

end ExtendedHarper
