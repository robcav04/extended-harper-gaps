import ExtendedHarper.CocycleLevelPolynomials
import ExtendedHarper.PhasePolynomial

/-! Degree control for unnormalized cocycle products and their norm levels. -/

noncomputable section
namespace ExtendedHarper
open scoped Matrix Matrix.Norms.L2Operator
local notation "𝕋" => AddCircle PhasePeriod
set_option maxHeartbeats 1000000

theorem phasePolynomial_cocycle_entry (A : JacobiCocycle) (ω : 𝕋) (D : ℕ)
    (hA : ∀ i j, PhasePolynomial D (fun θ => A θ i j)) (n : ℕ) (i j : Fin 2) :
    PhasePolynomial (D*n) (fun θ => jacobiCocycleProduct A ω n θ i j) := by
  induction n generalizing i j with
  | zero =>
    simpa only [jacobiCocycleProduct,Nat.mul_zero] using PhasePolynomial.constant ((1 : Matrix (Fin 2) (Fin 2) ℂ) i j)
  | succ n ih =>
    simp only [jacobiCocycleProduct,Matrix.mul_apply,Nat.mul_succ,add_comm (D*n)]
    apply PhasePolynomial.sum
    intro k _
    exact ((hA i k).translate (n • ω)).mul (ih k j)

theorem phasePolynomial_det (A : JacobiCocycle) {d : ℕ}
    (hA : ∀ i j, PhasePolynomial d (fun θ => A θ i j)) :
    PhasePolynomial (d+d) (fun θ => (A θ).det) := by
  simpa only [Matrix.det_fin_two] using ((hA 0 0).mul (hA 1 1)).sub ((hA 0 1).mul (hA 1 0))

theorem PhasePolynomial.norm_sq {F : 𝕋 → ℂ} {d : ℕ} (h : PhasePolynomial d F) :
    PhasePolynomial (d+d) (fun θ => ((‖F θ‖ ^ 2 : ℝ) : ℂ)) := by
  convert h.mul h.conj using 1
  funext θ
  rw [Complex.mul_conj,Complex.sq_norm]

theorem phasePolynomial_gramTrace (A : JacobiCocycle) {d : ℕ}
    (hA : ∀ i j, PhasePolynomial d (fun θ => A θ i j)) :
    PhasePolynomial (d+d) (fun θ => (gramTrace (A θ) : ℂ)) := by
  simp only [gramTrace_eq_sum_sq,Complex.ofReal_sum]
  apply PhasePolynomial.sum
  intro i _
  apply PhasePolynomial.sum
  intro j _
  exact (hA j i).norm_sq

def normalizedLevelTest (A : JacobiCocycle) (r : ℝ) (θ : 𝕋) : ℝ :=
  (gramTrace (A θ))^2 - ‖(A θ).det‖^2*(r^2+(r^2)⁻¹)^2

theorem phasePolynomial_normalizedLevelTest (A : JacobiCocycle) {d : ℕ}
    (hA : ∀ i j, PhasePolynomial d (fun θ => A θ i j)) (r : ℝ) :
    PhasePolynomial ((d+d)+(d+d)) (fun θ => (normalizedLevelTest A r θ : ℂ)) := by
  have hG := phasePolynomial_gramTrace A hA
  have hD := (phasePolynomial_det A hA).norm_sq
  convert (hG.mul hG).sub (hD.const_mul (((r^2+(r^2)⁻¹)^2 : ℝ) : ℂ)) using 1
  funext θ
  simp only [normalizedLevelTest,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_pow,pow_two]
  ring

theorem normalizedLevelTest_zero_bound (A : JacobiCocycle) {d : ℕ}
    (hA : ∀ i j, PhasePolynomial d (fun θ => A θ i j)) (r : ℝ) :
    (∀ θ, normalizedLevelTest A r θ = 0) ∨
      ∃ S : Finset 𝕋, S.card ≤ 8*d ∧ ∀ θ, normalizedLevelTest A r θ = 0 → θ ∈ S := by
  rcases (phasePolynomial_normalizedLevelTest A hA r).zero_bound with h | ⟨S,hcard,hS⟩
  · left
    intro θ
    exact Complex.ofReal_eq_zero.mp (h θ)
  · exact Or.inr ⟨S,by omega,fun θ hθ => hS θ (Complex.ofReal_eq_zero.mpr hθ)⟩

#print axioms normalizedLevelTest_zero_bound
end ExtendedHarper
