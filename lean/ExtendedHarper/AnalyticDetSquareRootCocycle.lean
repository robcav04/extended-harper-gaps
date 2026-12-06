import ExtendedHarper.AvalancheDetNormalization

/-! A chosen determinant square root and the positive modulus-normalizer
only differ by unit scalar factors. This exact identity holds for every
finite product, including products on a doubled period. -/

noncomputable section
namespace ExtendedHarper
open scoped Matrix Matrix.Norms.L2Operator

local notation "M₂" => Matrix (Fin 2) (Fin 2) ℂ

/-- The phase relating the holomorphic and positive normalizers. -/
def analyticDetRootPhase (A : M₂) (g : ℂ) : ℂ :=
  ((Real.sqrt ‖A.det‖ : ℝ) : ℂ) * g⁻¹

theorem analyticDetRootPhase_norm (A : M₂) (g : ℂ) (hg : g ≠ 0)
    (hsq : g^2 = A.det) : ‖analyticDetRootPhase A g‖ = 1 := by
  rw [analyticDetRootPhase,norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), ← hsq, norm_pow, Real.sqrt_sq (norm_nonneg g),
    mul_inv_cancel₀ (norm_ne_zero_iff.mpr hg)]

theorem analyticDetRootPhase_smul (A : M₂) (g : ℂ) (hg : g ≠ 0)
    (hsq : g^2 = A.det) :
    analyticDetRootPhase A g • avalancheNormalize A = g⁻¹ • A := by
  have hp : Real.sqrt ‖A.det‖ ≠ 0 := by
    rw [← hsq,norm_pow,Real.sqrt_sq (norm_nonneg g),norm_ne_zero_iff]
    exact hg
  rw [analyticDetRootPhase,avalancheNormalize,smul_smul,Complex.ofReal_inv,mul_right_comm,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hp),one_mul]

/-- Product of a sequence of orbit samples, with the latest on the left. -/
def analyticDetOrbitProduct {X : Type*} (A : X → M₂) (orbit : ℕ → X) : ℕ → M₂
  | 0 => 1
  | n+1 => A (orbit n) * analyticDetOrbitProduct A orbit n

theorem analyticDetOrbitProduct_eq_phase_smul {X : Type*} (A : X → M₂) (g : X → ℂ)
    (orbit : ℕ → X) (hg : ∀ j, g (orbit j) ≠ 0)
    (hsq : ∀ j, g (orbit j)^2 = (A (orbit j)).det) (n : ℕ) :
    ∃ c : ℂ, ‖c‖ = 1 ∧
      analyticDetOrbitProduct (fun z => (g z)⁻¹ • A z) orbit n =
        c • analyticDetOrbitProduct (avalancheNormalize ∘ A) orbit n := by
  induction n with
  | zero => exact ⟨1, norm_one, by simp [analyticDetOrbitProduct]⟩
  | succ n ih =>
    obtain ⟨c,hc,he⟩ := ih
    let d := analyticDetRootPhase (A (orbit n)) (g (orbit n))
    refine ⟨d*c, by rw [norm_mul,analyticDetRootPhase_norm _ _ (hg n) (hsq n),hc,mul_one],?_⟩
    simp only [analyticDetOrbitProduct,Function.comp_def]
    rw [he,← analyticDetRootPhase_smul _ _ (hg n) (hsq n)]
    rw [smul_mul_assoc,mul_smul_comm,smul_smul]
    rfl

theorem analyticDetOrbitProduct_norm_eq {X : Type*} (A : X → M₂) (g : X → ℂ)
    (orbit : ℕ → X) (hg : ∀ j, g (orbit j) ≠ 0)
    (hsq : ∀ j, g (orbit j)^2 = (A (orbit j)).det) (n : ℕ) :
    ‖analyticDetOrbitProduct (fun z => (g z)⁻¹ • A z) orbit n‖ =
      ‖analyticDetOrbitProduct (avalancheNormalize ∘ A) orbit n‖ := by
  obtain ⟨c,hc,h⟩ := analyticDetOrbitProduct_eq_phase_smul A g orbit hg hsq n
  rw [h,norm_smul,hc,one_mul]

theorem jacobiCocycleProduct_eq_analyticDetOrbitProduct (A : JacobiCocycle)
    (ω : AddCircle PhasePeriod) (n : ℕ) (φ : AddCircle PhasePeriod) :
    jacobiCocycleProduct A ω n φ = analyticDetOrbitProduct A (fun j : ℕ => φ+j • ω) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [jacobiCocycleProduct,analyticDetOrbitProduct,ih]

theorem analyticDetJacobiProduct_norm_eq (A : JacobiCocycle) (g : AddCircle PhasePeriod → ℂ)
    (ω : AddCircle PhasePeriod) (n : ℕ) (φ : AddCircle PhasePeriod)
    (hg : ∀ j : ℕ, g (φ+j • ω) ≠ 0)
    (hsq : ∀ j : ℕ, g (φ+j • ω)^2 = (A (φ+j • ω)).det) :
    ‖jacobiCocycleProduct (fun z => (g z)⁻¹ • A z) ω n φ‖ =
      ‖jacobiCocycleProduct (avalancheNormalize ∘ A) ω n φ‖ := by
  simp only [jacobiCocycleProduct_eq_analyticDetOrbitProduct]
  exact analyticDetOrbitProduct_norm_eq A g (fun j : ℕ => φ+j • ω) hg hsq n

theorem analyticDetJacobiLogMean_eq (A : JacobiCocycle) (g : AddCircle PhasePeriod → ℂ)
    (ω : AddCircle PhasePeriod) (n : ℕ) (hg : ∀ φ, g φ ≠ 0)
    (hsq : ∀ φ, g φ^2 = (A φ).det) :
    jacobiCocycleLogMean (fun z => (g z)⁻¹ • A z) ω n =
      jacobiCocycleLogMean (avalancheNormalize ∘ A) ω n := by
  unfold jacobiCocycleLogMean
  congr 1
  funext φ
  rw [analyticDetJacobiProduct_norm_eq A g ω n φ (fun _ => hg _) (fun _ => hsq _)]

#print axioms analyticDetOrbitProduct_norm_eq
#print axioms analyticDetJacobiLogMean_eq
end ExtendedHarper
