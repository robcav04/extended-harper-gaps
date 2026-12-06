import ExtendedHarper.AnalyticDetDoubleCover
import ExtendedHarper.AnalyticDetSquareRoot

/-! Holomorphic determinant normalization on the doubled phase circle for
arbitrary periodic nonsingular strip cocycles. -/

noncomputable section
namespace ExtendedHarper
open Set
open scoped Matrix Matrix.Norms.L2Operator
local notation "𝕋" => AddCircle PhasePeriod
local notation "𝕋₂" => AddCircle (PhasePeriod+PhasePeriod)
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℂ

/-- Along any horizontal line of a periodic nonsingular strip cocycle, the
holomorphic determinant-one cocycle descends to the doubled circle. The
translation is by the same real distance on both circles, and the finite
product norm agrees pointwise with the modulus-normalized original product. -/
theorem analyticStripDetCover_of_branch {l r γ : ℝ} {F : ℂ → M₂}
    {A : JacobiCocycle} {g : ℂ → ℂ}
    (hγ : γ ∈ Ioo l r) (hA : Continuous A)
    (hreal : ∀ t : ℝ, A (t : 𝕋) = F ((t : ℂ)+(γ : ℂ)*Complex.I))
    (hF0 : ∀ z ∈ analyticDetStrip l r, (F z).det ≠ 0)
    (hgs : ∀ z ∈ analyticDetStrip l r, g z ^ 2 = (F z).det)
    (hHa : ∀ i j, AnalyticOnNhd ℂ (fun z => (g z)⁻¹ * F z i j) (analyticDetStrip l r))
    (hHp : ∀ z ∈ analyticDetStrip l r,
      (g (z+(PhasePeriod : ℂ)+(PhasePeriod : ℂ)))⁻¹ •
        F (z+(PhasePeriod : ℂ)+(PhasePeriod : ℂ)) = (g z)⁻¹ • F z) :
    ∃ B : 𝕋₂ → M₂, Continuous B ∧
      (∀ t : ℝ, B (t : 𝕋₂) = (g ((t : ℂ)+(γ : ℂ)*Complex.I))⁻¹ •
        F ((t : ℂ)+(γ : ℂ)*Complex.I)) ∧
      (∀ (ω : ℝ) (φ : 𝕋₂) (n : ℕ),
        ‖analyticDetOrbitProduct B (fun j : ℕ => φ + j • (ω : 𝕋₂)) n‖ =
          ‖jacobiCocycleProduct (avalancheNormalize ∘ A) (ω : 𝕋) n
            (analyticDetDoubleCover PhasePeriod φ)‖) ∧
      ∀ ω : ℝ, analyticDetCoverLyapunov B (ω : 𝕋₂) =
        cocycleLyapunov (avalancheNormalize ∘ A) (ω : 𝕋) := by
  let z (t : ℝ) : ℂ := (t : ℂ)+(γ : ℂ)*Complex.I
  have hz (t : ℝ) : z t ∈ analyticDetStrip l r := by
    simpa [z,analyticDetStrip,Complex.add_im,Complex.mul_im] using hγ
  let H (w : ℂ) : M₂ := (g w)⁻¹ • F w
  have hperiod : Function.Periodic (H ∘ z) (PhasePeriod+PhasePeriod) := by
    intro t
    have he : z (t+(PhasePeriod+PhasePeriod)) =
        z t+(PhasePeriod : ℂ)+(PhasePeriod : ℂ) := by simp [z]; ring
    simpa [Function.comp_def,he,H] using hHp (z t) (hz t)
  let B := hperiod.lift
  have hB (t : ℝ) : B (t : 𝕋₂) = H (z t) := Function.Periodic.lift_coe _ _
  have hBc : Continuous B := isQuotientMap_quotient_mk'.continuous_iff.mpr (by
    change Continuous (fun t : ℝ => B (t : 𝕋₂))
    simp_rw [hB]
    apply continuous_matrix
    intro i j
    apply continuous_iff_continuousAt.mpr
    intro t
    have hzc : Continuous z := by dsimp only [z]; fun_prop
    exact ((hHa i j (z t) (hz t)).continuousAt.comp (hzc.continuousAt)))
  have hD (φ : 𝕋) : (A φ).det ≠ 0 := by
    obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective φ
    exact hreal t ▸ hF0 (z t) (hz t)
  have hprod (ω : ℝ) (φ : 𝕋₂) (n : ℕ) :
      ‖analyticDetOrbitProduct B (fun j : ℕ => φ + j • (ω : 𝕋₂)) n‖ =
        ‖jacobiCocycleProduct (avalancheNormalize ∘ A) (ω : 𝕋) n
          (analyticDetDoubleCover PhasePeriod φ)‖ := by
    obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective φ
    let w (j : ℕ) : ℝ := t + j • ω
    have hω (j : ℕ) : ((t : 𝕋₂) + j • (ω : 𝕋₂)) = (w j : 𝕋₂) := by simp [w]
    have hω' (j : ℕ) : analyticDetDoubleCover PhasePeriod (t : 𝕋₂) +
        j • (ω : 𝕋) = (w j : 𝕋) := by simp [w]
    rw [jacobiCocycleProduct_eq_analyticDetOrbitProduct]
    have hleft (m : ℕ) :
        analyticDetOrbitProduct B (fun j : ℕ => (t : 𝕋₂) + j • (ω : 𝕋₂)) m =
          analyticDetOrbitProduct H (z ∘ w) m := by
      induction m with
      | zero => rfl
      | succ m ih =>
        simp only [analyticDetOrbitProduct,ih,Function.comp_apply]
        rw [hω,hB]
    have hright (m : ℕ) :
        analyticDetOrbitProduct (avalancheNormalize ∘ A)
          (fun j : ℕ => analyticDetDoubleCover PhasePeriod (t : 𝕋₂) + j • (ω : 𝕋)) m =
          analyticDetOrbitProduct (avalancheNormalize ∘ F) (z ∘ w) m := by
      induction m with
      | zero => rfl
      | succ m ih =>
        simp only [analyticDetOrbitProduct]
        rw [ih]
        simp only [Function.comp_apply,hω',hreal,z]
    change ‖analyticDetOrbitProduct B (fun j : ℕ => (t : 𝕋₂) + j • (ω : 𝕋₂)) n‖ =
      ‖analyticDetOrbitProduct (avalancheNormalize ∘ A)
        (fun j : ℕ => analyticDetDoubleCover PhasePeriod (t : 𝕋₂) + j • (ω : 𝕋)) n‖
    rw [hleft,hright]
    apply analyticDetOrbitProduct_norm_eq _ g
    · intro j hn
      have hj := hgs (z (w j)) (hz (w j))
      change g (z (w j)) = 0 at hn
      exact hF0 _ (hz (w j)) (by rw [← hj,hn]; norm_num)
    · exact fun j => hgs (z (w j)) (hz (w j))
  refine ⟨B,hBc,hB,hprod,fun ω => ?_⟩
  rw [← analyticDetDoubleCover_coe PhasePeriod ω]
  have hd : Continuous (fun θ => Real.sqrt ‖(A θ).det‖) :=
    Real.continuous_sqrt.comp hA.matrix_det.norm
  have hi := hd.inv₀ (fun θ => (Real.sqrt_pos.mpr (norm_pos_iff.mpr (hD θ))).ne')
  have hc : Continuous (avalancheNormalize ∘ A) := (Complex.continuous_ofReal.comp hi).smul hA
  apply analyticDetCoverLyapunov_eq _ _ _ hc
  simpa only [analyticDetDoubleCover_coe] using hprod ω

/-- The general strip normalization used in the nonsingular continuity
argument: choose a holomorphic determinant square root and normalize on the
doubled strip, then preserve the normalized Lyapunov exponent exactly on the
horizontal slice. -/
theorem analyticStripDetCover_normalize {l r γ : ℝ} (hγ : γ ∈ Ioo l r)
    (F : ℂ → M₂) (A : JacobiCocycle)
    (hF : ∀ i j, DifferentiableOn ℂ (fun z => F z i j) (analyticDetStrip l r))
    (hF0 : ∀ z ∈ analyticDetStrip l r, (F z).det ≠ 0)
    (hFp : ∀ z ∈ analyticDetStrip l r, F (z + (PhasePeriod : ℂ)) = F z)
    (hA : Continuous A)
    (hreal : ∀ t : ℝ, A (t : 𝕋) = F ((t : ℂ)+(γ : ℂ)*Complex.I)) :
    ∃ H : ℂ → M₂,
      (∀ i j, AnalyticOnNhd ℂ (fun z => H z i j) (analyticDetStrip l r)) ∧
      (∀ z ∈ analyticDetStrip l r, (H z).det = 1) ∧
      (∀ z ∈ analyticDetStrip l r, H (z+(PhasePeriod : ℂ)+(PhasePeriod : ℂ)) = H z) ∧
      ∃ B : 𝕋₂ → M₂, Continuous B ∧
        (∀ t : ℝ, B (t : 𝕋₂) = H ((t : ℂ)+(γ : ℂ)*Complex.I)) ∧
        (∀ (ω : ℝ) (φ : 𝕋₂) (n : ℕ),
          ‖analyticDetOrbitProduct B (fun j : ℕ => φ + j • (ω : 𝕋₂)) n‖ =
            ‖jacobiCocycleProduct (avalancheNormalize ∘ A) (ω : 𝕋) n
              (analyticDetDoubleCover PhasePeriod φ)‖) ∧
        ∀ ω : ℝ, analyticDetCoverLyapunov B (ω : 𝕋₂) =
          cocycleLyapunov (avalancheNormalize ∘ A) (ω : 𝕋) := by
  obtain ⟨g,_,hgs,_,hHa,hHd,hHp⟩ :=
    analyticDetSquareRoot_normalize (hγ.1.trans hγ.2) F hF hF0 hFp
  refine ⟨fun z => (g z)⁻¹ • F z,hHa,hHd,hHp,?_⟩
  exact analyticStripDetCover_of_branch hγ hA hreal hF0 hgs hHa hHp

#print axioms analyticStripDetCover_normalize
end ExtendedHarper
