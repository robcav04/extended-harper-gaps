import ExtendedHarper.ContinuousCircleDFZSuspend
import ExtendedHarper.JacobiCutBlockOscillation
import ExtendedHarper.JacobiCutBlockSpectrum

/-! The actual continuous-circle DFZ suspension has exactly the
strict-above finite eigenvalue increment between consecutive cuts.
There is no per-block comparison error. -/

noncomputable section
namespace ExtendedHarper
open Set Matrix
local notation "𝕋" => AddCircle PhasePeriod
local notation "𝕋₁" => AddCircle (1 : ℝ)
set_option maxHeartbeats 1650000

/-- The cut-to-cut increment of a global lift of the genuine
continuous-circle projective suspension. The block consists of the
sites k, ..., k+n; its two cut bonds are at k-1 and k+n. -/
theorem continuousCircleDFZ_cut_increment_eq_count
    (α : ℝ) (a b : C(𝕋, ℝ)) (E : ℝ) (ha : ∀ φ, 0 ≤ a φ)
    (hE : ∀ φ, (E : ℂ) ∉ spectrum ℂ (continuousCircleJacobi α a b φ))
    (g : ℝ × ℝ → ℝ) (hg : Continuous g)
    (hproj : ∀ z, (g z : 𝕋₁) = continuousCircleDFZSuspend α a b E ha hE z)
    (x : ℝ) (k n : ℕ) :
    let A := continuousCircleSample α a (unitPhase x)
    let B := continuousCircleSample α b (unitPhase x)
    A ((k : ℤ)-1) = 0 →
    A ((k : ℤ)+(n : ℤ)) = 0 →
    (∀ j : ℤ, 0 ≤ j → j < (n : ℤ) → 0 < A ((k : ℤ)+j)) →
    E ∉ spectrum ℝ
      (realJacobiFiniteMatrix (fun j => A ((k : ℤ)+(j : ℤ)))
        (fun j => B ((k : ℤ)+(j : ℤ))) (n+1)) →
    g (x,(k : ℝ)+(n : ℝ)+1)-g (x,(k : ℝ)) =
      ({i : Fin (n+1) | E < jacobiFiniteEigenvalues
        (fun j => A ((k : ℤ)+(j : ℤ))) (fun j => B ((k : ℤ)+(j : ℤ))) (n+1) i}.ncard : ℝ) := by
  intro A B hleft hright hpos hfin
  let φ := unitPhase x
  let J := continuousCircleJacobi α a b φ
  let W := rowUnstableData J E
  let a' (j : ℤ) := A ((k : ℤ)+j)
  let b' (j : ℤ) := B ((k : ℤ)+j)
  let V (j : ℕ) := W ((k : ℤ)+(j : ℤ))
  let L (t : ℝ) := g (x,(k : ℝ)+t)
  have hrow (f : Row) (j : ℤ) :
      J f j = (A (j-1) : ℂ)*f (j-1)+(B j : ℂ)*f j+(A j : ℂ)*f (j+1) :=
    continuousCircleJacobi_apply α a b φ f j
  have hs : IsSelfAdjoint J := continuousCircleJacobi_selfAdjoint α a b φ
  have hW (j : ℤ) : W j ≠ 0 := rowUnstableData_ne_zero (hE φ) hs hrow j
  have hInv (j : ℤ) : ∃ c : ℝ, c ≠ 0 ∧
      (jacobiDFZTransfer E (B j) (A (j-1)) (A j)).mulVec (W j) = c • W (j+1) :=
    rowUnstableData_invariant (hE φ) hs hrow ‖a‖ (continuousCircleSample_abs_le α a φ) j
  have hleft' : a' (-1) = 0 := hleft
  have hstart : realProjectiveValue (V 0) = realProjectiveValue (![1,0] : Fin 2 → ℝ) := by
    obtain ⟨c,hc,hI⟩ := hInv ((k : ℤ)-1)
    rw [hleft,sub_add_cancel] at hI
    have hv : jacobiDFZTransfer E (B ((k : ℤ)-1)) (A ((k : ℤ)-1-1)) 0 *ᵥ W ((k : ℤ)-1) ≠ 0 := by
      rw [hI]
      exact smul_ne_zero hc (hW _)
    have hh := jacobiCut_after_projective_horizontal E (B ((k : ℤ)-1)) (A ((k : ℤ)-1-1))
      (W ((k : ℤ)-1)) hv
    rw [hI,realProjectiveValue_smul _ hc] at hh
    simpa [V] using hh
  have hidx (j : ℤ) : (k : ℤ)+(j-1) = ((k : ℤ)+j)-1 := by ring
  have hstep (j : ℕ) (_ : j < n) : ∃ d : ℝ, d ≠ 0 ∧
      jacobiDFZTransfer E (b' j) (a' ((j : ℤ)-1)) (a' j) *ᵥ V j = d • V (j+1) := by
    simpa only [a',b',V,hidx,Nat.cast_add,Nat.cast_one,add_assoc] using hInv ((k : ℤ)+(j : ℤ))
  have hL : ContinuousOn L (Icc (0 : ℝ) ((n : ℝ)+1)) :=
    (hg.comp (continuous_const.prodMk (continuous_const.add continuous_id))).continuousOn
  have hLproj (j : ℕ) (_ : j ≤ n) (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      fourier 1 (L ((j : ℝ)+u) : 𝕋₁) =
        realProjectiveValue (jacobiSuspensionMatrix E (b' j) (a' ((j : ℤ)-1)) (a' j) u *ᵥ V j) := by
    let j' : ℤ := (k : ℤ)+(j : ℤ)
    have he : ((k : ℝ)+((j : ℝ)+u)) = (j' : ℝ)+u := by
      dsimp only [j']
      push_cast
      ring
    dsimp only [L]
    rw [he,hproj,fourier_continuousCircleDFZSuspend_strip α a b E ha hE x j' hu]
    simp only [a',b',V,hidx,j']
    rfl
  have hV₀ : V 0 ≠ 0 := hW _
  have h := jacobiCutBlockInvariantLift_increment_eq_count a' b' E n hpos hleft' hright
    hfin V hV₀ hstart hstep L hL hLproj
  simpa only [L,a',b',add_zero,add_assoc] using h

#print axioms continuousCircleDFZ_cut_increment_eq_count

/-- The global gap hypothesis supplies the needed finite-block spectral
exclusion by zero extension; no separate energy assumption is needed. -/
theorem continuousCircleDFZ_cut_increment_eq_count_of_gap
    (α : ℝ) (a b : C(𝕋, ℝ)) (E : ℝ) (ha : ∀ φ, 0 ≤ a φ)
    (hE : ∀ φ, (E : ℂ) ∉ spectrum ℂ (continuousCircleJacobi α a b φ))
    (g : ℝ × ℝ → ℝ) (hg : Continuous g)
    (hproj : ∀ z, (g z : 𝕋₁) = continuousCircleDFZSuspend α a b E ha hE z)
    (x : ℝ) (k n : ℕ) :
    let A := continuousCircleSample α a (unitPhase x)
    let B := continuousCircleSample α b (unitPhase x)
    A ((k : ℤ)-1) = 0 →
    A ((k : ℤ)+(n : ℤ)) = 0 →
    (∀ j : ℤ, 0 ≤ j → j < (n : ℤ) → 0 < A ((k : ℤ)+j)) →
    g (x,(k : ℝ)+(n : ℝ)+1)-g (x,(k : ℝ)) =
      ({i : Fin (n+1) | E < jacobiFiniteEigenvalues
        (fun j => A ((k : ℤ)+(j : ℤ))) (fun j => B ((k : ℤ)+(j : ℤ))) (n+1) i}.ncard : ℝ) := by
  intro A B hleft hright hpos
  apply continuousCircleDFZ_cut_increment_eq_count α a b E ha hE g hg hproj x k n hleft hright hpos
  let φ := unitPhase x + longitudinalRotation α (k : ℤ)
  let J := continuousCircleJacobi α a b φ
  let a' (j : ℤ) := A ((k : ℤ)+j)
  let b' (j : ℤ) := B ((k : ℤ)+j)
  have ha' (j : ℤ) : continuousCircleSample α a φ j = a' j := by
    dsimp only [φ,a',A]
    rw [continuousCircleSample_rotate,add_comm j]
  have hb' (j : ℤ) : continuousCircleSample α b φ j = b' j := by
    dsimp only [φ,b',B]
    rw [continuousCircleSample_rotate,add_comm j]
  have hrow (f : Row) (j : ℤ) :
      J f j = (a' (j-1) : ℂ)*f (j-1)+(b' j : ℂ)*f j+(a' j : ℂ)*f (j+1) := by
    rw [continuousCircleJacobi_apply α a b φ,ha',hb',ha']
  have hr : a' (((n+1 : ℕ) : ℤ)-1) = 0 := by simpa [a'] using hright
  change E ∉ spectrum ℝ (realJacobiFiniteMatrix (fun j => a' j) (fun j => b' j) (n+1))
  rw [(realJacobiFiniteMatrix_isHermitian _ _ _).spectrum_real_eq_range_eigenvalues]
  rintro ⟨i,hi⟩
  exact jacobiFinite_cut_eigenvalue_ne_of_notMem_spectrum hrow hleft hr (hE φ) i hi.symm

#print axioms continuousCircleDFZ_cut_increment_eq_count_of_gap
end ExtendedHarper
