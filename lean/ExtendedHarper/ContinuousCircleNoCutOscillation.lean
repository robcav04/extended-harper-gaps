import ExtendedHarper.JacobiZeroNodeLift
import ExtendedHarper.JacobiZeroNodeSturm
import ExtendedHarper.JacobiCofinalOscillation
import ExtendedHarper.ProjectiveLiftComparison
import ExtendedHarper.ContinuousCircleDFZPhase

/-! Fixed-energy winding comparison, allowing isolated zero Dirichlet
nodes. Only the finite terminal index is required to be nonzero. -/

noncomputable section
open Matrix Set Filter Topology Finset
open scoped ComplexConjugate
namespace ExtendedHarper
set_option maxHeartbeats 2000000

private theorem periodOne_fourier_injective' :
    Function.Injective (fun x : AddCircle (1 : ℝ) => fourier 1 x) := by
  intro x y h
  apply AddCircle.injective_toCircle one_ne_zero
  apply Subtype.ext
  simpa only [fourier_apply,one_zsmul] using h

private theorem dirichletLiftOffset_eq_sturm_count_terminal (a b : ℤ → ℝ) (E : ℝ) (N : ℕ)
    (ha : ∀ j, 0 < a j) (hN : dirichletPair a b E N 0 ≠ 0) :
    dirichletLiftOffset a b E (N+1) =
      ({i : Fin N | E < jacobiFiniteEigenvalues (fun j => a (j : ℤ)) (fun j => b (j : ℤ)) N i}.ncard : ℤ) := by
  let v := jacobiDirichletResponse (fun j => a (j : ℤ)) (fun j => b (j : ℤ)) E
  rw [dirichletLiftOffset,Finset.sum_range_succ',
    principalProjectiveAngle_half_floor_all (dirichletPair_ne_zero a b E ha 0)]
  have h0 : dirichletPair a b E 0 1 = 0 := rfl
  have h1 : dirichletPair a b E 0 0 = 1 := rfl
  simp only [h0,h1,one_mul,one_ne_zero,lt_irrefl,or_self,ite_false,add_zero]
  have hflip (j : ℕ) :
      ⌊principalProjectiveAngle (dirichletPair a b E (j+1))+1/2⌋ =
        jacobiNodeRise v j := by
    rw [principalProjectiveAngle_half_floor_all (dirichletPair_ne_zero a b E ha (j+1))]
    change (if v (j+1)=0 ∨ v (j+1)*(if j+1=0 then 0 else v (j+1-1))<0
      then (1 : ℤ) else 0) = _
    simp only [Nat.add_one_ne_zero,ite_false,Nat.add_sub_cancel,jacobiNodeRise,mul_comm]
  simp_rw [hflip]
  exact (jacobiFinite_sturm_count_zero_nodes _ _ E N (fun j => ha j) hN).symm

/-- The finite oscillation estimate at the given gap energy; the
interpolated Dirichlet line may have internal zeros. -/
theorem continuousCircleDrift_count_bound_terminal (α : ℝ) (a b : C(AddCircle PhasePeriod,ℝ))
    (E : ℝ) (hE : ∀ φ, (E : ℂ) ∉ spectrum ℂ (continuousCircleJacobi α a b φ))
    (φ : AddCircle PhasePeriod) {g : ℝ → ℝ} (hg : Continuous g)
    (hG : ∀ (j : ℕ) (u : ℝ), u ∈ Set.Icc 0 1 →
      fourier 1 (g ((j : ℝ)+u) : AddCircle (1 : ℝ)) =
        continuousCircleDFZLocalValue α a b E (φ+longitudinalRotation α (j : ℤ),u))
    {ρ B : ℝ}
    (hB : ∀ N : ℕ, |g N-g 0-(N : ℝ)*ρ| ≤ B)
    (ha : ∀ j, 0 < continuousCircleSample α a φ j)
    (N : ℕ)
    (hN : dirichletPair (continuousCircleSample α a φ)
      (continuousCircleSample α b φ) E N 0 ≠ 0) :
      |({i : Fin N | E < jacobiFiniteEigenvalues
          (fun j => continuousCircleSample α a φ (j : ℤ))
          (fun j => continuousCircleSample α b φ (j : ℤ)) N i}.ncard : ℝ) -
        (N : ℝ)*ρ| ≤ B+2+|ρ| := by
  let J := continuousCircleJacobi α a b φ
  let A := continuousCircleSample α a φ
  let B' := continuousCircleSample α b φ
  let M := fun j : ℤ => jacobiSuspensionMatrix E (B' j) (A (j-1)) (A j)
  let W := fun j : ℤ => rowUnstableData J E j
  let V := dirichletPair A B' E
  let d := dirichletGlobalLift A B' E
  have hp (j : ℤ) : 0 < A j := ha j
  have hJ : (E : ℂ) ∉ spectrum ℂ J := hE φ
  have hsa := continuousCircleJacobi_selfAdjoint α a b φ
  have hrow := continuousCircleJacobi_apply α a b φ
  have hw (j : ℤ) : W j ≠ 0 := rowUnstableData_ne_zero hJ hsa (a := A) (b := B') hrow j
  have hv (j : ℕ) : V j ≠ 0 := dirichletPair_ne_zero A B' E hp j
  have hBound (j : ℤ) : |A j| ≤ ‖a‖ := continuousCircleSample_abs_le α a φ j
  have hgproj (j : ℕ) (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
      fourier 1 (g ((j : ℝ)+u) : AddCircle (1 : ℝ)) = realProjectiveValue (M j u *ᵥ W j) := by
    rw [hG j u hu]
    let ψ := φ+longitudinalRotation α (j : ℤ)
    have hK : (E : ℂ) ∉ spectrum ℂ (continuousCircleJacobi α a b ψ) := hE ψ
    have hshift := rowUnstableData_shift hJ hK (j : ℤ)
      (continuousCircleJacobi_rotate_apply α a b φ (j : ℤ)) 0
    change realProjectiveValue ((jacobiSuspensionMatrix E (continuousCircleSample α b ψ 0)
      (continuousCircleSample α a ψ (-1)) (continuousCircleSample α a ψ 0) u).mulVec
        (rowUnstableData (continuousCircleJacobi α a b ψ) E 0)) = _
    simp only [ψ, continuousCircleSample_rotate,zero_add,
      show (-1 : ℤ)+(j : ℤ) = (j : ℤ)-1 by omega, hshift, M, W, A, B']
  have hdproj (j : ℕ) (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
      fourier 1 (d ((j : ℝ)+u) : AddCircle (1 : ℝ)) = realProjectiveValue (M j u *ᵥ V j) := by
    rw [show d = dirichletGlobalLift A B' E from rfl,
      dirichletGlobalLift_on_strip_all A B' E hp j _ ⟨by linarith [hu.1],by linarith [hu.2]⟩,
      add_sub_cancel_left]
    exact dirichletLiftStep_projects_all A B' E hp j hu
  let prop (j : ℕ) := realProjectiveValue (W j) = realProjectiveValue (V j)
  have hprop (j : ℕ) : prop (j+1) ↔ prop j := by
    have hr := dirichletPair_transfer A B' E (fun j => (hp j).ne') j
    obtain ⟨c,hc,hc'⟩ := rowUnstableData_invariant hJ hsa (a := A) (b := B') hrow ‖a‖ hBound (j : ℤ)
    have ht := projectiveEquality_iff_after_linear (jacobiSuspensionMatrix_injective
      (E := E) (b := B' j) (u := 1) (hp ((j : ℤ)-1)) (hp j) le_rfl) (hw j) (hv j)
    rw [jacobiSuspensionMatrix_one] at ht
    change _ = c • W ((j : ℤ)+1) at hc'
    rw [hc',hr, realProjectiveValue_smul _ hc,realProjectiveValue_smul _ (hp j).ne'] at ht
    simpa [prop,Int.natCast_add] using ht
  have hsame (j : ℕ) : prop j ↔ prop 0 := by
    induction j with
    | zero => rfl
    | succ j ih => exact (hprop j).trans ih
  have hEq (s : ℝ) (hs : 0 ≤ s) :
      (g s : AddCircle (1 : ℝ)) = (d s : AddCircle (1 : ℝ)) ↔ prop 0 := by
    let j := ⌊s⌋₊
    let u := s-(j : ℝ)
    have hu : u ∈ Set.Icc 0 1 := ⟨sub_nonneg.mpr (Nat.floor_le hs),by dsimp [u,j]; linarith [Nat.lt_floor_add_one s]⟩
    have he : (j : ℝ)+u = s := by dsimp [u]; ring
    rw [← he]
    have ht : (fun z : AddCircle (1 : ℝ) => fourier 1 z) (g ((j:ℝ)+u)) =
        (fun z : AddCircle (1 : ℝ) => fourier 1 z) (d ((j:ℝ)+u)) ↔ _ :=
      periodOne_fourier_injective'.eq_iff
    change (fourier 1 _ = fourier 1 _) ↔ _ at ht
    rw [← ht,hgproj j u hu,hdproj j u hu]
    exact (projectiveEquality_iff_after_linear (jacobiSuspensionMatrix_injective
      (hp ((j : ℤ)-1)) (hp j) hu.2) (hw j) (hv j)).trans (hsame j)
  have hcomp := projectiveLift_increments_close
    (g := g) (f := d) hg.continuousOn
    (dirichletGlobalLift_continuousOn_all A B' E hp)
    (by by_cases hp' : prop 0
        · exact Or.inl fun s hs => (hEq s hs).mpr hp'
        · exact Or.inr fun s hs he => hp' ((hEq s hs).mp he))
  let K := {i : Fin N | E < jacobiFiniteEigenvalues (fun j => A (j : ℤ)) (fun j => B' (j : ℤ)) N i}.ncard
  have hK : (dirichletLiftOffset A B' E (N+1) : ℝ) = (K : ℝ) := by
    exact_mod_cast dirichletLiftOffset_eq_sturm_count_terminal A B' E N hp hN
  have hd0 : d 0 = 0 := by
    simp [d,dirichletGlobalLift,dirichletLiftStep,dirichletLiftOffset,principalProjectiveAngle,dirichletPair]
  have hdN : d ((N : ℝ)+1) = (K : ℝ)+principalProjectiveAngle (V (N+1)) := by
    rw [show d = dirichletGlobalLift A B' E from rfl,← Nat.cast_succ,
      dirichletGlobalLift_on_strip_all A B' E hp (N+1) _ ⟨le_rfl,by linarith⟩,
      sub_self,dirichletLiftStep,jacobiStepLift_zero,hK]
  have h₁ := hcomp ((N : ℝ)+1) (by positivity)
  have h₂ := hB (N+1)
  have h₃ := principalProjectiveAngle_mem (V (N+1))
  rw [hd0,hdN,sub_zero] at h₁
  push_cast at h₂
  change |(K : ℝ)-(N : ℝ)*ρ| ≤ B+2+|ρ|
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;>
    nlinarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2,le_abs_self ρ,(abs_le.mp (le_rfl : |ρ| ≤ |ρ|)).1]

#print axioms continuousCircleDrift_count_bound_terminal

/-- At the same energy, the fractions above it converge to the line's
drift along the cofinal lengths whose terminal Dirichlet node is nonzero. -/
theorem continuousCircleDrift_exists_cofinal (α : ℝ) (a b : C(AddCircle PhasePeriod,ℝ))
    (E : ℝ) (hE : ∀ φ, (E : ℂ) ∉ spectrum ℂ (continuousCircleJacobi α a b φ))
    (φ : AddCircle PhasePeriod) {g : ℝ → ℝ} (hg : Continuous g)
    (hG : ∀ (j : ℕ) (u : ℝ), u ∈ Set.Icc 0 1 →
      fourier 1 (g ((j : ℝ)+u) : AddCircle (1 : ℝ)) =
        continuousCircleDFZLocalValue α a b E (φ+longitudinalRotation α (j : ℤ),u))
    {ρ B : ℝ} (hB : ∀ N : ℕ, |g N-g 0-(N : ℝ)*ρ| ≤ B)
    (ha : ∀ j, 0 < continuousCircleSample α a φ j) :
    ∃ L : ℕ → ℕ, Tendsto L atTop atTop ∧
      Tendsto (fun N => ({i : Fin (L N) | E < jacobiFiniteEigenvalues
          (fun j => continuousCircleSample α a φ (j : ℤ))
          (fun j => continuousCircleSample α b φ (j : ℤ)) (L N) i}.ncard : ℝ) /
        (L N : ℝ)) atTop (𝓝 ρ) := by
  let A := continuousCircleSample α a φ
  let B' := continuousCircleSample α b φ
  let u := fun N => dirichletPair A B' E N 0
  let L := jacobiNonzeroTerminalLength u
  have hL : Tendsto L atTop atTop := jacobiNonzeroTerminalLength_atTop u
  refine ⟨L,hL,tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  refine squeeze_zero' (g := fun N => (B+2+|ρ|)/(L N : ℝ))
    (Eventually.of_forall fun _ => dist_nonneg) ?_ ?_
  · filter_upwards [hL.eventually (eventually_gt_atTop 0)] with N hN
    have hn : (0 : ℝ) < (L N : ℝ) := Nat.cast_pos.mpr hN
    rw [Real.dist_eq,div_sub' _,abs_div,abs_of_pos hn] <;> try exact hn.ne'
    apply div_le_div_of_nonneg_right _ hn.le
    apply continuousCircleDrift_count_bound_terminal α a b E hE φ hg hG hB ha (L N)
    exact jacobiNonzeroTerminalLength_nonzero u (dirichletPair_next_first_ne_zero A B' E ha) N
  · simpa [div_eq_mul_inv] using
      ((tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hL)).const_mul (B+2+|ρ|))

#print axioms continuousCircleDrift_exists_cofinal
end ExtendedHarper
