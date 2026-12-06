import ExtendedHarper.JacobiDirichletLift
import ExtendedHarper.FiniteJacobiMoments
import ExtendedHarper.ProjectiveLiftComparison
import ExtendedHarper.EastwardSuspensionDrift

/-! The Dirichlet angle and the unstable suspension angle for an uncut
phase follow the same invertible interpolated transfer, so their net
increments differ by at most one. -/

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

private theorem fourier_dfzStripTest (α : ℝ) (hα : Irrational α) (t : Hoppings) (E : ℝ)
    (hE : (E : ℂ) ∉ spectrum ℂ (hamiltonian α t)) (x : ℝ) {u : ℝ} (hu : u ∈ Set.Icc 0 1) :
    fourier 1 (dfzStripTest α hα t E hE (x,u)) =
      eastwardDFZLocalValue α t E (unitPhase x,u) := by
  unfold dfzStripTest
  rw [dite_eq_left hu, fourier_apply,one_zsmul,← AddCircle.homeomorphCircle_apply
    (one_ne_zero : (1 : ℝ) ≠ 0)]
  exact congrArg (fun y : Circle => (y : ℂ)) (Homeomorph.apply_symm_apply _ _)

private theorem unitPhase_longitudinal (α x : ℝ) (n : ℤ) :
    unitPhase (x+(n : ℝ)*α) = unitPhase x+longitudinalRotation α n := by
  unfold unitPhase longitudinalRotation PhasePeriod
  rw [← AddCircle.coe_add]
  congr 1
  ring

theorem dirichletLiftOffset_eq_sturm_count (a b : ℤ → ℝ) (E : ℝ) (N : ℕ)
    (ha : ∀ j, 0 < a j)
    (h : ∀ n, jacobiLeadingMinor (fun j => a (j : ℤ)) (fun j => b (j : ℤ)) E n ≠ 0) :
    dirichletLiftOffset a b E (N+1) =
      ({i : Fin N | E < jacobiFiniteEigenvalues (fun j => a (j : ℤ)) (fun j => b (j : ℤ)) N i}.ncard : ℤ) := by
  let v := jacobiDirichletResponse (fun j => a (j : ℤ)) (fun j => b (j : ℤ)) E
  have hn (j : ℕ) : v j ≠ 0 := dirichletPair_first_ne_zero a b E ha h j
  rw [dirichletLiftOffset,Finset.sum_range_succ',
    principalProjectiveAngle_half_floor (dirichletPair_first_ne_zero a b E ha h 0)]
  have h0 : dirichletPair a b E 0 1 = 0 := rfl
  rw [h0,mul_zero,ite_eq_right (lt_irrefl (0 : ℝ)),add_zero]
  have hflip (j : ℕ) :
      ⌊principalProjectiveAngle (dirichletPair a b E (j+1))+1/2⌋ =
        if (v (j+1) < 0 ∧ 0 < v j) ∨ (0 < v (j+1) ∧ v j < 0) then 1 else 0 := by
    rw [principalProjectiveAngle_half_floor (dirichletPair_first_ne_zero a b E ha h (j+1))]
    change (if v (j+1)*(if j+1 = 0 then 0 else v (j+1-1)) < 0 then (1 : ℤ) else 0) = _
    simp only [Nat.add_one_ne_zero,ite_false,Nat.add_sub_cancel,mul_neg_iff,or_comm]
  simp_rw [hflip]
  rw [jacobiFinite_sturm_count _ _ E N (fun j => ha j) h]
  let P (j : ℕ) := (v (j+1) < 0 ∧ 0 < v j) ∨ (0 < v (j+1) ∧ v j < 0)
  change (∑ j ∈ range N, if P j then (1 : ℤ) else 0) = (({i : Fin N | P i.val}.ncard : ℕ) : ℤ)
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,nsmul_eq_mul,mul_one]
  congr 1
  rw [Set.ncard_eq_toFinset_card' ({i : Fin N | P i.val} : Set (Fin N))]
  congr 1
  ext i
  simp

/-- An uncut phase with nonzero leading minors has the same asymptotic
fraction of eigenvalues above the energy as the computed suspension drift. -/
theorem eastwardDrift_count_bound (α : ℝ) (hα : Irrational α) (t : Hoppings) (E : ℝ)
    (hE : (E : ℂ) ∉ spectrum ℂ (hamiltonian α t))
    {g : ℝ × ℝ → ℝ} (hg : Continuous g)
    (hG : ∀ z, (g z : AddCircle (1 : ℝ)) = circleSuspensionExtend α (dfzStripTest α hα t E hE) z)
    {n m : ℤ} {B : ℝ}
    (hB : ∀ x : ℝ, ∀ N : ℕ, |g (x,N)-g (x,0)-(N : ℝ)*((n : ℝ)+(m : ℝ)*α)| ≤ B)
    (x : ℝ)
    (ha : ∀ j, eastwardBond α t (unitPhase x) j ≠ 0)
    (hminor : ∀ N, jacobiLeadingMinor (eastwardFiniteBond α t (unitPhase x))
        (eastwardFiniteSite α t (unitPhase x)) E N ≠ 0) :
    ∀ N : ℕ,
      |({i : Fin N | E < jacobiFiniteEigenvalues (eastwardFiniteBond α t (unitPhase x))
          (eastwardFiniteSite α t (unitPhase x)) N i}.ncard : ℝ) -
        (N : ℝ)*((n : ℝ)+(m : ℝ)*α)| ≤ B+2+|((n : ℝ)+(m : ℝ)*α)| := by
  let φ := unitPhase x
  let J := eastwardModulusRow α t φ
  let a := fun j : ℤ => ‖eastwardBond α t φ j‖
  let b := eastwardSiteEnergy α t φ
  let M := fun j : ℤ => jacobiSuspensionMatrix E (b j) (a (j-1)) (a j)
  let W := fun j : ℤ => rowUnstableData J E j
  let V := dirichletPair a b E
  let d := dirichletGlobalLift a b E
  have hp (j : ℤ) : 0 < a j := norm_pos_iff.mpr (ha j)
  have hJ : (E : ℂ) ∉ spectrum ℂ J := by rwa [eastwardModulusRow_spectrum α hα]
  have hsa := eastwardModulusRow_selfAdjoint α t φ
  have hrow := eastwardModulusRow_apply α t φ
  have hw (j : ℤ) : W j ≠ 0 := rowUnstableData_ne_zero hJ hsa (a := a) (b := b) hrow j
  have hv (j : ℕ) : V j ≠ 0 := fun hz =>
    dirichletPair_first_ne_zero a b E hp hminor j (congrFun hz 0)
  have hBound (j : ℤ) : |a j| ≤ |t.east|+|t.southeast|+|t.northeast| := by
    simpa [a] using eastwardBond_norm_uniform α t φ j
  have hgproj (j : ℕ) (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
      fourier 1 (g (x,(j : ℝ)+u) : AddCircle (1 : ℝ)) = realProjectiveValue (M j u *ᵥ W j) := by
    rw [hG,circleSuspensionExtend_on_strip α _ (fun y => by
      simp only [dfzStripTest,dite_eq_left (show (1 : ℝ) ∈ Set.Icc 0 1 from ⟨zero_le_one,le_rfl⟩),
        dite_eq_left (show (0 : ℝ) ∈ Set.Icc 0 1 from ⟨le_rfl,zero_le_one⟩)]
      have hphase : unitPhase (y+α) = unitPhase y+longitudinalRotation α 1 := by
        simpa using unitPhase_longitudinal α y 1
      congr 1
      apply Subtype.ext
      simpa only [hphase] using eastwardDFZLocalValue_at_one α hα t E hE (unitPhase y)) (j : ℤ) _
      (show (j : ℝ)+u ∈ Set.Icc (((j : ℤ) : ℝ)) (((j : ℤ) : ℝ)+1) from by
        push_cast
        exact ⟨by linarith [hu.1],by linarith [hu.2]⟩)]
    push_cast
    rw [add_sub_cancel_left,fourier_dfzStripTest α hα t E hE _ hu]
    have hrot : unitPhase (x+(j : ℝ)*α) = unitPhase x+longitudinalRotation α (j : ℤ) := by
      simpa only [Int.cast_natCast] using unitPhase_longitudinal α x (j : ℤ)
    rw [hrot]
    let ψ := φ+longitudinalRotation α (j : ℤ)
    have hK : (E : ℂ) ∉ spectrum ℂ (eastwardModulusRow α t ψ) := by rwa [eastwardModulusRow_spectrum α hα]
    have hshift := rowUnstableData_shift hJ hK (j : ℤ)
      (eastwardModulusRow_rotate_apply α t φ (j : ℤ)) 0
    have h_b : eastwardSiteEnergy α t ψ 0 = b j := (eastwardModulusRow_samples α t φ j).1.symm
    have h_a : ‖eastwardBond α t ψ 0‖ = a j := (eastwardModulusRow_samples α t φ j).2.symm
    have h_a' : ‖eastwardBond α t ψ (-1)‖ = a ((j : ℤ)-1) := by
      simp [ψ,eastwardBond,eastwardWeight_rotate,a,sub_eq_add_neg,add_comm]
    change realProjectiveValue ((jacobiSuspensionMatrix E (eastwardSiteEnergy α t ψ 0)
      ‖eastwardBond α t ψ (-1)‖ ‖eastwardBond α t ψ 0‖ u).mulVec
        (rowUnstableData (eastwardModulusRow α t ψ) E 0)) = _
    rw [h_b,h_a,h_a',hshift,zero_add]
  have hdproj (j : ℕ) (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
      fourier 1 (d ((j : ℝ)+u) : AddCircle (1 : ℝ)) = realProjectiveValue (M j u *ᵥ V j) := by
    rw [show d = dirichletGlobalLift a b E from rfl,
      dirichletGlobalLift_on_strip a b E hp hminor j _ ⟨by linarith [hu.1],by linarith [hu.2]⟩,
      add_sub_cancel_left]
    exact dirichletLiftStep_projects a b E hp hminor j hu
  let prop (j : ℕ) := realProjectiveValue (W j) = realProjectiveValue (V j)
  have hprop (j : ℕ) : prop (j+1) ↔ prop j := by
    have hr := dirichletPair_transfer a b E (fun j => (hp j).ne') j
    obtain ⟨c,hc,hc'⟩ := rowUnstableData_invariant hJ hsa (a := a) (b := b) hrow _ hBound (j : ℤ)
    have ht := projectiveEquality_iff_after_linear (jacobiSuspensionMatrix_injective
      (E := E) (b := b j) (u := 1) (hp ((j : ℤ)-1)) (hp j) le_rfl) (hw j) (hv j)
    rw [jacobiSuspensionMatrix_one] at ht
    change _ = c • W ((j : ℤ)+1) at hc'
    rw [hc',hr, realProjectiveValue_smul _ hc,realProjectiveValue_smul _ (hp j).ne'] at ht
    simpa [prop,Int.natCast_add] using ht
  have hsame (j : ℕ) : prop j ↔ prop 0 := by
    induction j with
    | zero => rfl
    | succ j ih => exact (hprop j).trans ih
  have hEq (s : ℝ) (hs : 0 ≤ s) :
      (g (x,s) : AddCircle (1 : ℝ)) = (d s : AddCircle (1 : ℝ)) ↔ prop 0 := by
    let j := ⌊s⌋₊
    let u := s-(j : ℝ)
    have hu : u ∈ Set.Icc 0 1 := ⟨sub_nonneg.mpr (Nat.floor_le hs),by dsimp [u,j]; linarith [Nat.lt_floor_add_one s]⟩
    have he : (j : ℝ)+u = s := by dsimp [u]; ring
    rw [← he]
    have ht : (fun z : AddCircle (1 : ℝ) => fourier 1 z) (g (x,(j:ℝ)+u)) =
        (fun z : AddCircle (1 : ℝ) => fourier 1 z) (d ((j:ℝ)+u)) ↔ _ :=
      periodOne_fourier_injective'.eq_iff
    change (fourier 1 _ = fourier 1 _) ↔ _ at ht
    rw [← ht,hgproj j u hu,hdproj j u hu]
    exact (projectiveEquality_iff_after_linear (jacobiSuspensionMatrix_injective
      (hp ((j : ℤ)-1)) (hp j) hu.2) (hw j) (hv j)).trans (hsame j)
  have hcomp := projectiveLift_increments_close
    (g := fun s => g (x,s)) (f := d) (hg.comp (by fun_prop)).continuousOn
    (dirichletGlobalLift_continuousOn a b E hp hminor)
    (by by_cases hp' : prop 0
        · exact Or.inl fun s hs => (hEq s hs).mpr hp'
        · exact Or.inr fun s hs he => hp' ((hEq s hs).mp he))
  intro N
  let ρ := (n : ℝ)+(m : ℝ)*α
  let K := {i : Fin N | E < jacobiFiniteEigenvalues (eastwardFiniteBond α t φ) (eastwardFiniteSite α t φ) N i}.ncard
  have hK : (dirichletLiftOffset a b E (N+1) : ℝ) = (K : ℝ) := by
    exact_mod_cast dirichletLiftOffset_eq_sturm_count a b E N hp hminor
  have hd0 : d 0 = 0 := by
    simp [d,dirichletGlobalLift,dirichletLiftStep,dirichletLiftOffset,principalProjectiveAngle,dirichletPair]
  have hdN : d ((N : ℝ)+1) = (K : ℝ)+principalProjectiveAngle (V (N+1)) := by
    rw [show d = dirichletGlobalLift a b E from rfl,← Nat.cast_succ,
      dirichletGlobalLift_on_strip a b E hp hminor (N+1) _ ⟨le_rfl,by linarith⟩,
      sub_self,dirichletLiftStep,jacobiStepLift_zero,hK]
  have h₁ := hcomp ((N : ℝ)+1) (by positivity)
  have h₂ := hB x (N+1)
  have h₃ := principalProjectiveAngle_mem (V (N+1))
  rw [hd0,hdN,sub_zero] at h₁
  push_cast at h₂
  change |(K : ℝ)-(N : ℝ)*ρ| ≤ B+2+|ρ|
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;>
    nlinarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2,le_abs_self ρ,(abs_le.mp (le_rfl : |ρ| ≤ |ρ|)).1]

#print axioms eastwardDrift_count_bound
end ExtendedHarper
