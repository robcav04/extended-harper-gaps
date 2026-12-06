import ExtendedHarper.JacobiZeroNodeLift
import ExtendedHarper.JacobiZeroNodeSturm
import ExtendedHarper.JacobiCofinalOscillation
import ExtendedHarper.FiniteJacobiMoments
import ExtendedHarper.ProjectiveLiftComparison
import ExtendedHarper.EastwardSuspensionDrift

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
theorem eastwardDrift_count_bound_terminal (α : ℝ) (hα : Irrational α) (t : Hoppings) (E : ℝ)
    (hE : (E : ℂ) ∉ spectrum ℂ (hamiltonian α t))
    {g : ℝ × ℝ → ℝ} (hg : Continuous g)
    (hG : ∀ z, (g z : AddCircle (1 : ℝ)) = circleSuspensionExtend α (dfzStripTest α hα t E hE) z)
    {n m : ℤ} {B : ℝ}
    (hB : ∀ x : ℝ, ∀ N : ℕ, |g (x,N)-g (x,0)-(N : ℝ)*((n : ℝ)+(m : ℝ)*α)| ≤ B)
    (x : ℝ)
    (ha : ∀ j, eastwardBond α t (unitPhase x) j ≠ 0)
    (N : ℕ)
    (hN : dirichletPair (fun j => ‖eastwardBond α t (unitPhase x) j‖)
      (eastwardSiteEnergy α t (unitPhase x)) E N 0 ≠ 0) :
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
  have hv (j : ℕ) : V j ≠ 0 := dirichletPair_ne_zero a b E hp j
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
      dirichletGlobalLift_on_strip_all a b E hp j _ ⟨by linarith [hu.1],by linarith [hu.2]⟩,
      add_sub_cancel_left]
    exact dirichletLiftStep_projects_all a b E hp j hu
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
    (dirichletGlobalLift_continuousOn_all a b E hp)
    (by by_cases hp' : prop 0
        · exact Or.inl fun s hs => (hEq s hs).mpr hp'
        · exact Or.inr fun s hs he => hp' ((hEq s hs).mp he))
  let ρ := (n : ℝ)+(m : ℝ)*α
  let K := {i : Fin N | E < jacobiFiniteEigenvalues (eastwardFiniteBond α t φ) (eastwardFiniteSite α t φ) N i}.ncard
  have hK : (dirichletLiftOffset a b E (N+1) : ℝ) = (K : ℝ) := by
    exact_mod_cast dirichletLiftOffset_eq_sturm_count_terminal a b E N hp hN
  have hd0 : d 0 = 0 := by
    simp [d,dirichletGlobalLift,dirichletLiftStep,dirichletLiftOffset,principalProjectiveAngle,dirichletPair]
  have hdN : d ((N : ℝ)+1) = (K : ℝ)+principalProjectiveAngle (V (N+1)) := by
    rw [show d = dirichletGlobalLift a b E from rfl,← Nat.cast_succ,
      dirichletGlobalLift_on_strip_all a b E hp (N+1) _ ⟨le_rfl,by linarith⟩,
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

private theorem unitPhase_surjective_fixedEnergy : Function.Surjective unitPhase := by
  intro φ
  obtain ⟨x,hx⟩ := Quotient.exists_rep φ
  refine ⟨x/PhasePeriod,?_⟩
  unfold unitPhase
  rw [show PhasePeriod*(x/PhasePeriod) = x by
    field_simp [show PhasePeriod ≠ 0 from (phasePeriod_pos.out : 0 < PhasePeriod).ne']]
  exact hx

/-- The winding equals the strict-above finite fraction along cofinal
nonzero terminal lengths at the actual energy in the resolvent gap. -/
theorem exists_cofinal_eastwardOscillation (α : ℝ) (hα : Irrational α) (t : Hoppings)
    (ht : t.east ≠ 0 ∨ t.southeast ≠ 0 ∨ t.northeast ≠ 0)
    (E : ℝ) (hE : (E : ℂ) ∉ spectrum ℂ (hamiltonian α t)) :
    ∃ (φ : AddCircle PhasePeriod) (L : ℕ → ℕ) (n m : ℤ),
      Tendsto L atTop atTop ∧
        Tendsto (fun N => rowEmpiricalAbove α t (L N) E φ) atTop (𝓝 ((n : ℝ)+(m : ℝ)*α)) := by
  obtain ⟨g,hg,hG,n,m,B,hB₀,hB⟩ := eastwardSuspension_drift α hα t E hE
  obtain ⟨φ,hφ⟩ := (ae_eastwardOrbit_uncut α t ht).exists
  obtain ⟨x,rfl⟩ := unitPhase_surjective_fixedEnergy φ
  let a := fun j => ‖eastwardBond α t (unitPhase x) j‖
  let b := eastwardSiteEnergy α t (unitPhase x)
  let u := fun N => dirichletPair a b E N 0
  let L := jacobiNonzeroTerminalLength u
  have hL : Tendsto L atTop atTop := jacobiNonzeroTerminalLength_atTop u
  refine ⟨unitPhase x,L,n,m,hL,?_⟩
  apply rowEmpiricalAbove_tendsto_on_cofinal_lengths α t E (unitPhase x) L hL
    (B := B+2+|((n : ℝ)+(m : ℝ)*α)|)
  intro N
  exact eastwardDrift_count_bound_terminal α hα t E hE hg hG hB x hφ (L N)
    (jacobiNonzeroTerminalLength_nonzero u (dirichletPair_next_first_ne_zero a b E
      (fun j => norm_pos_iff.mpr (hφ j))) N)

#print axioms eastwardDrift_count_bound_terminal
#print axioms exists_cofinal_eastwardOscillation
end ExtendedHarper
