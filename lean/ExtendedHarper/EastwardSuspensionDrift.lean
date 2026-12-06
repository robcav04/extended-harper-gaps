import ExtendedHarper.JacobiSuspensionPhase
import ExtendedHarper.CircleSuspensionGluing

/-! Apply the circle Schwartzman calculation to the actual invariant
eastward Jacobi line in a plane spectral gap. -/

noncomputable section
open Set Filter Topology Metric
namespace ExtendedHarper
set_option maxHeartbeats 1200000

def unitPhase (x : ℝ) : AddCircle PhasePeriod :=
  ((PhasePeriod*x : ℝ) : AddCircle PhasePeriod)

private theorem unitPhase_continuous : Continuous unitPhase :=
  (AddCircle.continuous_mk' PhasePeriod).comp (continuous_const.mul continuous_id)

private theorem unitPhase_periodic (x : ℝ) : unitPhase (x+1) = unitPhase x := by
  unfold unitPhase
  rw [mul_add,mul_one,AddCircle.coe_add_period]

private theorem unitPhase_rotate (α x : ℝ) :
    unitPhase (x+α) = unitPhase x+longitudinalRotation α 1 := by
  simp [unitPhase,mul_add,PhasePeriod,longitudinalRotation]

def dfzStripTest (α : ℝ) (hα : Irrational α) (t : Hoppings) (E : ℝ)
    (hE : (E : ℂ) ∉ spectrum ℂ (hamiltonian α t)) (z : ℝ × ℝ) : AddCircle (1 : ℝ) :=
  if h : z.2 ∈ Icc (0 : ℝ) 1 then
    (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).symm
      ⟨eastwardDFZLocalValue α t E (unitPhase z.1,z.2),
        mem_sphere_zero_iff_norm.mpr (eastwardDFZLocalValue_norm α hα t E hE _ h)⟩
  else 0

theorem eastwardSuspension_drift (α : ℝ) (hα : Irrational α) (t : Hoppings) (E : ℝ)
    (hE : (E : ℂ) ∉ spectrum ℂ (hamiltonian α t)) :
    let F := dfzStripTest α hα t E hE
    ∃ g : ℝ × ℝ → ℝ, Continuous g ∧
      (∀ z, (g z : AddCircle (1 : ℝ)) = circleSuspensionExtend α F z) ∧
      ∃ n m : ℤ, ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, ∀ N : ℕ,
        |g (x,N)-g (x,0)-(N : ℝ)*((n : ℝ)+(m : ℝ)*α)| ≤ B := by
  intro F
  let G := fun z : ℝ × ℝ => (unitPhase z.1,z.2)
  let S : Set (ℝ × ℝ) := Set.univ ×ˢ Icc (0 : ℝ) 1
  have hG : Continuous G := (unitPhase_continuous.comp continuous_fst).prodMk continuous_snd
  have hmap : MapsTo G S (Set.univ ×ˢ Icc (0 : ℝ) 1) := fun z hz => ⟨mem_univ _,hz.2⟩
  have hV := (eastwardDFZLocalValue_continuous α hα t E hE).comp hG.continuousOn hmap
  have hc : ContinuousOn F S := by
    let P : S → Circle := fun z =>
      ⟨eastwardDFZLocalValue α t E (G z),
        mem_sphere_zero_iff_norm.mpr (eastwardDFZLocalValue_norm α hα t E hE _ z.property.2)⟩
    have hp : Continuous P := continuousOn_iff_continuous_domRestrict.mp hV |>.subtype_mk _
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hH := (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).symm.continuous.comp hp
    convert hH using 1
    funext z
    simp only [Set.domRestrict_apply,F,dfzStripTest,dite_eq_left z.property.2,P,G]
    rfl
  have hs (x : ℝ) : F (x,1) = F (x+α,0) := by
    simp only [F,dfzStripTest,dite_eq_left (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩),
      dite_eq_left (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩),unitPhase_rotate]
    congr 1
    exact Subtype.ext (eastwardDFZLocalValue_at_one α hα t E hE (unitPhase x))
  have hp (x u : ℝ) : F (x+1,u) = F (x,u) := by
    by_cases h : u ∈ Icc (0 : ℝ) 1 <;> simp [F,dfzStripTest,h,unitPhase_periodic]
  exact circleSuspension_drift α (circleSuspensionExtend α F)
    (circleSuspensionExtend_continuous α F hc hs) (circleSuspensionExtend_periodic α F hp)
    (circleSuspensionExtend_flow α F)

#print axioms eastwardSuspension_drift
end ExtendedHarper
