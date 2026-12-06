import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete
import Mathlib.Topology.Algebra.Order.Floor

/-! The circle-rotation specialization of the Schwartzman group
calculation used in Damanik–Fillman–Zhang, Corollary 1.3. We work on
the covering plane of the suspension, with period one in space. -/

noncomputable section
open Function Filter Topology Set
namespace ExtendedHarper
set_option maxHeartbeats 1400000

theorem circlePlaneMap_lifts
    (f : ℝ × ℝ → AddCircle (1 : ℝ)) (hf : Continuous f) :
    ∃ g : ℝ × ℝ → ℝ, Continuous g ∧ ∀ z, (g z : AddCircle (1 : ℝ)) = f z := by
  obtain ⟨x,hx⟩ := Quotient.exists_rep (f (0,0))
  let : LocallyPathConnectedSpace (ℝ × ℝ) :=
    LocallyPathConnectedSpace.of_bases (fun z => Metric.nhds_basis_ball) (fun _ _ hr => Metric.isPathConnected_ball hr)
  have hcov := AddCircle.isCoveringMap_coe (1 : ℝ)
  obtain ⟨g,⟨_,hg⟩,_⟩ := hcov.existsUnique_continuousMap_lifts
    (⟨f,hf⟩ : C(ℝ × ℝ, AddCircle (1 : ℝ))) (0,0) x hx
  exact ⟨g,g.continuous,fun z => congrFun hg z⟩

private theorem integerValued_plane_constant (f : ℝ × ℝ → ℝ) (hf : Continuous f)
    (hi : ∀ z, (f z : AddCircle (1 : ℝ)) = 0) :
    ∃ n : ℤ, ∀ z, f z = n := by
  let K := AddSubgroup.zmultiples (1 : ℝ)
  have hk (z : ℝ × ℝ) : f z ∈ K := by
    obtain ⟨n,hh⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp (hi z)
    exact ⟨n,hh⟩
  let F : ℝ × ℝ → K := fun z => ⟨f z,hk z⟩
  have hF : Continuous F := hf.subtype_mk _
  have hl := (IsLocallyConstant.iff_continuous F).mpr hF
  obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp (hi (0,0))
  refine ⟨n,fun z => ?_⟩
  have he := hl.apply_eq_of_isPreconnected isPreconnected_univ
    (mem_univ z) (mem_univ (0,0))
  have hh : f z = f (0,0) := congrArg Subtype.val he
  rw [hh]
  simpa using hn.symm

/-- For a continuous lift of a suspension map, integer-time angle
increments differ by a bounded amount from N times n + m α. -/
theorem circleSuspension_drift (α : ℝ) (f : ℝ × ℝ → AddCircle (1 : ℝ))
    (hf : Continuous f) (hp : ∀ x t, f (x+1,t) = f (x,t))
    (ht : ∀ x t, f (x,t+1) = f (x+α,t)) :
    ∃ g : ℝ × ℝ → ℝ, Continuous g ∧ (∀ z, (g z : AddCircle (1 : ℝ)) = f z) ∧
      ∃ n m : ℤ, ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, ∀ N : ℕ,
        |g (x,N)-g (x,0)-(N : ℝ)*((n : ℝ)+(m : ℝ)*α)| ≤ B := by
  obtain ⟨g,hg,hgf⟩ := circlePlaneMap_lifts f hf
  let p (z : ℝ × ℝ) := g (z.1+1,z.2)-g z
  let q (z : ℝ × ℝ) := g (z.1,z.2+1)-g (z.1+α,z.2)
  obtain ⟨m,hm⟩ := integerValued_plane_constant p (by unfold p; fun_prop) fun z => by
    change ((g (z.1+1,z.2)-g z : ℝ) : AddCircle (1 : ℝ)) = 0
    rw [AddCircle.coe_sub,hgf,hgf,hp]
    exact sub_self _
  obtain ⟨n,hn⟩ := integerValued_plane_constant q (by unfold q; fun_prop) fun z => by
    change ((g (z.1,z.2+1)-g (z.1+α,z.2) : ℝ) : AddCircle (1 : ℝ)) = 0
    rw [AddCircle.coe_sub,hgf,hgf,ht]
    exact sub_self _
  let w (x : ℝ) := g (x,0)-(m : ℝ)*x
  have hw : Continuous w := by unfold w; fun_prop
  have hwP : Periodic w 1 := by
    intro x
    have hh := hm (x,0)
    change g (x+1,0)-g (x,0) = m at hh
    unfold w
    linarith only [hh]
  obtain ⟨a,_,ha⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1))
    hw.abs.continuousOn
  have hbound (x : ℝ) : |w x| ≤ |w a| := by
    have hh : x - (⌊x⌋ : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr (Int.floor_le x),by linarith [Int.lt_floor_add_one x]⟩
    have hper := hwP.sub_int_mul_eq (x := x) (⌊x⌋ : ℤ)
    rw [mul_one] at hper
    have hh' : |w (x - (⌊x⌋ : ℝ))| ≤ |w a| := ha hh
    rwa [hper] at hh'
  have hiterate (N : ℕ) (x : ℝ) : g (x,N) = g (x+(N : ℝ)*α,0)+(N : ℝ)*(n : ℝ) := by
    induction N generalizing x with
    | zero => simp
    | succ k ih =>
      have hstep := hn (x,(k : ℝ))
      change g (x,(k : ℝ)+1)-g (x+α,k) = n at hstep
      rw [ih] at hstep
      push_cast
      rw [show x+(↑k+1)*α = x+α+↑k*α by ring]
      linarith only [hstep]
  refine ⟨g,hg,hgf,n,m,2*|w a|,by positivity,fun x N => ?_⟩
  rw [hiterate,show g (x+(N : ℝ)*α, 0) + (N : ℝ)*(n : ℝ) - g (x,0) -
      (N : ℝ)*((n : ℝ)+(m : ℝ)*α) = w (x+(N : ℝ)*α)-w x by unfold w; ring]
  have h₁ := abs_sub (w (x+(N : ℝ)*α)) (w x)
  linarith only [h₁,hbound x,hbound (x+(N : ℝ)*α)]

#print axioms circleSuspension_drift
end ExtendedHarper
