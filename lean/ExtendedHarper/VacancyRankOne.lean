import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Analysis.Complex.Basic

/-! Linear part of the vacancy argument. Extending by zero enforces the
vacancy condition, and the residual of the intact resolvent equation
is a scalar force supported at the missing site. -/

namespace ExtendedHarper

section
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

def VacancyMode (L : V ≃ₗ[ℂ] V) (site : V →ₗ[ℂ] ℂ) (source v : V) : Prop :=
  v ≠ 0 ∧ site v = 0 ∧ ∃ a : ℂ, L v = a • source

theorem vacancyMode_rankOne {L : V ≃ₗ[ℂ] V} {site : V →ₗ[ℂ] ℂ} {source v : V}
    (hsite : site source = 1) (hv : VacancyMode L site source v) :
    site (L.symm source) = 0 ∧
      ∃ a : ℂ, a ≠ 0 ∧ v = a • L.symm source := by
  obtain ⟨hzero,hsitev,a,hforce⟩ := hv
  have ha : a ≠ 0 := by
    intro hz
    apply hzero
    apply L.injective
    rw [hforce,hz,zero_smul,map_zero]
  have hresp : v = a • L.symm source := by
    apply L.injective
    rw [hforce,map_smul,L.apply_symm_apply]
  refine ⟨?_,a,ha,hresp⟩
  rw [hresp,map_smul,smul_eq_mul,mul_eq_zero] at hsitev
  exact hsitev.resolve_left ha

theorem vacancyMode_unitForce_iff {L : V ≃ₗ[ℂ] V} {site : V →ₗ[ℂ] ℂ} {source : V}
    (hsite : site source = 1) :
    (∃ v, VacancyMode L site source v) ↔ site (L.symm source) = 0 := by
  constructor
  · rintro ⟨v,hv⟩
    exact (vacancyMode_rankOne hsite hv).1
  · intro hv
    have hsource : source ≠ 0 := by
      intro hz
      rw [hz,map_zero] at hsite
      exact zero_ne_one hsite
    refine ⟨L.symm source,?_,hv,1,?_⟩
    · intro hz
      apply hsource
      rw [← L.apply_symm_apply source,hz,map_zero]
    · rw [L.apply_symm_apply,one_smul]

end

#print axioms vacancyMode_unitForce_iff
end ExtendedHarper
