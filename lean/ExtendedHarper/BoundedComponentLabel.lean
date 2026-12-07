import ExtendedHarper.GapTest
import ExtendedHarper.RestoringLiteralInterfaces

/-! The bounded-component form of the exhaustion in Theorem 1.1, derived from the gap
test. -/

noncomputable section
namespace ExtendedHarper
open Set

/-- Every bounded connected component of the real resolvent set is the open interval
between the two gap edges at exactly one label (Theorem 1.1, last sentence). -/
theorem boundedComponent_label (hlaw : GapTest)
    (α : ℝ) (hα : Irrational α) (t : Hoppings) {E : ℝ}
    (hE : E ∉ realSpectrum (hamiltonian α t))
    (hlo : BddBelow (connectedComponentIn (realSpectrum (hamiltonian α t))ᶜ E))
    (hhi : BddAbove (connectedComponentIn (realSpectrum (hamiltonian α t))ᶜ E)) :
    let H := hamiltonian α t
    ∃! label : ℤ × ℤ, 0 < filling α label ∧ filling α label < 1 ∧
      connectedComponentIn (realSpectrum H)ᶜ E =
        Ioo (leftEdge H (filling α label)) (rightEdge H (filling α label)) := by
  obtain ⟨l,r,hg,hinside,hcomp⟩ :=
    boundedResolventComponent_has_edges (hamiltonian_selfAdjoint α t) hE hlo hhi
  obtain ⟨p,hp,hu⟩ := (hlaw α hα t).2 l r hg
  refine ⟨p,⟨hp.1,hp.2.1,?_⟩,?_⟩
  · exact hcomp.trans (congrArg₂ Ioo hp.2.2.1 hp.2.2.2)
  · intro q hq
    let L := leftEdge (hamiltonian α t) (filling α q)
    let R := rightEdge (hamiltonian α t) (filling α q)
    have heq : Ioo l r = Ioo L R := hcomp.symm.trans hq.2.2
    have hn : L < R := by
      have he : E ∈ Ioo L R := heq ▸ hinside
      exact he.1.trans he.2
    apply hu
    exact ⟨hq.1,hq.2.1,
      (csInf_Ioo hg.1).symm.trans ((congrArg sInf heq).trans (csInf_Ioo hn)),
      (csSup_Ioo hg.1).symm.trans ((congrArg sSup heq).trans (csSup_Ioo hn))⟩

end ExtendedHarper
