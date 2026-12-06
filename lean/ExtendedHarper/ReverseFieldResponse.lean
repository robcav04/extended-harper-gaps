import ExtendedHarper.PlaneGreenDerivative
import ExtendedHarper.Covariance

/-! The opposite magnetic field commutes with the physical Hamiltonian and
coincides on the source. Hence the physical driven response is balanced
between the two fields, exactly as in the manuscript. -/

noncomputable section
namespace ExtendedHarper
set_option maxHeartbeats 950000

theorem hamiltonian_commute_reverse (α : ℝ) (t : Hoppings) :
    Commute (hamiltonian α t) (hamiltonian (-α) t) := by
  have hp (u : Site) (a : ℝ) : Commute (hamiltonian α t) (pairedHop (-α) a u) := by
    unfold pairedHop
    rw [magneticHop_adjoint]
    exact ((hamiltonian_opposite_commute α t u).add_right
      (hamiltonian_opposite_commute α t (-u))).smul_right (a : ℂ)
  conv_rhs => unfold hamiltonian
  exact (((hp _ _).add_right (hp _ _)).add_right (hp _ _)).add_right (hp _ _)

theorem magneticHop_reverse_origin (α : ℝ) (p : Site) :
    magneticHop (-α) p origin = magneticHop α p origin := by
  calc
    _ = siteVector (-p) := by simpa only [neg_neg] using opposite_hop_origin α (-p)
    _ = _ := by simpa only [neg_neg] using (opposite_hop_origin (-α) (-p)).symm

theorem hamiltonian_reverse_origin (α : ℝ) (t : Hoppings) :
    hamiltonian (-α) t origin = hamiltonian α t origin := by
  simp only [hamiltonian,pairedHop,magneticHop_adjoint,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,magneticHop_reverse_origin]

theorem planeResolvent_commute (H D : PlaneOperator) (h : Commute H D)
    {E : ℂ} (hE : E ∉ spectrum ℂ H) : Commute (resolvent H E) D := by
  let u := (spectrum.notMem_iff.mp hE).unit
  have he : Commute (u : PlaneOperator) D := by
    change Commute (↑(spectrum.notMem_iff.mp hE).unit) D
    rw [IsUnit.unit_spec,Algebra.algebraMap_eq_smul_one]
    exact ((Commute.one_left D).smul_left E).sub_left h
  rw [spectrum.resolvent_eq (spectrum.notMem_iff.mp hE)]
  exact he.units_inv_left

theorem reverseField_resolvent_response (α : ℝ) (t : Hoppings) {E : ℂ}
    (hE : E ∉ spectrum ℂ (hamiltonian α t)) :
    hamiltonian (-α) t (resolvent (hamiltonian α t) E origin) =
      hamiltonian α t (resolvent (hamiltonian α t) E origin) := by
  let H := hamiltonian α t
  let Hd := hamiltonian (-α) t
  let R := resolvent H E
  have hr := planeResolvent_commute H Hd (hamiltonian_commute_reverse α t) hE
  have hh := planeResolvent_commute H H (Commute.refl H) hE
  calc
    Hd (R origin) = R (Hd origin) := DFunLike.congr_fun hr.eq.symm origin
    _ = R (H origin) := by rw [show Hd origin = H origin from hamiltonian_reverse_origin α t]
    _ = H (R origin) := DFunLike.congr_fun hh.eq origin

#print axioms reverseField_resolvent_response
end ExtendedHarper
