import ExtendedHarper.PlaneGreenDerivative
import ExtendedHarper.Covariance

/-! The reversed magnetic field commutes with the Hamiltonian and agrees on the source,
so the driven response is balanced between the two fields (Proposition 5.1, Step 3). -/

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

open scoped ComplexConjugate
/-- Reversing the magnetic phase conjugates the pointwise hopping equation. -/
theorem hamiltonian_reverse_conj_apply (α : ℝ) (t : Hoppings) (f g : Plane)
    (h : ∀ p, g p = conj (f p)) (p : Site) :
    hamiltonian (-α) t g p = conj (hamiltonian α t f p) := by
  have hc (v : Site) : straightPhase (-α) v p = conj (straightPhase α v p) := by
    rw [straightPhase,straightPhase,← Complex.exp_conj]
    congr 1
    simp
  rw [hamiltonian_apply,hamiltonian_apply]
  simp only [h,hc,map_add,map_mul,Complex.conj_ofReal]

/-- The source powers of the Hamiltonian are real and agree for the two
magnetic orientations, as in the printed axis-balance calculation. -/
theorem reverseField_power_origin_real (α : ℝ) (t : Hoppings) (n : ℕ) :
    ((hamiltonian (-α) t)^n) origin = ((hamiltonian α t)^n) origin ∧
      ∀ p, conj (((hamiltonian α t)^n) origin p) = ((hamiltonian α t)^n) origin p := by
  induction n with
  | zero =>
    constructor
    · simp
    · intro p
      by_cases hp : p = (0,0)
      · subst p
        simp [origin]
      · have hz : origin p = 0 := lp.single_apply_ne 2 (0,0) 1 hp
        simp only [pow_zero,one_apply_eq_self,hz,map_zero]
  | succ n ih =>
    have hstep : hamiltonian (-α) t (((hamiltonian α t)^n) origin) =
        hamiltonian α t (((hamiltonian α t)^n) origin) := by
      calc
        _ = ((hamiltonian α t)^n) (hamiltonian (-α) t origin) :=
          DFunLike.congr_fun ((hamiltonian_commute_reverse α t).symm.pow_right n).eq origin
        _ = ((hamiltonian α t)^n) (hamiltonian α t origin) := by rw [hamiltonian_reverse_origin]
        _ = _ := DFunLike.congr_fun ((Commute.refl (hamiltonian α t)).pow_left n).eq origin
    simp only [pow_succ',mul_apply_eq_comp,ih.1]
    refine ⟨hstep,fun p => ?_⟩
    exact (hamiltonian_reverse_conj_apply α t _ _ (fun p => (ih.2 p).symm) p).symm.trans
      (congrArg (fun f : Plane => f p) hstep)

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

end ExtendedHarper
