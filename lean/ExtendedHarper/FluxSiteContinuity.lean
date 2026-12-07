import ExtendedHarper.JacobiSiteMeasure

/-! Weak continuity in flux for the site measure. Each power
moment is a finite calculation of continuous magnetic phases. The
plane operators themselves are not assumed norm continuous in flux. -/

noncomputable section
namespace ExtendedHarper
open MeasureTheory Filter Set Topology
open scoped Polynomial

theorem magneticHop_norm_le (α : ℝ) (v : Site) : ‖magneticHop α v‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  rw [one_mul]
  exact (twistedShiftLinear_norm (translation v) (straightPhase α v) (norm_straightPhase α v) f).le

theorem pairedHop_norm_le (α r : ℝ) (v : Site) : ‖pairedHop α r v‖ ≤ 2*|r| := by
  rw [pairedHop,magneticHop_adjoint,norm_smul,Complex.norm_real,Real.norm_eq_abs]
  calc
    _ ≤ |r| *(‖magneticHop α v‖+‖magneticHop α (-v)‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (abs_nonneg _)
    _ ≤ |r| *(1+1) := mul_le_mul_of_nonneg_left (add_le_add (magneticHop_norm_le _ _) (magneticHop_norm_le _ _)) (abs_nonneg _)
    _ = _ := by ring

def fluxUniformNormBound (t : Hoppings) : ℝ :=
  2*|t.east|+2*|t.north|+2*|t.southeast|+2*|t.northeast|

theorem hamiltonian_norm_le_fluxUniform (α : ℝ) (t : Hoppings) :
    ‖hamiltonian α t‖ ≤ fluxUniformNormBound t := by
  unfold hamiltonian fluxUniformNormBound
  apply (norm_add_le _ _).trans
  apply add_le_add _ (pairedHop_norm_le _ _ _)
  apply (norm_add_le _ _).trans
  apply add_le_add _ (pairedHop_norm_le _ _ _)
  exact (norm_add_le _ _).trans (add_le_add (pairedHop_norm_le _ _ _) (pairedHop_norm_le _ _ _))

theorem continuous_flux_pow_apply (t : Hoppings) (n : ℕ) (p : Site) :
    Continuous (fun α : ℝ => ((hamiltonian α t)^n) origin p) := by
  induction n generalizing p with
  | zero => simpa using (continuous_const (y := origin p))
  | succ n ih =>
    have hφ (v : Site) : Continuous (fun α : ℝ => straightPhase α v p) := by
      unfold straightPhase
      fun_prop
    have he (α : ℝ) : ((hamiltonian α t)^(n+1)) origin p =
        hamiltonian α t (((hamiltonian α t)^n) origin) p := by
      rw [pow_succ']
      rfl
    simp_rw [he, hamiltonian_apply]
    exact (((continuous_const.mul (((hφ _).mul (ih _)).add ((hφ _).mul (ih _)))).add
      (continuous_const.mul (((hφ _).mul (ih _)).add ((hφ _).mul (ih _))))).add
      (continuous_const.mul (((hφ _).mul (ih _)).add ((hφ _).mul (ih _))))).add
      (continuous_const.mul (((hφ _).mul (ih _)).add ((hφ _).mul (ih _))))

theorem fluxSite_support (t : Hoppings) (α : ℝ) :
    ∀ᵐ e ∂siteEnergyMeasure (hamiltonian α t) (hamiltonian_selfAdjoint α t),
      e ∈ Icc (-(fluxUniformNormBound t * ‖(1 : PlaneOperator)‖)) (fluxUniformNormBound t * ‖(1 : PlaneOperator)‖) := by
  rw [siteEnergyMeasure]
  apply (ae_map_iff continuous_subtype_val.aemeasurable isClosed_Icc.measurableSet).2
  exact Eventually.of_forall fun e => abs_le.mp
    ((by simpa only [Real.norm_eq_abs] using spectrum.norm_le_norm_mul_of_mem e.property :
      |e.val| ≤ ‖hamiltonian α t‖*‖(1 : PlaneOperator)‖).trans
        (mul_le_mul_of_nonneg_right (hamiltonian_norm_le_fluxUniform α t) (norm_nonneg _)))

end ExtendedHarper
