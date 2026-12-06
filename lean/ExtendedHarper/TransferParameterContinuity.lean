import ExtendedHarper.UndividedTransfer

/-! Joint dependence of the analytic transfer family on flux and
energy. Convergence on every fixed compact strip rectangle follows
without dividing by a possibly vanishing real bond. -/

noncomputable section
namespace ExtendedHarper
open Filter Set Topology
open scoped Matrix

theorem continuous_undividedTransfer_entry (C D x y s : ℝ) (i j : Fin 2) :
    Continuous fun v : (ℝ × ℂ) × ℂ => undividedJacobiTransfer C D x y s v.1.1 v.1.2 v.2 i j := by
  fin_cases i <;> fin_cases j
  · change Continuous (fun v : (ℝ × ℂ) × ℂ => v.1.2-2*(s*y : ℝ)*Complex.cos v.2)
    fun_prop
  · change Continuous (fun _ : (ℝ × ℂ) × ℂ => (-1 : ℂ))
    exact continuous_const
  · change Continuous (fun v : (ℝ × ℂ) × ℂ => squaredAnalyticBond C D x s v.1.1 v.2)
    unfold squaredAnalyticBond complexBond complexBondReverse
    fun_prop
  · change Continuous (fun _ : (ℝ × ℂ) × ℂ => (0 : ℂ))
    exact continuous_const

theorem undividedTransfer_eventually_uniform (C D x y s α : ℝ) (z : ℂ)
    (i j : Fin 2) {K : Set ℂ} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ v : ℝ × ℂ in 𝓝 (α,z), ∀ t ∈ K,
      ‖undividedJacobiTransfer C D x y s v.1 v.2 t i j -
        undividedJacobiTransfer C D x y s α z t i j‖ < ε := by
  let f (v : (ℝ × ℂ) × ℂ) := undividedJacobiTransfer C D x y s v.1.1 v.1.2 v.2 i j
  have hf : Continuous f := continuous_undividedTransfer_entry C D x y s i j
  apply hK.eventually_forall_of_forall_eventually
  intro t _
  have h0 : Continuous (fun v : (ℝ × ℂ) × ℂ => f ((α,z),v.2)) :=
    hf.comp ((continuous_const (y := (α,z))).prodMk continuous_snd)
  have hc : Continuous (fun v : (ℝ × ℂ) × ℂ => ‖f v-f ((α,z),v.2)‖) :=
    (hf.sub h0).norm
  exact hc.continuousAt.tendsto.eventually_lt_const (by simpa using hε)

#print axioms undividedTransfer_eventually_uniform

end ExtendedHarper
