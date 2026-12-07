import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import ExtendedHarper.DividedTransfer
import ExtendedHarper.JMRegions
import ExtendedHarper.IrrationalOrdinaryRowGrowth
import ExtendedHarper.FreeChainMomentum

/-! Reduction of Theorem 4.1 to the scalar Thouless formula (Step 1) and the vanishing
of the divided exponent on the spectrum (Steps 2 and 3). -/

noncomputable section
namespace ExtendedHarper

open MeasureTheory Filter Topology Set
open scoped Matrix Matrix.Norms.L2Operator

local notation "𝕋" => AddCircle PhasePeriod
local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℂ

def southeastCocycle (C D x y s α : ℝ) (E : ℂ) : JacobiCocycle :=
  dividedJacobiCocycle
    (fun φ => diagonalBond α (restoringHops C D x y s) φ 0)
    (fun φ => eastwardSiteEnergy α (restoringHops C D x y s) φ 0)
    (longitudinalRotation α 1) E

theorem southeastBond_log_mean {C D x y s : ℝ}
    (α : ℝ) (hC : 0 < C) (hD : |D| ≤ C) (hx : |x| ≤ C+D) (hs : s ∈ Set.Icc 0 1) :
    (∫ φ, Real.log ‖diagonalBond α (restoringHops C D x y s) φ 0‖ ∂μ₀) = Real.log C := by
  simp_rw [restoringDiagonalBond_norm]
  exact restoringCircleBond_log_mean α hC hD hx hs

/-- The constant free-chain divided transfer. -/
def freeTransfer (a : ℂ) : M₂ := !![a, -1; 1, 0]

private def freeCoeff (ρ ν : ℂ) : ℕ → ℂ
  | 0 => 0
  | n+1 => ρ * freeCoeff ρ ν n + ν^n

private theorem freeCoeff_recurrence (ρ ν : ℂ) (n : ℕ) :
    freeCoeff ρ ν (n+2) =
      (ρ+ν)*freeCoeff ρ ν (n+1) - (ρ*ν)*freeCoeff ρ ν n := by
  rw [show n+2 = (n+1)+1 by omega, freeCoeff, pow_succ]
  simp only [freeCoeff]
  ring

private theorem freeTransfer_sq (a : ℂ) :
    freeTransfer a * freeTransfer a = a • freeTransfer a - 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [freeTransfer, Matrix.mul_apply, Fin.sum_univ_two, sub_eq_add_neg]

private theorem freeTransfer_pow_succ (ρ ν : ℂ) (h : ρ*ν=1) (n : ℕ) :
    freeTransfer (ρ+ν)^(n+1) =
      freeCoeff ρ ν (n+1) • freeTransfer (ρ+ν) -
        freeCoeff ρ ν n • (1 : M₂) := by
  let A := freeTransfer (ρ+ν)
  have hA : A*A = (ρ+ν) • A - 1 := freeTransfer_sq _
  change A^(n+1) = freeCoeff ρ ν (n+1) • A - freeCoeff ρ ν n • 1
  induction n with
  | zero => simp [freeCoeff, A]
  | succ n ih =>
    rw [pow_succ, ih, sub_mul, smul_mul_assoc, smul_mul_assoc, one_mul, hA,
      smul_sub, smul_smul, freeCoeff_recurrence, h, one_mul]
    rw [sub_smul, mul_comm (ρ+ν)]
    abel

private theorem freeCoeff_norm_le (ρ ν : ℂ) (hρ : ‖ρ‖=1) (hν : ‖ν‖=1)
    (n : ℕ) : ‖freeCoeff ρ ν n‖ ≤ n := by
  induction n with
  | zero => simp [freeCoeff]
  | succ n ih =>
    rw [freeCoeff]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, hρ, one_mul, norm_pow, hν, one_pow, Nat.cast_succ]
    exact add_le_add ih le_rfl

/-- The free transfer's roots on the unit circle give a linear bound
including at the double roots ρ = ν = ±1. -/
theorem freeTransfer_pow_norm_le (ρ ν : ℂ) (h : ρ*ν=1)
    (hρ : ‖ρ‖=1) (hν : ‖ν‖=1) (n : ℕ) :
    ‖freeTransfer (ρ+ν)^n‖ ≤ (‖freeTransfer (ρ+ν)‖+1)*((n : ℝ)+1) := by
  cases n with
  | zero => simp only [pow_zero, norm_one, Nat.cast_zero, zero_add, mul_one]; linarith [norm_nonneg (freeTransfer (ρ+ν))]
  | succ n =>
    rw [freeTransfer_pow_succ ρ ν h n]
    apply (norm_sub_le _ _).trans
    rw [norm_smul, norm_smul, norm_one, mul_one, Nat.cast_succ]
    have h₁ := freeCoeff_norm_le ρ ν hρ hν (n+1)
    have h₂ := freeCoeff_norm_le ρ ν hρ hν n
    push_cast at h₁
    let a := ‖freeTransfer (ρ+ν)‖
    change ‖freeCoeff ρ ν (n+1)‖*a+‖freeCoeff ρ ν n‖ ≤ (a+1)*((n:ℝ)+1+1)
    calc
      _ ≤ ((n:ℝ)+1)*a+(n:ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)) h₂
      _ ≤ _ := by nlinarith [norm_nonneg (freeTransfer (ρ+ν))]

/-- The logarithmic growth rate is zero for all free spectral momenta,
with no simplicity hypothesis on the two transfer roots. -/
theorem freeTransfer_growth_at_momentum (k : ℝ) :
    Tendsto (fun n : ℕ => Real.log ‖freeTransfer (2*(Real.cos k : ℂ))^n‖ / (n : ℝ))
      atTop (𝓝 0) := by
  let ρ := Reflection.phase k
  let ν := Reflection.phase (-k)
  have hρ : ‖ρ‖ = 1 := phase_norm _
  have hν : ‖ν‖ = 1 := phase_norm _
  have hmul : ρ*ν = 1 := by
    dsimp only [ρ,ν]
    rw [← Reflection.phase_add, add_neg_cancel]
    simp [Reflection.phase]
  have hadd : ρ+ν = 2*(Real.cos k : ℂ) := by
    change Reflection.phase k + Reflection.phase (-k) = _
    unfold Reflection.phase
    rw [Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I]
    simp only [Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    ring
  rw [← hadd]
  let A := freeTransfer (ρ+ν)
  let K := ‖A‖+1
  have hK : 0 < K := by dsimp [K]; positivity
  have hdet : A.det = 1 := by simp [A, freeTransfer, Matrix.det_fin_two]
  have hdetpow (n : ℕ) : (A^n).det = 1 := by simp [Matrix.det_pow, hdet]
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, id_eq] using
      (Real.isLittleO_log_id_atTop.comp_tendsto
        (tendsto_natCast_atTop_atTop (R := ℝ))).tendsto_div_nhds_zero
  have hconst (c : ℝ) : Tendsto (fun n : ℕ => c/(n : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
      ((tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul c)
  change Tendsto (fun n : ℕ => Real.log ‖A^n‖ / (n : ℝ)) atTop (𝓝 0)
  have hu : Tendsto (fun n : ℕ => Real.log (2*K)/(n : ℝ) + Real.log (n : ℝ)/(n : ℝ))
      atTop (𝓝 0) := by
    simpa only [zero_add] using (hconst (Real.log (2*K))).add hlog
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hconst (-Real.log 2/2)) hu ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
    apply div_le_div_of_nonneg_right _ hn'
    have h := matrix_two_log_det_le (A^n) (by rw [hdetpow]; exact one_ne_zero)
    rw [hdetpow, norm_one, Real.log_one] at h
    linarith
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hAn : 0 < ‖A^n‖ := norm_pos_iff.mpr (fun z => by
      have hh := hdetpow n
      rw [z, Matrix.det_zero] at hh
      exact zero_ne_one hh)
    have H : ‖A^n‖ ≤ (2*K)*(n : ℝ) := by
      calc
        ‖A^n‖ ≤ K*((n : ℝ)+1) := freeTransfer_pow_norm_le ρ ν hmul hρ hν n
        _ ≤ K*(2*(n : ℝ)) := mul_le_mul_of_nonneg_left (by linarith) hK.le
        _ = _ := by ring
    rw [← add_div, ← Real.log_mul (by positivity : 2*K ≠ 0) hn'.ne']
    exact div_le_div_of_nonneg_right (Real.log_le_log hAn H) hn'.le

/-- At zero restoring strength the southeast cocycle is constant
at the free transfer, at every phase. -/
theorem southeastCocycle_at_zero (C D x y α k : ℝ) (hC : 0 < C) :
    southeastCocycle C D x y 0 α (2*C*Real.cos k : ℝ) =
      fun _ => freeTransfer (2*(Real.cos k : ℂ)) := by
  funext φ
  suffices he : dividedJacobiStep (C : ℂ) (C : ℂ) 0
      ((C : ℂ)*(2*(Real.cos k : ℂ))) = freeTransfer (2*(Real.cos k : ℂ)) by
    simpa [southeastCocycle, dividedJacobiCocycle, diagonalBond,
      eastwardSiteEnergy, restoringHops, Complex.ofReal_mul, mul_comm, mul_left_comm,
      mul_assoc] using he
  have h := dividedJacobiStep_scale hC.ne' 1 1 0 (2*(Real.cos k : ℂ))
  simpa [freeTransfer, dividedJacobiStep] using h

theorem southeastCocycle_zero_growth (C D x y α k : ℝ) (hC : 0 < C) :
    Tendsto (fun n : ℕ => jacobiCocycleLogMean
      (southeastCocycle C D x y 0 α (2*C*Real.cos k : ℝ))
      (longitudinalRotation α 1) n / (n : ℝ)) atTop (𝓝 0) := by
  rw [southeastCocycle_at_zero C D x y α k hC]
  have h (n : ℕ) (φ : 𝕋) :
      jacobiCocycleProduct (fun _ => freeTransfer (2*(Real.cos k : ℂ)))
        (longitudinalRotation α 1) n φ = freeTransfer (2*(Real.cos k : ℂ))^n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [jacobiCocycleProduct, ih, pow_succ']
  simpa only [jacobiCocycleLogMean, h, integral_const, probReal_univ, one_smul] using
    freeTransfer_growth_at_momentum k

/-- Exact free-chain dispersion interval, with the double-root energies
included by spectral closedness. The reverse inclusion uses the
free site measure, whose momentum density is positive on every open
subinterval of `(-π,π)`. -/
theorem freeSoutheast_realSpectrum {C D x y s α : ℝ}
    (hC : 0 < C) (hx : s*x = 0) (hy : s*y = 0) (hD : s^2*D = 0) :
    realSpectrum (hamiltonian α (restoringHops C D x y s)) = Icc (-(2*C)) (2*C) := by
  let H := hamiltonian α (restoringHops C D x y s)
  have hsA : IsSelfAdjoint H := hamiltonian_selfAdjoint α _
  have ht : restoringHops C D x y s = restoringHops C D x y 0 := by
    simp [restoringHops, hx, hy, hD]
  change realSpectrum H = _
  apply le_antisymm
  · intro E hE
    change (E : ℂ) ∈ spectrum ℂ H at hE
    have hOne : ‖(1 : PlaneOperator)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    have hBound := mul_le_of_le_one_right (norm_nonneg H) hOne
    have hn := ((spectrum.norm_le_norm_mul_of_mem hE).trans hBound).trans
      (hamiltonian_norm_le_fluxUniform α (restoringHops C D x y s))
    apply abs_le.mp
    simpa [Complex.norm_real, Real.norm_eq_abs, fluxUniformNormBound,
      restoringHops, hx, hy, hD, abs_of_pos hC] using hn
  · have hclosed : IsClosed (realSpectrum H) :=
      (spectrum.isClosed _).preimage Complex.continuous_ofReal
    rw [← closure_Ioo (show -(2*C) ≠ 2*C by linarith)]
    apply closure_minimal _ hclosed
    intro E hE hnot
    have hnE : E ∈ (realSpectrum H)ᶜ := by
      change (E : ℂ) ∉ spectrum ℂ H
      exact spectrum.notMem_iff.mpr (spectrum.mem_resolventSet_iff.mp hnot)
    obtain ⟨δ,hδ,hsub⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl E hnE
    let J := Ioo (E-δ) (E+δ)
    have hJ : IsOpen J := isOpen_Ioo
    have hz : siteEnergyMeasure H hsA J = 0 := by
      rw [siteEnergyMeasure, Measure.map_apply continuous_subtype_val.measurable hJ.measurableSet]
      have he : Subtype.val ⁻¹' J = (∅ : Set (spectrum ℝ H)) := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro e he
        change E-δ < (e : ℝ) ∧ (e : ℝ) < E+δ at he
        apply hsub (Metric.mem_ball.mpr _)
        · rw [realSpectrum_eq_real_algebraSpectrum H hsA]
          exact e.property
        · rw [Real.dist_eq, abs_lt]
          constructor <;> linarith [he.1,he.2]
      rw [he, measure_empty]
    have hμ : siteEnergyMeasure H hsA = freeEnergyMeasure C := by
      unfold H
      simpa only [ht] using restoring_zero_site_measure_eq_free α C D x y
    rw [hμ, freeEnergyMeasure, Measure.map_apply (by fun_prop) hJ.measurableSet] at hz
    let f (k : ℝ) := 2*C*Real.cos k
    let U := f ⁻¹' J ∩ Ioo (-Real.pi) Real.pi
    let k := Real.arccos (E/(2*C))
    have hf : Continuous f := by unfold f; fun_prop
    have hU : IsOpen U := (hJ.preimage hf).inter isOpen_Ioo
    have hk₀ : -1 < E/(2*C) := (lt_div_iff₀ (by positivity)).mpr (by linarith [hE.1])
    have hk₁ : E/(2*C) < 1 := (div_lt_iff₀ (by positivity)).mpr (by linarith [hE.2])
    have hk : k ∈ U := by
      refine ⟨?_,?_⟩
      · have he : f k = E := by
          change 2*C*Real.cos (Real.arccos (E/(2*C))) = E
          rw [Real.cos_arccos hk₀.le hk₁.le]
          field_simp [hC.ne']
        change f k ∈ J
        rw [he]
        change E-δ < E ∧ E < E+δ
        constructor <;> linarith
      · exact ⟨(neg_lt_zero.mpr Real.pi_pos).trans (Real.arccos_pos.mpr hk₁),
          Real.arccos_lt_pi.mpr hk₀⟩
    have hpos : 0 < volume U := hU.measure_pos volume ⟨k,hk⟩
    have hUp : 0 < freeMomentumMeasure U := by
      have hbox : U ∩ Icc (-Real.pi) Real.pi = U :=
        inter_eq_left.mpr (fun _ hu => Ioo_subset_Icc_self hu.2)
      rw [freeMomentumMeasure, Measure.smul_apply, Measure.restrict_apply hU.measurableSet,
        hbox, smul_eq_mul]
      exact ENNReal.mul_pos (by positivity) hpos.ne'
    exact (ne_of_gt (hUp.trans_le (measure_mono inter_subset_left))) hz

/-- Theorem 4.1, Step 3, the uncoupled case `s x = s y = s² D = 0`: the free chain has
zero growth at every spectral energy, at every strength. -/
theorem freeSoutheast_spectral_zero_growth {C D x y s α E : ℝ}
    (hC : 0 < C) (hx : s*x = 0) (hy : s*y = 0) (hD : s^2*D = 0)
    (hE : (E : ℂ) ∈ spectrum ℂ (hamiltonian α (restoringHops C D x y s))) :
    Tendsto (fun n : ℕ => jacobiCocycleLogMean
      (southeastCocycle C D x y s α E) (longitudinalRotation α 1) n / (n : ℝ))
      atTop (𝓝 0) := by
  have ht : restoringHops C D x y s = restoringHops C D x y 0 := by
    simp [restoringHops, hx, hy, hD]
  have hb : |E| ≤ 2*C := by
    have h := hE
    change E ∈ realSpectrum (hamiltonian α (restoringHops C D x y s)) at h
    rw [freeSoutheast_realSpectrum hC hx hy hD] at h
    exact abs_le.mpr h
  have he : E = 2*C*Real.cos (Real.arccos (E/(2*C))) := by
    have h₀ : -1 ≤ E/(2*C) := (le_div_iff₀ (by positivity)).mpr
      (by linarith [(abs_le.mp hb).1])
    have h₁ : E/(2*C) ≤ 1 := (div_le_iff₀ (by positivity)).mpr
      (by linarith [(abs_le.mp hb).2])
    rw [Real.cos_arccos h₀ h₁]
    field_simp [hC.ne']
  have hT : southeastCocycle C D x y s α E =
      southeastCocycle C D x y 0 α E := by
    unfold southeastCocycle
    rw [ht]
  rw [hT, he]
  exact southeastCocycle_zero_growth C D x y α _ hC

end ExtendedHarper
