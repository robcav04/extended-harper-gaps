import ExtendedHarper.IrrationalFloorLimit
import ExtendedHarper.AvalancheDetNormalization
import ExtendedHarper.DiagonalJacobi

/-! Ordinary (unweighted amplitude) growth of the southeast rows in §5.
Isolated cuts are allowed; all product identities are used on non-cut orbits. -/

noncomputable section
namespace ExtendedHarper
open MeasureTheory Filter Topology Set
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

local notation "𝕋" => AddCircle PhasePeriod
local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℂ

local instance : MeasurableSpace M₂ :=
  inferInstanceAs (MeasurableSpace (Fin 2 → Fin 2 → ℂ))
local instance : BorelSpace M₂ :=
  inferInstanceAs (BorelSpace (Fin 2 → Fin 2 → ℂ))
set_option maxHeartbeats 500000

/-- The transfer for the weighted pair after the scalar division by the present bond. -/
def restoringWeightedCircleTransfer (C D x y s α : ℝ) (z : ℂ) : JacobiCocycle :=
  avalancheNormalize ∘ undividedCircleTransfer C D x y s α z

theorem restoringWeightedCircleTransfer_eq_div_bond (C D x y s α : ℝ) (z : ℂ) (φ : 𝕋) :
    restoringWeightedCircleTransfer C D x y s α z φ =
      ((‖restoringCircleBond C D x s α φ‖ : ℂ)⁻¹) •
        undividedCircleTransfer C D x y s α z φ := by
  simp only [restoringWeightedCircleTransfer, Function.comp_apply, avalancheNormalize,
    undividedCircleTransfer_det, Complex.norm_real, Real.norm_eq_abs,
    Complex.ofReal_inv]
  rw [abs_of_nonneg (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

theorem restoringWeightedCircleTransfer_logMean {C D x y s : ℝ} (α : ℝ) (z : ℂ)
    (hC : 0 < C) (hD : |D| ≤ C) (hx : |x| ≤ C+D) (hs : s ∈ Icc 0 1) (n : ℕ) :
    jacobiCocycleLogMean (restoringWeightedCircleTransfer C D x y s α z)
        (longitudinalRotation α 1) n =
      jacobiCocycleLogMean (undividedCircleTransfer C D x y s α z)
        (longitudinalRotation α 1) n - n * Real.log C := by
  rw [restoringWeightedCircleTransfer,
    avalancheNormalize_logMean _ _ (undividedCircleTransfer_continuous C D x y s α z)
      (undividedCircleTransfer_det_ae_ne_zero hC D x y s α z)
      (undividedCircleTransfer_log_det_integrable C D x y s α z),
    undividedCircleTransfer_log_det_mean α z hC hD hx hs]
  ring

theorem restoringWeightedCircleTransfer_growth {C D x y s : ℝ} (α : ℝ) (z : ℂ)
    (hC : 0 < C) (hD : |D| ≤ C) (hx : |x| ≤ C+D) (hs : s ∈ Icc 0 1) :
    Tendsto (fun n : ℕ => jacobiCocycleLogMean (restoringWeightedCircleTransfer C D x y s α z)
      (longitudinalRotation α 1) n / n) atTop
        (𝓝 (undividedLyapunov hC D x y s α z - Real.log C)) := by
  refine ((tendsto_undividedLyapunov hC D x y s α z).sub_const (Real.log C)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  rw [restoringWeightedCircleTransfer_logMean α z hC hD hx hs, sub_div]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [mul_div_cancel_left₀ _ hn']

#print axioms restoringWeightedCircleTransfer_growth

/-- Use the unweighted consecutive pair for the same real gauged row. -/
def plainJacobiCircleTransfer (r V : 𝕋 → ℝ) (ω : 𝕋) (z : ℂ) : JacobiCocycle :=
  fun φ => !![(z-(V φ : ℂ))/(r φ : ℂ), -(r (φ-ω) : ℂ)/(r φ : ℂ); 1,0]

private def d2 (r : ℂ) : M₂ := Matrix.diagonal ![1,r]

private theorem d2_mul (r s : ℂ) : d2 r * d2 s = d2 (r*s) := by
  rw [d2,d2,Matrix.diagonal_mul_diagonal]
  congr 1
  ext i
  fin_cases i <;> simp

private theorem d2_one : d2 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [d2,Matrix.diagonal]

private theorem d2_norm_le (r : ℝ) (hr : 0 < r) :
    ‖d2 (r : ℂ)‖ ≤ Real.exp |Real.log r| := by
  unfold d2
  rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (Real.exp_pos _).le]
  intro i
  fin_cases i
  · change ‖(1 : ℂ)‖ ≤ _
    rw [norm_one]
    exact Real.one_le_exp_iff.mpr (abs_nonneg _)
  · change ‖(r : ℂ)‖ ≤ _
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
    calc
      r = Real.exp (Real.log r) := (Real.exp_log hr).symm
      _ ≤ _ := Real.exp_le_exp.mpr (le_abs_self _)

private theorem d2_inv_norm_le (r : ℝ) (hr : 0 < r) :
    ‖d2 ((r : ℂ)⁻¹)‖ ≤ Real.exp |Real.log r| := by
  simpa only [Complex.ofReal_inv,Real.log_inv,abs_neg] using d2_norm_le r⁻¹ (inv_pos.mpr hr)

private theorem d2_step (r V : 𝕋 → ℝ) (ω : 𝕋) (z : ℂ) (φ : 𝕋) (hr : r φ ≠ 0) :
    let B : M₂ := !![(z-(V φ : ℂ))/(r φ : ℂ),-(r φ : ℂ)⁻¹;(r φ : ℂ),0]
    plainJacobiCircleTransfer r V ω z φ = d2 ((r φ : ℂ)⁻¹) * B * d2 (r (φ-ω) : ℂ) := by
  have hn : (r φ : ℂ) ≠ 0 := by exact_mod_cast hr
  dsimp only
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [plainJacobiCircleTransfer,d2,Matrix.mul_diagonal,Matrix.diagonal_mul,
      div_eq_mul_inv, mul_comm, mul_inv_cancel₀ hn]

private theorem plainJacobiCircleTransfer_product (r V : 𝕋 → ℝ) (ω : 𝕋) (z : ℂ)
    (φ : 𝕋) (h₀ : r (φ-ω) ≠ 0) (h : ∀ j : ℕ, r (φ+j • ω) ≠ 0) (n : ℕ) :
    let B : JacobiCocycle := fun ψ => !![(z-(V ψ : ℂ))/(r ψ : ℂ),-(r ψ : ℂ)⁻¹;(r ψ : ℂ),0]
    jacobiCocycleProduct (plainJacobiCircleTransfer r V ω z) ω n φ =
      d2 ((r (φ+n • ω-ω) : ℂ)⁻¹) * jacobiCocycleProduct B ω n φ * d2 (r (φ-ω) : ℂ) := by
  dsimp only
  induction n with
  | zero =>
    have hn : (r (φ-ω) : ℂ) ≠ 0 := by exact_mod_cast h₀
    simp [jacobiCocycleProduct,d2_mul,d2_one,inv_mul_cancel₀ hn]
  | succ n ih =>
    have hn' : r (φ+n • ω-ω) ≠ 0 := by
      cases n with
      | zero => simpa using h₀
      | succ k => simpa [succ_nsmul,← add_assoc] using h k
    have hn : (r (φ+n • ω-ω) : ℂ) ≠ 0 := by exact_mod_cast hn' 
    rw [jacobiCocycleProduct,jacobiCocycleProduct,ih,d2_step _ _ _ _ _ (h n)]
    simp only [succ_nsmul, ← add_assoc, add_sub_cancel_right]
    simp only [mul_assoc]
    rw [← mul_assoc (d2 (r (φ+n • ω-ω) : ℂ)),d2_mul,mul_inv_cancel₀ hn,d2_one,one_mul]


private theorem endpoint_log_le (X U V : M₂) (a b : ℝ)
    (hX : X ≠ 0) (hUXV : U * X * V ≠ 0)
    (hU : ‖U‖ ≤ Real.exp a) (hV : ‖V‖ ≤ Real.exp b) :
    Real.log ‖U * X * V‖ ≤ Real.log ‖X‖ + (a+b) := by
  have h := calc
    ‖U * X * V‖ ≤ ‖U * X‖ * ‖V‖ := norm_mul_le _ _
    _ ≤ (‖U‖ * ‖X‖) * ‖V‖ := by gcongr; exact norm_mul_le _ _
    _ ≤ (Real.exp a * ‖X‖) * Real.exp b := by gcongr
  apply (Real.log_le_log (norm_pos_iff.mpr hUXV) h).trans
  rw [Real.log_mul (mul_ne_zero (Real.exp_pos _).ne' (norm_ne_zero_iff.mpr hX))
    (Real.exp_pos _).ne', Real.log_mul (Real.exp_pos _).ne'
    (norm_ne_zero_iff.mpr hX),Real.log_exp,Real.log_exp]
  ring_nf
  exact le_rfl

private theorem plainJacobiCircleTransfer_log_diff (r V : 𝕋 → ℝ) (ω : 𝕋) (z : ℂ)
    (φ : 𝕋) (h₀ : 0 < r (φ-ω)) (h : ∀ j : ℕ, 0 < r (φ+j • ω)) (n : ℕ) :
    let B : JacobiCocycle := fun ψ => !![(z-(V ψ : ℂ))/(r ψ : ℂ),-(r ψ : ℂ)⁻¹;(r ψ : ℂ),0]
    |Real.log ‖jacobiCocycleProduct (plainJacobiCircleTransfer r V ω z) ω n φ‖ -
      Real.log ‖jacobiCocycleProduct B ω n φ‖| ≤
      |Real.log (r (φ+n • ω-ω))| + |Real.log (r (φ-ω))| := by
  intro B
  let X := jacobiCocycleProduct B ω n φ
  let Y := jacobiCocycleProduct (plainJacobiCircleTransfer r V ω z) ω n φ
  let a := r (φ+n • ω-ω)
  let b := r (φ-ω)
  have ha : 0 < a := by
    dsimp only [a]
    cases n with
    | zero => simpa using h₀
    | succ k => simpa [succ_nsmul,← add_assoc] using h k
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast h₀.ne'
  have he : Y = d2 ((a : ℂ)⁻¹) * X * d2 (b : ℂ) :=
    plainJacobiCircleTransfer_product r V ω z φ h₀.ne' (fun j => (h j).ne') n
  have hr : X = d2 (a : ℂ) * Y * d2 ((b : ℂ)⁻¹) := by
    rw [he, ← mul_assoc _ _ (d2 (b : ℂ)), ← mul_assoc _ _ X,d2_mul,mul_inv_cancel₀ ha',
      d2_one,one_mul,mul_assoc,d2_mul,mul_inv_cancel₀ hb',d2_one,mul_one]
  have hX : X ≠ 0 := by
    have hdet : X.det ≠ 0 := by
      dsimp only [X]
      rw [jacobiCocycleProduct_det]
      apply Finset.prod_ne_zero_iff.mpr
      intro j _
      have hn : ((r (φ+j • ω) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (h j).ne'
      simp [B, Matrix.det_fin_two,hn]
    exact fun e => hdet (by simp [e])
  have hY : Y ≠ 0 := fun e => hX (by simp [hr,e])
  have hu := endpoint_log_le X _ _ _ _ hX (he ▸ hY)
    (d2_inv_norm_le a ha) (d2_norm_le b h₀)
  have hl := endpoint_log_le Y _ _ _ _ hY (hr ▸ hX)
    (d2_norm_le a ha) (d2_inv_norm_le b h₀)
  rw [← he] at hu
  rw [← hr] at hl
  exact abs_le.mpr ⟨by linarith,by linarith⟩


private theorem measurable_product_of_measurable (B : JacobiCocycle)
    (hB : Measurable B) (ω : 𝕋) (n : ℕ) :
    Measurable (jacobiCocycleProduct B ω n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact ((continuous_mul : Continuous (fun x : M₂ × M₂ => x.1 * x.2)).measurable).comp
      ((hB.comp (measurable_id.add_const (n • ω))).prodMk ih)

private theorem plainJacobiCircleTransfer_measurable (r V : 𝕋 → ℝ) (ω : 𝕋) (z : ℂ)
    (hr : Measurable r) (hV : Measurable V) :
    Measurable (plainJacobiCircleTransfer r V ω z) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  have hVR : Measurable (fun φ => (V φ : ℂ)) := Complex.continuous_ofReal.measurable.comp hV
  have hrR : Measurable (fun φ => (r φ : ℂ)) := Complex.continuous_ofReal.measurable.comp hr
  fin_cases i <;> fin_cases j
  · exact (measurable_const.sub hVR).div hrR
  · exact (hrR.comp (measurable_id.sub_const ω)).neg.div hrR
  · exact measurable_const
  · exact measurable_const

private theorem integral_log_diff_le {f g k : 𝕋 → ℝ}
    (hf : AEStronglyMeasurable f μ₀) (hg : Integrable g μ₀)
    (hk : Integrable k μ₀) (hbound : ∀ᵐ φ ∂μ₀, |f φ-g φ| ≤ k φ) :
    |(∫ φ, f φ ∂μ₀) - ∫ φ, g φ ∂μ₀| ≤ ∫ φ, k φ ∂μ₀ := by
  have hfi : Integrable f μ₀ := by
    refine (hg.norm.add hk).mono' hf ?_
    filter_upwards [hbound] with φ hφ
    change ‖f φ‖ ≤ ‖g φ‖ + k φ
    simp only [Real.norm_eq_abs]
    have htri := abs_add_le (g φ) (f φ - g φ)
    rw [show g φ + (f φ-g φ) = f φ by ring] at htri
    linarith
  rw [← integral_sub hfi hg,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  apply integral_mono_ae (hfi.sub hg).norm hk
  change ∀ᵐ φ ∂μ₀, ‖f φ - g φ‖ ≤ k φ
  simpa only [Real.norm_eq_abs] using hbound

private theorem integrable_endpoint_error {f : 𝕋 → ℝ} (hf : Integrable f μ₀)
    (a b : 𝕋) :
    Integrable (fun φ => f (φ+a) + f (φ+b)) μ₀ ∧
      (∫ φ, (f (φ+a) + f (φ+b)) ∂μ₀) = 2 * ∫ φ, f φ ∂μ₀ := by
  have ha : Integrable (fun φ => f (φ+a)) μ₀ :=
    (measurePreserving_add_right μ₀ a).integrable_comp_of_integrable hf
  have hb : Integrable (fun φ => f (φ+b)) μ₀ :=
    (measurePreserving_add_right μ₀ b).integrable_comp_of_integrable hf
  refine ⟨ha.add hb,?_⟩
  rw [integral_add ha hb,integral_add_right_eq_self f a,
    integral_add_right_eq_self f b,two_mul]

private theorem ae_orbit_nocut (r : 𝕋 → ℝ) (ω : 𝕋)
    (hp : ∀ᵐ φ ∂μ₀, 0 < r φ) :
    ∀ᵐ φ ∂μ₀, (∀ j : ℕ, 0 < r (φ+j • ω)) ∧ 0 < r (φ-ω) := by
  have hrot (j : 𝕋) : MeasurePreserving (fun φ : 𝕋 => φ+j) μ₀ μ₀ :=
    measurePreserving_add_right μ₀ j
  have hp' : ∀ᵐ φ ∂μ₀, ∀ j : ℕ, 0 < r (φ+j • ω) := by
    rw [ae_all_iff]
    intro j
    exact (hrot (j • ω)).quasiMeasurePreserving.ae (p := fun ψ => 0 < r ψ) hp
  have hprev : ∀ᵐ φ ∂μ₀, 0 < r (φ-ω) := by
    simpa only [sub_eq_add_neg] using (hrot (-ω)).quasiMeasurePreserving.ae (p := fun ψ => 0 < r ψ) hp
  exact hp'.and hprev

private theorem plainJacobiCircleTransfer_mean_diff (r V : 𝕋 → ℝ) (ω : 𝕋) (z : ℂ)
    (hr : Measurable r) (hV : Measurable V)
    (hp : ∀ᵐ φ ∂μ₀, 0 < r φ) (hi : Integrable (fun φ => Real.log (r φ)) μ₀)
    (n : ℕ) :
    let B : JacobiCocycle := fun ψ => !![(z-(V ψ : ℂ))/(r ψ : ℂ),-(r ψ : ℂ)⁻¹;(r ψ : ℂ),0]
    Integrable (fun φ => Real.log ‖jacobiCocycleProduct B ω n φ‖) μ₀ →
    |jacobiCocycleLogMean (plainJacobiCircleTransfer r V ω z) ω n -
        jacobiCocycleLogMean B ω n| ≤ 2 * ∫ φ, |Real.log (r φ)| ∂μ₀ := by
  intro B hiB
  let P := plainJacobiCircleTransfer r V ω z
  let f := fun φ => Real.log ‖jacobiCocycleProduct P ω n φ‖
  let g := fun φ => Real.log ‖jacobiCocycleProduct B ω n φ‖
  let k := fun φ => |Real.log (r (φ+(n • ω-ω)))| + |Real.log (r (φ + -ω))|
  have hbound : ∀ᵐ φ ∂μ₀, |f φ-g φ| ≤ k φ := by
    filter_upwards [ae_orbit_nocut r ω hp] with φ hφ
    have he : φ + (n • ω - ω) = φ+n • ω-ω := by abel
    have he' : φ + -ω = φ-ω := (sub_eq_add_neg _ _).symm
    rw [show k φ = |Real.log (r (φ+n • ω-ω))| + |Real.log (r (φ-ω))| by
      simp only [k,he,he']]
    exact plainJacobiCircleTransfer_log_diff r V ω z φ hφ.2 hφ.1 n
  obtain ⟨hki, hkm⟩ := integrable_endpoint_error hi.abs (n • ω-ω) (-ω)
  have hP : Measurable P := plainJacobiCircleTransfer_measurable r V ω z hr hV
  have hfa : AEStronglyMeasurable f μ₀ := (Real.measurable_log.comp
    (measurable_product_of_measurable P hP ω n).norm).aestronglyMeasurable
  exact (integral_log_diff_le hfa hiB hki hbound).trans_eq hkm

private theorem weighted_plain_eq (C D x y s α : ℝ) (z : ℂ) (φ : 𝕋)
    (hn : restoringCircleBond C D x s α φ ≠ 0) :
    let r : ℝ := ‖restoringCircleBond C D x s α φ‖
    let V : ℝ := eastwardSiteEnergy α (restoringHops C D x y s) φ 0
    restoringWeightedCircleTransfer C D x y s α z φ =
      !![(z-(V : ℂ))/(r : ℂ),-(r : ℂ)⁻¹;(r : ℂ),0] := by
  intro r V
  have hn' : (r : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hn
  rw [restoringWeightedCircleTransfer_eq_div_bond,undividedCircleTransfer]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [r,V,div_eq_mul_inv,mul_comm,pow_two, show (‖restoringCircleBond C D x s α φ‖ : ℂ) ≠ 0 from hn']

/-- Ordinary Jacobi transfer for the phase-rephased restoring row. -/
def restoringPlainCircleTransfer (C D x y s α : ℝ) (z : ℂ) : JacobiCocycle :=
  plainJacobiCircleTransfer (fun φ => ‖restoringCircleBond C D x s α φ‖)
    (fun φ => eastwardSiteEnergy α (restoringHops C D x y s) φ 0)
    (longitudinalRotation α 1) z

theorem restoringPlainCircleTransfer_mean_diff {C : ℝ} (hC : 0 < C) (D x y s α : ℝ)
    (z : ℂ) (n : ℕ) :
    |jacobiCocycleLogMean (restoringPlainCircleTransfer C D x y s α z)
        (longitudinalRotation α 1) n -
      jacobiCocycleLogMean (restoringWeightedCircleTransfer C D x y s α z)
        (longitudinalRotation α 1) n| ≤
      2 * ∫ φ, |Real.log ‖restoringCircleBond C D x s α φ‖| ∂μ₀ := by
  let r : 𝕋 → ℝ := fun φ => ‖restoringCircleBond C D x s α φ‖
  let V : 𝕋 → ℝ := fun φ => eastwardSiteEnergy α (restoringHops C D x y s) φ 0
  let ω := longitudinalRotation α 1
  let A := undividedCircleTransfer C D x y s α z
  let B : JacobiCocycle := fun ψ => !![(z-(V ψ : ℂ))/(r ψ : ℂ),-(r ψ : ℂ)⁻¹;(r ψ : ℂ),0]
  have hV : Continuous V := by
    unfold V eastwardSiteEnergy eastwardWeight
    fun_prop
  have hb := restoringCircleBond_ae_ne_zero hC D x s α
  have hBp : ∀ᵐ φ ∂μ₀, jacobiCocycleProduct B ω n φ =
      jacobiCocycleProduct (restoringWeightedCircleTransfer C D x y s α z) ω n φ := by
    induction n with
    | zero => exact Eventually.of_forall fun _ => rfl
    | succ n ih =>
      have hn := (measurePreserving_add_right (G := 𝕋) μ₀ (n • ω)).quasiMeasurePreserving.ae hb
      filter_upwards [ih,hn] with φ hφ hnφ
      rw [jacobiCocycleProduct,jacobiCocycleProduct,hφ,weighted_plain_eq _ _ _ _ _ _ _ _ hnφ]
  have hLogB : (fun φ => Real.log ‖jacobiCocycleProduct B ω n φ‖)
      =ᵐ[μ₀] (fun φ => Real.log ‖jacobiCocycleProduct (restoringWeightedCircleTransfer C D x y s α z) ω n φ‖) :=
    hBp.mono fun φ hφ => congrArg (fun M : M₂ => Real.log ‖M‖) hφ
  have hBi : Integrable (fun φ => Real.log ‖jacobiCocycleProduct B ω n φ‖) μ₀ := by
    have hdet := undividedCircleTransfer_log_det_integrable C D x y s α z
    have hda := undividedCircleTransfer_det_ae_ne_zero hC D x y s α z
    have hm := (jacobiCocycleProduct_log_norm_integrable A ω
      (undividedCircleTransfer_continuous C D x y s α z) hda hdet n).sub
        ((jacobiCocycleProduct_log_det_mean A ω hda hdet n).1.div_const 2)
    apply hm.congr
    filter_upwards [hLogB,jacobiCocycleProduct_det_ae_ne_zero A ω hda n] with φ hφ ha
    rw [hφ,restoringWeightedCircleTransfer,← avalancheNormalize_product, avalancheNormalize_logNorm _ ha]
    rfl
  have h := plainJacobiCircleTransfer_mean_diff r V ω z
    (restoringCircleBond_continuous C D x s α).norm.measurable hV.measurable
    (hb.mono fun φ h => norm_pos_iff.mpr h) (restoringCircleBond_log_integrable C D x s α) n hBi
  rwa [show jacobiCocycleLogMean B ω n =
    jacobiCocycleLogMean (restoringWeightedCircleTransfer C D x y s α z) ω n from
    integral_congr_ae hLogB] at h

theorem restoringPlainCircleTransfer_growth {C D x y s : ℝ} (α : ℝ) (z : ℂ)
    (hC : 0 < C) (hD : |D| ≤ C) (hx : |x| ≤ C+D) (hs : s ∈ Icc 0 1) :
    Tendsto (fun n : ℕ => jacobiCocycleLogMean (restoringPlainCircleTransfer C D x y s α z)
      (longitudinalRotation α 1) n / n) atTop
        (𝓝 (undividedLyapunov hC D x y s α z - Real.log C)) := by
  let X (n : ℕ) := jacobiCocycleLogMean (restoringPlainCircleTransfer C D x y s α z)
    (longitudinalRotation α 1) n / n
  let Y (n : ℕ) := jacobiCocycleLogMean (restoringWeightedCircleTransfer C D x y s α z)
    (longitudinalRotation α 1) n / n
  let K := 2 * ∫ φ, |Real.log ‖restoringCircleBond C D x s α φ‖| ∂μ₀
  have hK : Tendsto (fun n : ℕ => K / (n : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero,Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul K
  have hY : Tendsto Y atTop (𝓝 (undividedLyapunov hC D x y s α z - Real.log C)) :=
    restoringWeightedCircleTransfer_growth α z hC hD hx hs
  have hbound : ∀ᶠ n in atTop, Y n - K/(n : ℝ) ≤ X n ∧ X n ≤ Y n + K/(n : ℝ) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have h := div_le_div_of_nonneg_right (restoringPlainCircleTransfer_mean_diff hC D x y s α z n) hn'.le
    rw [← abs_of_pos hn',← abs_div,sub_div] at h
    have he : |X n - Y n| ≤ K/(n : ℝ) := by simpa only [abs_of_pos hn'] using h
    obtain ⟨h₁,h₂⟩ := abs_le.mp he
    exact ⟨by linarith,by linarith⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ?_ ?_
    (hbound.mono fun _ h => h.1) (hbound.mono fun _ h => h.2)
  · simpa only [sub_zero] using hY.sub hK
  · simpa only [add_zero] using hY.add hK

#print axioms restoringPlainCircleTransfer_growth

/-- The printed bond factor, at every phase and longitudinal site. -/
theorem restoringDiagonalBond_eq_phase_mul (C D x y s α φ : ℝ) (j : ℤ) :
    diagonalBond α (restoringHops C D x y s) (φ : 𝕋) j =
      Reflection.phase (φ+(2*(j : ℝ)+1)*Real.pi*α) *
        eastwardBond α (restoringHops C D x y s) (φ : 𝕋) j := by
  rw [diagonalBond_at_angle,eastwardBond_eq_analyticBond,complexBond_eq_circuit]
  let θ := φ+(2*(j : ℝ)+1)*Real.pi*α
  rw [show φ+2*(j : ℝ)*Real.pi*α+Real.pi*α = θ by dsimp [θ]; ring]
  change (C : ℂ) + (s*x : ℝ) * Reflection.phase θ +
      (s^2*D : ℝ) * Reflection.phase (2*θ) =
    Reflection.phase θ * eastCircuitBond C D x s θ
  unfold eastCircuitBond
  rw [show Reflection.phase (2*θ) = Reflection.phase θ ^ 2 from
      (Reflection.phase_pow θ 2).symm, mul_add,mul_add]
  have ht : Reflection.phase θ * Reflection.phase (-θ) = 1 := by
    rw [← Reflection.phase_add,add_neg_cancel,Reflection.phase]
    simp
  linear_combination - (C : ℂ) * ht

theorem restoringDiagonalBond_norm (C D x y s α : ℝ) (φ : 𝕋) (j : ℤ) :
    ‖diagonalBond α (restoringHops C D x y s) φ j‖ =
      ‖eastwardBond α (restoringHops C D x y s) φ j‖ := by
  obtain ⟨r,rfl⟩ := QuotientAddGroup.mk_surjective φ
  rw [restoringDiagonalBond_eq_phase_mul, norm_mul, phase_norm,one_mul]

/-- The unit phase change on the actual row leaves the onsite term and
replaces each directed bond by its modulus. -/
theorem southeastRow_gauge_action (α : ℝ) (t : Hoppings) (φ : 𝕋)
    (f : ℤ → ℂ) (j : ℤ) :
    let β := diagonalBond α t φ
    let u : ℤ → ℂ := fun j => bondGauge β j * f j
    bondGauge β j * diagonalRowAction α t φ f j =
      (‖β (j-1)‖ : ℂ) * u (j-1) + (eastwardSiteEnergy α t φ j : ℂ) * u j +
        (‖β j‖ : ℂ) * u (j+1) := by
  intro β u
  change bondGauge β j *
      (conj (β (j-1)) * f (j-1) + (eastwardSiteEnergy α t φ j : ℂ) * f j +
        β j * f (j+1)) = _
  calc
    _ = (bondGauge β j * conj (β (j-1))) * f (j-1) +
        (eastwardSiteEnergy α t φ j : ℂ) * u j +
        (bondGauge β j * β j) * f (j+1) := by dsimp only [u]; ring
    _ = _ := by rw [bondGauge_backward β j,bondGauge_forward β j,mul_assoc,mul_assoc]

/-- The transfer of the actual southeast row after site rephasing to
positive bonds. The pair is the ordinary unweighted amplitude pair. -/
def southeastPlainCircleTransfer (C D x y s α : ℝ) (z : ℂ) : JacobiCocycle :=
  plainJacobiCircleTransfer
    (fun φ => ‖diagonalBond α (restoringHops C D x y s) φ 0‖)
    (fun φ => eastwardSiteEnergy α (restoringHops C D x y s) φ 0)
    (longitudinalRotation α 1) z

theorem southeastPlainCircleTransfer_eq (C D x y s α : ℝ) (z : ℂ) :
    southeastPlainCircleTransfer C D x y s α z = restoringPlainCircleTransfer C D x y s α z := by
  unfold southeastPlainCircleTransfer restoringPlainCircleTransfer
  congr 1
  funext φ
  rw [restoringDiagonalBond_norm]
  rfl

/-- The phase-averaged ordinary (site-rephased) southeast growth per site. -/
def southeastRowLyapunov (C D x y s α : ℝ) (z : ℂ) : ℝ :=
  limUnder atTop (fun n : ℕ => jacobiCocycleLogMean (southeastPlainCircleTransfer C D x y s α z)
    (longitudinalRotation α 1) n / n)

theorem southeastRowLyapunov_eq {C D x y s : ℝ} (α : ℝ) (z : ℂ)
    (hC : 0 < C) (hD : |D| ≤ C) (hx : |x| ≤ C+D) (hs : s ∈ Icc 0 1) :
    southeastRowLyapunov C D x y s α z = undividedLyapunov hC D x y s α z - Real.log C := by
  unfold southeastRowLyapunov
  rw [southeastPlainCircleTransfer_eq]
  exact (restoringPlainCircleTransfer_growth α z hC hD hx hs).limUnder_eq

theorem southeastRowLyapunov_Thouless_real {C D x y s α : ℝ} (hα : Irrational α)
    (hC : 0 < C) (hD : |D| ≤ C) (hx : |x| ≤ C+D) (hs : s ∈ Icc 0 1)
    (hc : ∀ z, ContinuousAt (fun v : ℝ × ℂ => undividedLyapunov hC D x y s v.1 v.2) (α,z))
    (E : ℝ) :
    siteLogPotential (siteEnergyMeasure (hamiltonian α (restoringHops C D x y s))
      (hamiltonian_selfAdjoint α (restoringHops C D x y s))) E =
    ((southeastRowLyapunov C D x y s α (E : ℂ) + Real.log C : ℝ) : EReal) := by
  obtain ⟨p,q,hq,_,_,hf⟩ := irrational_has_reduced_rationalFlux_sequence α hα
  rw [irrationalThouless_real_of_continuity p q hq hC D x y s hf hc E,
    southeastRowLyapunov_eq α (E : ℂ) hC hD hx hs,sub_add_cancel]

#print axioms southeastRowLyapunov_Thouless_real
end ExtendedHarper
