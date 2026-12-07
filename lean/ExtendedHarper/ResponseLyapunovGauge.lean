import ExtendedHarper.FloorAssembly
import ExtendedHarper.ReflectedOperator

/-! The response uses ordinary reflected-row transfers. The row phase
gauge also acts on their two consecutive coordinates, and telescopes to
unitary factors at the ends of every finite product. -/

noncomputable section
namespace ExtendedHarper
open MeasureTheory Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate
local notation "𝕋" => AddCircle PhasePeriod
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℂ
local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)

def transferBondGauge (β : ℤ → ℂ) (j : ℤ) : M₂ :=
  Matrix.diagonal ![bondGauge β j,bondGauge β (j-1)]

theorem transferBondGauge_unitary (β : ℤ → ℂ) (j : ℤ) :
    transferBondGauge β j ∈ unitary M₂ := by
  rw [Unitary.mem_iff]
  constructor <;> rw [Matrix.star_eq_conjTranspose, transferBondGauge, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one] <;> congr 1 <;> ext i <;> fin_cases i <;>
    simp [Complex.conj_mul', Complex.mul_conj, Complex.normSq_eq_norm_sq, bondGauge_norm]

/-- The sitewise row-gauge identity in the two-coordinate transfer variables. -/
theorem transferBondGauge_step (β : ℤ → ℂ) (E : ℂ) (j : ℤ)
    (hβ : β j ≠ 0) (v : ℝ) :
    transferBondGauge β (j+1) * dividedJacobiStep (β j) (β (j-1)) v E =
      dividedJacobiStep (‖β j‖ : ℂ) (‖β (j-1)‖ : ℂ) v E * transferBondGauge β j := by
  have hβ' : (‖β j‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hβ)
  have hfor := bondGauge_forward β j
  have hback := bondGauge_backward β j
  ext i k
  fin_cases i <;> fin_cases k
  all_goals
    simp [transferBondGauge, dividedJacobiStep, Matrix.diagonal_mul,
      Matrix.mul_diagonal, smul_eq_mul]
  · field_simp
    linear_combination (E-(v : ℂ)) * hfor.symm
  · field_simp
    linear_combination (conj (β (j-1))) * hfor.symm + β j * hback
  · simp [hβ,hβ']

private def sampleBond (b : 𝕋 → ℂ) (φ ω : 𝕋) (j : ℤ) : ℂ :=
  b (φ+j • ω)

/-- Exact finite telescoping identity, before taking norms. -/
theorem dividedProduct_modulus_gauge (b : 𝕋 → ℂ) (V : 𝕋 → ℝ)
    (ω : 𝕋) (E : ℂ) (φ : 𝕋) (hb : ∀ ψ, b ψ ≠ 0) (n : ℕ) :
    let β := sampleBond b φ ω
    transferBondGauge β (n : ℤ) *
      jacobiCocycleProduct (dividedJacobiCocycle b V ω E) ω n φ =
        jacobiCocycleProduct (dividedJacobiCocycle (fun ψ => (‖b ψ‖ : ℂ)) V ω E) ω n φ *
          transferBondGauge β 0 := by
  let β := sampleBond b φ ω
  change transferBondGauge β (n : ℤ) *
      jacobiCocycleProduct (dividedJacobiCocycle b V ω E) ω n φ =
      jacobiCocycleProduct (dividedJacobiCocycle (fun ψ => (‖b ψ‖ : ℂ)) V ω E) ω n φ *
        transferBondGauge β 0
  have hstep (j : ℕ) :
      transferBondGauge β ((j : ℤ)+1) *
        dividedJacobiCocycle b V ω E (φ+j • ω) =
      dividedJacobiCocycle (fun ψ => (‖b ψ‖ : ℂ)) V ω E (φ+j • ω) *
        transferBondGauge β (j : ℤ) := by
    have hp : φ + ((j : ℤ)-1) • ω = φ + j • ω - ω := by
      rw [sub_zsmul, one_zsmul, natCast_zsmul, add_sub_assoc, sub_eq_add_neg]
    have hh := transferBondGauge_step β E (j : ℤ)
      (hb (φ+(j : ℤ) • ω)) (V (φ+j • ω))
    simpa only [β, sampleBond, dividedJacobiCocycle, hp, natCast_zsmul] using hh
  induction n with
  | zero => simp [jacobiCocycleProduct]
  | succ n ih =>
    rw [Int.natCast_succ, jacobiCocycleProduct, jacobiCocycleProduct, ← mul_assoc,
      hstep n, mul_assoc, ih, mul_assoc]

/-- Points with equal bond moduli have exactly equal finite transfer
norms, because the endpoint factors are unitary. -/
theorem dividedProduct_norm_eq_of_bond_norm (b b' : 𝕋 → ℂ) (V : 𝕋 → ℝ)
    (ω : 𝕋) (E : ℂ) (hb : ∀ ψ, b ψ ≠ 0) (hbb : ∀ ψ, ‖b' ψ‖ = ‖b ψ‖)
    (n : ℕ) (φ : 𝕋) :
    ‖jacobiCocycleProduct (dividedJacobiCocycle b' V ω E) ω n φ‖ =
      ‖jacobiCocycleProduct (dividedJacobiCocycle b V ω E) ω n φ‖ := by
  have hb' (ψ) : b' ψ ≠ 0 := norm_ne_zero_iff.mp (by rw [hbb]; exact norm_ne_zero_iff.mpr (hb ψ))
  have hh (c : 𝕋 → ℂ) (hc : ∀ ψ, c ψ ≠ 0) :
      ‖jacobiCocycleProduct (dividedJacobiCocycle c V ω E) ω n φ‖ =
        ‖jacobiCocycleProduct (dividedJacobiCocycle (fun ψ => (‖c ψ‖ : ℂ)) V ω E) ω n φ‖ := by
    let β := sampleBond c φ ω
    let U : unitary M₂ := ⟨transferBondGauge β (n : ℤ), transferBondGauge_unitary ..⟩
    let U₀ : unitary M₂ := ⟨transferBondGauge β 0, transferBondGauge_unitary ..⟩
    have h := congrArg norm (dividedProduct_modulus_gauge c V ω E φ hc n)
    change ‖(U : M₂) * _‖ = ‖_ * (U₀ : M₂)‖ at h
    simpa only [CStarRing.norm_coe_unitary_mul,CStarRing.norm_mul_coe_unitary] using h
  rw [hh b hb, hh b' hb']
  simp_rw [hbb]

/-- The reflected forward bond as a well-defined circle function. -/
def reflectedCircleBond (α C s : ℝ) (u v : ℂ) (φ : 𝕋) : ℂ :=
  reflectedBond C s u v (fourier 1 φ * Reflection.phase (Real.pi*α))

theorem reflectedCircleBond_orbit (α C s φ : ℝ) (u v : ℂ) (j : ℤ) :
    reflectedCircleBond α C s u v
      ((φ : 𝕋)+j • longitudinalRotation α 1) = bondAt α C s φ u v j := by
  unfold reflectedCircleBond bondAt
  rw [longitudinalRotation_int_smul, longitudinalRotation, ← QuotientAddGroup.mk_add,
    phase_fourier_real, ← Reflection.phase_add]
  congr 2
  push_cast
  ring

/-- Circle transfer for the ordinary reflected row. -/
def reflectedDividedCocycle (α C D x y s : ℝ) (u v E : ℂ) : JacobiCocycle :=
  dividedJacobiCocycle (reflectedCircleBond α C s u v)
    (fun φ => eastwardSiteEnergy α (restoringHops C D x y s) φ 0)
    (longitudinalRotation α 1) E

theorem reflectedDividedCocycle_orbit (α C D x y s φ : ℝ) (u v E : ℂ) (j : ℤ) :
    reflectedDividedCocycle α C D x y s u v E
      ((φ : 𝕋)+j • longitudinalRotation α 1) =
      dividedJacobiStep (bondAt α C s φ u v j)
        (bondAt α C s φ u v (j-1))
        (eastwardSiteEnergy α (restoringHops C D x y s) (φ : 𝕋) j) E := by
  have hp : ((φ : 𝕋)+j • longitudinalRotation α 1)-longitudinalRotation α 1 =
    (φ : 𝕋)+(j-1) • longitudinalRotation α 1 := by
    rw [sub_zsmul, one_zsmul, add_sub_assoc, sub_eq_add_neg]
  unfold reflectedDividedCocycle dividedJacobiCocycle
  rw [hp, reflectedCircleBond_orbit, reflectedCircleBond_orbit,
    longitudinalRotation_int_smul]
  dsimp only
  rw [eastwardSiteEnergy_rotate, zero_add]

theorem reflectedCircleBond_norm_eq_physical (α C D x y s : ℝ)
    {u v : ℂ} (hC : C ≠ 0) (hx : u+v = (x : ℂ)) (hp : u*v = ((C*D : ℝ) : ℂ))
    (φ : 𝕋) :
    ‖reflectedCircleBond α C s u v φ‖ =
      ‖diagonalBond α (restoringHops C D x y s) φ 0‖ := by
  obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective φ
  have h := reflectedCircleBond_orbit α C s t u v 0
  simp only [zero_zsmul, add_zero] at h
  rw [h]
  exact bondAt_norm_eq_diagonal α C D x y s t hC hx hp 0

/-- On the no-cut part of the ray, both factors stay bounded away from zero,
giving one explicit lower bound for all original and reflected phases. -/
theorem reflectedCircleBond_norm_lower (α C D x s : ℝ)
    {u v : ℂ} (hC : 0 < C) (hD : |D| ≤ C) (hx : |x| ≤ C+D)
    (hs : |s| < 1) (hsum : u+v = (x : ℂ)) (hp : u*v = ((C*D : ℝ) : ℂ))
    (φ : 𝕋) : C*(1-|s|)^2 ≤ ‖reflectedCircleBond α C s u v φ‖ := by
  obtain ⟨hu,hv⟩ := restoring_root_norm_le hC hD hx hsum hp
  let ζ := fourier 1 φ * Reflection.phase (Real.pi*α)
  have hζ : ‖ζ‖ = 1 := by
    simp only [ζ, norm_mul, fourier_apply, Circle.norm_coe,
      show ‖Reflection.phase (Real.pi*α)‖ = 1 from Complex.norm_exp_ofReal_mul_I _, mul_one]
  have hfac (w : ℂ) (hw : ‖w‖ ≤ C) : 1 - |s| ≤ ‖1 + (s : ℂ)*w*ζ/(C : ℂ)‖ := by
    have hle : ‖(s : ℂ)*w*ζ/(C : ℂ)‖ ≤ |s| := by
      rw [norm_div, norm_mul, norm_mul, hζ, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hC]
      exact (div_le_iff₀ hC).mpr (mul_le_mul_of_nonneg_left hw (abs_nonneg _))
    have htri := norm_sub_le (1 + (s : ℂ)*w*ζ/(C : ℂ)) ((s : ℂ)*w*ζ/(C : ℂ))
    rw [add_sub_cancel_right, norm_one] at htri
    linarith
  change _ ≤ ‖reflectedBond C s u v ζ‖
  rw [reflectedBond_factor C s u v ζ hC.ne' hζ, norm_mul, norm_mul,
    Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hC, pow_two, ← mul_assoc]
  have hnon : 0 ≤ 1 - |s| := sub_nonneg.mpr hs.le
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hfac u hu) hC.le) (hfac v hv)
    hnon (by positivity)

/-- Equality of the finite log growth means for physical and
reflected divided cocycles, before taking the Lyapunov limit. -/
theorem reflectedDivided_logMean_eq_physical (α C D x y s : ℝ)
    {u v : ℂ} (hC : 0 < C) (hD : |D| ≤ C) (hx : |x| ≤ C+D)
    (hs : |s| < 1) (hsum : u+v = (x : ℂ)) (hp : u*v = ((C*D : ℝ) : ℂ))
    (E : ℂ) (n : ℕ) :
    jacobiCocycleLogMean (reflectedDividedCocycle α C D x y s u v E)
      (longitudinalRotation α 1) n =
    jacobiCocycleLogMean
      (dividedJacobiCocycle
        (fun φ => diagonalBond α (restoringHops C D x y s) φ 0)
        (fun φ => eastwardSiteEnergy α (restoringHops C D x y s) φ 0)
        (longitudinalRotation α 1) E) (longitudinalRotation α 1) n := by
  let b (φ : 𝕋) := diagonalBond α (restoringHops C D x y s) φ 0
  let br := reflectedCircleBond α C s u v
  have hb (φ : 𝕋) : b φ ≠ 0 := by
    have he := reflectedCircleBond_norm_eq_physical α C D x y s hC.ne' hsum hp φ
    apply norm_pos_iff.mp
    change 0 < ‖diagonalBond α (restoringHops C D x y s) φ 0‖
    rw [← he]
    exact (mul_pos hC (sq_pos_of_pos (sub_pos.mpr hs))).trans_le
      (reflectedCircleBond_norm_lower α C D x s hC hD hx hs hsum hp φ)
  unfold jacobiCocycleLogMean reflectedDividedCocycle
  apply integral_congr_ae
  filter_upwards with φ
  congr 1
  exact dividedProduct_norm_eq_of_bond_norm b br _ _ E hb
    (reflectedCircleBond_norm_eq_physical α C D x y s hC.ne' hsum hp) n φ

/-- The ordinary reflected transfer growth converges to the original
physical divided scalar Lyapunov exponent used in Thouless. -/
theorem reflectedDivided_growth_eq_physical (α C D x y s : ℝ)
    {u v : ℂ} (hC : 0 < C) (hD : |D| ≤ C) (hx : |x| ≤ C+D)
    (hs : |s| < 1) (hsum : u+v = (x : ℂ)) (hp : u*v = ((C*D : ℝ) : ℂ)) (E : ℂ) :
    Tendsto (fun n : ℕ => jacobiCocycleLogMean (reflectedDividedCocycle α C D x y s u v E)
      (longitudinalRotation α 1) n / (n : ℝ)) atTop
      (𝓝 (physicalDividedLyapunov α C D x y s E)) := by
  let t := restoringHops C D x y s
  let b (φ : 𝕋) := diagonalBond α t φ 0
  let V (φ : 𝕋) := eastwardSiteEnergy α t φ 0
  have hb : ∀ᵐ φ ∂μ₀, b φ ≠ 0 := by
    filter_upwards [restoringCircleBond_ae_ne_zero hC D x s α] with φ hφ
    change diagonalBond α t φ 0 ≠ 0
    rw [← norm_ne_zero_iff, restoringDiagonalBond_norm]
    exact norm_ne_zero_iff.mpr hφ
  have hlog : Integrable (fun φ => Real.log ‖b φ‖) μ₀ := by
    change Integrable (fun φ : 𝕋 =>
      Real.log ‖diagonalBond α (restoringHops C D x y s) φ 0‖) μ₀
    simp_rw [restoringDiagonalBond_norm]
    exact restoringCircleBond_log_integrable C D x s α
  have hc : Continuous b := by
    change Continuous (fun φ : 𝕋 => diagonalBond α t φ 0)
    unfold diagonalBond eastwardWeight
    exact (continuous_const.add (((fourier 1).continuous.const_mul _).const_mul _)).add
      (((fourier 2).continuous.const_mul _).const_mul _)
  have hV : Continuous V := eastwardSite_continuous_phase α t 0
  simp_rw [reflectedDivided_logMean_eq_physical α C D x y s hC hD hx hs hsum hp E]
  exact dividedScalarLyapunov_growth b V (longitudinalRotation α 1) E hc hV hb hlog

theorem reflectedCircleBond_continuous (α C s : ℝ) (u v : ℂ) :
    Continuous (reflectedCircleBond α C s u v) := by
  unfold reflectedCircleBond reflectedBond
  fun_prop

/-- The finite reflected log norms are integrable for applying the
changing-basis response estimate to their growth. -/
theorem reflectedDivided_log_integrable (α C D x y s : ℝ)
    {u v : ℂ} (hC : 0 < C) (hD : |D| ≤ C) (hx : |x| ≤ C+D)
    (hs : |s| < 1) (hsum : u+v = (x : ℂ)) (hp : u*v = ((C*D : ℝ) : ℂ))
    (E : ℂ) (n : ℕ) :
    Integrable (fun φ => Real.log ‖jacobiCocycleProduct (reflectedDividedCocycle α C D x y s u v E)
      (longitudinalRotation α 1) n φ‖) μ₀ := by
  let br := reflectedCircleBond α C s u v
  let V (φ : 𝕋) := eastwardSiteEnergy α (restoringHops C D x y s) φ 0
  have hb : ∀ᵐ φ ∂μ₀, br φ ≠ 0 := Eventually.of_forall fun φ =>
    norm_pos_iff.mp ((mul_pos hC (sq_pos_of_pos (sub_pos.mpr hs))).trans_le
      (reflectedCircleBond_norm_lower α C D x s hC hD hx hs hsum hp φ))
  have hi : Integrable (fun φ => Real.log ‖br φ‖) μ₀ := by
    simp_rw [br, reflectedCircleBond_norm_eq_physical α C D x y s hC.ne' hsum hp]
    simp_rw [restoringDiagonalBond_norm]
    exact restoringCircleBond_log_integrable C D x s α
  exact (dividedScalarProduct_log_integrable br V (longitudinalRotation α 1) E
    (reflectedCircleBond_continuous α C s u v) (eastwardSite_continuous_phase α _ 0) hb hi n).1

end ExtendedHarper
