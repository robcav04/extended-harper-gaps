import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import ExtendedHarper.WeakGapFilling
import ExtendedHarper.CrossingQuadraticGraph
import ExtendedHarper.EffectivePair
import ExtendedHarper.AmplitudeParity
import ExtendedHarper.WeakEdgesLocal
import ExtendedHarper.TransferHilbertEnergy
import ExtendedHarper.GuardLeakage
import ExtendedHarper.FinitePath
import ExtendedHarper.FiniteMinMax
import ExtendedHarper.VacancyMode
import ExtendedHarper.SignTransport

/-! The uniform complex response on the centring graph of the weak gap, combined with
the spectral opening and the gauge identification of the rephased row. -/

noncomputable section
namespace ExtendedHarper
open Filter MeasureTheory Set
open scoped Topology InnerProductSpace

local notation "𝕋" => AddCircle PhasePeriod
local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)

def responseVelocity (α C : ℝ) (n m : ℤ) : ℝ :=
  2*C*|Real.sin (harmonicMomentum (Real.pi*α) (1-n) m.natAbs 0)|

def responseSquareRoot (X : ℂ) : ℂ := (1-X^2)^((1 : ℂ)/2)

def responseTube : Set ℂ := {X | |X.re| ≤ 3/4 ∧ |X.im| ≤ 1/4}

/-- The uniform diagonal Green estimate of Proposition A.2 for the rephased row, over
all phases and a fixed tube of complex energies. The signed coefficient is the forward
cofactor. Proved in `uniformDiagonalResponse_checked`. -/
def UniformDiagonalResponse : Prop :=
  ∀ (α : ℝ), Irrational α → ∀ (n m : ℤ), 0 < m.natAbs →
    ∀ (C D x y : ℝ), 0 < C → |D| ≤ C → |x| ≤ C+D → |y| ≤ C+D →
    ∀ (u v : ℂ), u+v = (x : ℂ) → u*v = ((C*D : ℝ) : ℂ) →
    let h := m.natAbs
    let R := 1-n
    let N := (n : ℝ)+(m : ℝ)*α
    let A := leadingAmplitude α n m C D x y
    let vel := responseVelocity α C n m
    0 < N → N < 1 → A ≠ 0 →
    ∀ e t : ℝ → ℝ,
      e 0 = rowFreeEnergy (Real.pi*α) R h C 0 → t 0 = 0 →
      AnalyticAt ℝ e 0 → AnalyticAt ℝ t 0 →
      (∀ᶠ s in 𝓝 0,
        let B := effectivePair α C y s (t s) R h u v (e s)
        B 0 0 = (e s : ℂ) ∧ B 1 1 = (e s : ℂ)) →
      ∃ K ≥ (0 : ℝ), ∀ᶠ s in 𝓝[>] (0 : ℝ),
        ∀ X ∈ responseTube, ∀ φ : ℝ,
          let z := (e s : ℂ)+((|A| * s^h : ℝ) : ℂ)*X
          let J := reflectedRow α C D x y s φ u v
          ‖resolvent J z rowOrigin 0 -
            (-(X+((A/|A| : ℝ) : ℂ)*(Real.cos ((m : ℝ)*φ) : ℂ)) /
                ((vel : ℂ)*responseSquareRoot X))‖ ≤ K*s

theorem responseVelocity_pos (α C : ℝ) (hα : Irrational α) (hC : 0 < C)
    (n m : ℤ) (hh : 0 < m.natAbs) : 0 < responseVelocity α C n m := by
  unfold responseVelocity
  exact mul_pos (mul_pos (by norm_num) hC) (abs_pos.mpr
    (resonanceSin_ne_zero α hα (1-n) m.natAbs hh))

private def responseLandauTransform (α : ℝ) (v : Plane) : Plane :=
  landauGauge (-α) (useDiagonalBasis v)

private theorem responseLandauTransform_apply (α : ℝ) (v : Plane) (k : ℤ) :
    responseLandauTransform α v (0,k) = v (0,k) := by
  simp [responseLandauTransform, gaugeExponent, diagonalBasis, intMagneticPhase]

private theorem responseLandauTransform_intertwine (α : ℝ) (t : Hoppings) (v : Plane) :
    responseLandauTransform α (hamiltonian α t v) =
      diagonalLandauHamiltonian α t (responseLandauTransform α v) := by
  have hi : landauGauge α * landauGauge (-α) = 1 := by
    simpa only [neg_neg] using landauGauge_inverse (-α)
  have hj := congrArg (fun A : PlaneOperator => landauGauge (-α) * A * landauGauge (-α))
    (landauGauge_intertwines_diagonal α t)
  simp only [mul_assoc, ← mul_assoc (landauGauge (-α)) (landauGauge α), landauGauge_inverse,
    hi, one_mul, mul_one] at hj
  unfold responseLandauTransform
  rw [diagonalBasis_intertwines]
  exact DFunLike.congr_fun hj.symm (useDiagonalBasis v)

private theorem response_resolvent_column_fourier_ae (α : ℝ) (hα : Irrational α)
    (t : Hoppings) {E : ℂ} (hE : E ∉ spectrum ℂ (hamiltonian α t)) :
    let v := resolvent (hamiltonian α t) E origin
    ∀ᵐ φ ∂μ₀, ∀ j, transverseFourier (responseLandauTransform α v) j φ =
      resolvent (diagonalJacobiOperator α t φ) E rowOrigin j := by
  intro v
  let w := responseLandauTransform α v
  have hv := (planeGapEquiv (hamiltonian α t) E hE).apply_symm_apply origin
  rw [planeGapEquiv_symm_apply, planeGapEquiv_apply] at hv
  change E • v - hamiltonian α t v = origin at hv
  have hw : E • w - diagonalLandauHamiltonian α t w = origin := by
    have h := congrArg (responseLandauTransform α) hv
    change responseLandauTransform α (E • v - hamiltonian α t v) =
      responseLandauTransform α origin at h
    have hh : responseLandauTransform α (E • v - hamiltonian α t v) =
      E • w - responseLandauTransform α (hamiltonian α t v) := by
      unfold w responseLandauTransform
      rw [map_sub, map_sub, map_smul, map_smul]
    rw [hh, responseLandauTransform_intertwine] at h
    simpa only [w, responseLandauTransform, diagonalBasis_origin, landauGauge_origin] using h
  have hh (j : ℤ) :
      E • transverseFourier w j - transverseFourier (diagonalLandauHamiltonian α t w) j =
      transverseFourier origin j := by
    have h := congrArg (fun x : Plane => transverseFourier x j) hw
    simpa only [map_sub, map_smul, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply] using h
  have hhAE : ∀ᵐ φ ∂μ₀, ∀ j : ℤ,
      E * transverseFourier w j φ - transverseFourier (diagonalLandauHamiltonian α t w) j φ =
      transverseFourier origin j φ := by
    apply ae_all_iff.mpr
    intro j
    filter_upwards [Lp.coeFn_sub (E • transverseFourier w j)
        (transverseFourier (diagonalLandauHamiltonian α t w) j),
      Lp.coeFn_smul E (transverseFourier w j)] with φ h₁ h₂
    rw [hh j] at h₁
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h₁ h₂
    rw [h₂] at h₁
    exact h₁.symm
  have hsource : ∀ᵐ φ ∂μ₀, ∀ j : ℤ, transverseFourier origin j φ = rowOrigin j := by
    apply ae_all_iff.mpr
    intro j
    rw [transverseFourier_origin]
    by_cases hj : j = 0
    · subst j
      rw [lp.single_apply_self]
      filter_upwards [@coeFn_fourierLp PhasePeriod phasePeriod_pos 2 _ 0] with φ hφ
      rw [hφ, fourier_zero]
      simp [rowOrigin]
    · rw [lp.single_apply_ne _ _ _ hj]
      filter_upwards [Lp.coeFn_zero (E := ℂ) (p := 2) (μ := μ₀)] with φ hφ
      simp [rowOrigin, hj]
  filter_upwards [fourierRows_ae_mem (transverseFourier w),
    diagonal_transverseActsBy α t w, hhAE, hsource] with φ hm ht hhφ hs
  let z : Row := ⟨fun j => transverseFourier w j φ, hm⟩
  let J := diagonalJacobiOperator α t φ
  have hJ : E ∉ spectrum ℂ J := by
    rw [show J = diagonalJacobiOperator α t φ from rfl, diagonalJacobi_spectrum_eq_plane α hα]
    exact hE
  have hz : ((algebraMap ℂ RowOperator E - J) : RowOperator) z = rowOrigin := by
    ext j
    change E * transverseFourier w j φ - J z j = rowOrigin j
    rw [← ht z (fun _ => rfl) j, hhφ j, hs j]
  let U := (spectrum.notMem_iff.mp hJ).unit
  have hU : (U : RowOperator) = algebraMap ℂ RowOperator E - J := IsUnit.unit_spec _
  have hz' : z = resolvent J E rowOrigin := by
    rw [spectrum.resolvent_eq (spectrum.notMem_iff.mp hJ)]
    change z = (↑U⁻¹ : RowOperator) rowOrigin
    rw [← hz, ← hU]
    change z = ((↑U⁻¹ : RowOperator) * ↑U) z
    rw [Units.inv_mul]
    rfl
  intro j
  exact congrArg (fun q : Row => q j) hz'

/-- The axis site (0,k) corresponds to the Fourier coefficient at -k. -/
theorem response_plane_column_eq_southeast_green_fourierCoeff (α : ℝ) (hα : Irrational α)
    (t : Hoppings) {E : ℂ} (hE : E ∉ spectrum ℂ (hamiltonian α t)) (k : ℤ) :
    resolvent (hamiltonian α t) E origin (0,k) =
      fourierCoeff (T := PhasePeriod)
        (fun φ : 𝕋 => resolvent (diagonalJacobiOperator α t φ) E rowOrigin 0) (-k) := by
  let v := resolvent (hamiltonian α t) E origin
  let w := responseLandauTransform α v
  change v (0,k) = _
  rw [← responseLandauTransform_apply α v k]
  change w (0,k) = _
  have hcol : ⇑(transverseFourier w 0) =ᵐ[μ₀]
      fun φ => resolvent (diagonalJacobiOperator α t φ) E rowOrigin 0 := by
    filter_upwards [response_resolvent_column_fourier_ae α hα t hE] with φ hφ
    exact hφ 0
  rw [← fourierCoeff_congr_ae hcol, ← fourierBasis_repr]
  calc
    _ = inner ℂ (siteVector (0,k)) w := by simp [siteVector, lp.inner_single_left]
    _ = inner ℂ (transverseFourier (siteVector (0,k))) (transverseFourier w) :=
      (transverseFourier.inner_map_map _ _).symm
    _ = _ := by
      rw [transverseFourier_siteVector, lp.inner_single_left, HilbertBasis.repr_apply_apply,
        coe_fourierBasis]

/-- The complex plane diagonal Green value is the phase mean of the
diagonal-row Green values throughout the resolvent set. -/
theorem planeGreen_complex_phase_mean (α : ℝ) (hα : Irrational α) (b : Hoppings)
    {z : ℂ} (hz : z ∉ spectrum ℂ (hamiltonian α b)) :
    originTrace (resolvent (hamiltonian α b) z) =
      ∫ φ : 𝕋, resolvent (diagonalJacobiOperator α b φ) z rowOrigin 0 ∂μ₀ := by
  have h := response_plane_column_eq_southeast_green_fourierCoeff α hα b hz 0
  simpa only [originTrace_apply,neg_zero,fourierCoeff,fourier_zero,map_one,one_smul] using h

private theorem response_fourier_re (m : ℤ) (φ : ℝ) :
    (fourier m (φ : 𝕋)).re = Real.cos ((m : ℝ)*φ) := by
  have h : fourier m (φ : 𝕋) = Reflection.phase ((m : ℝ)*φ) := by
    rw [fourier_coe_apply, Reflection.phase]
    congr 1
    unfold PhasePeriod
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  rw [h, Reflection.phase, Complex.exp_ofReal_mul_I_re]

/-- Transfer an all-phase error of the reflected row to the averaged
complex plane response. The oscillatory coefficient cancels exactly. -/
theorem response_plane_average_error (α C D x y s : ℝ) (hα : Irrational α)
    (hC : C ≠ 0) (u v : ℂ) (huv : u+v = (x : ℂ)) (hp : u*v = ((C*D : ℝ) : ℂ))
    (z X ε : ℂ) (m : ℤ) (hm : m ≠ 0) (vel M : ℝ)
    (hz : z ∉ spectrum ℂ (hamiltonian α (restoringHops C D x y s)))
    (hresponse : ∀ φ : ℝ,
      ‖resolvent (reflectedRow α C D x y s φ u v) z rowOrigin 0 -
        (-(X+ε*(Real.cos ((m : ℝ)*φ) : ℂ))/((vel : ℂ)*responseSquareRoot X))‖ ≤ M) :
    ‖originTrace (resolvent (hamiltonian α (restoringHops C D x y s)) z) -
      (-X/((vel : ℂ)*responseSquareRoot X))‖ ≤ M := by
  let b := restoringHops C D x y s
  let J (φ : 𝕋) := diagonalJacobiOperator α b φ
  let G (φ : 𝕋) := resolvent (J φ) z rowOrigin 0
  have hJ (φ : 𝕋) : z ∉ spectrum ℂ (J φ) := by
    change z ∉ spectrum ℂ (diagonalJacobiOperator α b φ)
    rw [diagonalJacobi_spectrum_eq_plane α hα]
    exact hz
  have hRc : Continuous (fun φ => resolvent (J φ) z) := by
    apply continuous_iff_continuousAt.mpr
    intro φ
    let A : 𝕋 → RowOperator := fun ψ => algebraMap ℂ RowOperator z - J ψ
    have hc : Continuous A := continuous_const.sub (diagonalJacobiOperator_continuous α b)
    have hh : IsUnit (A φ) := spectrum.notMem_iff.mp (hJ φ)
    have hr : ContinuousAt Ring.inverse (A φ) := hh.unit_spec ▸ NormedRing.inverse_continuousAt hh.unit
    exact hr.comp hc.continuousAt
  have hGc : Continuous G :=
    (lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 0).continuous.comp (hRc.clm_apply continuous_const)
  have hGi : Integrable G μ₀ := hGc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let Z := (vel : ℂ)*responseSquareRoot X
  have hb (φ : 𝕋) : ‖G φ - (-X/Z + (-ε/Z)*((fourier m φ).re : ℂ))‖ ≤ M := by
    obtain ⟨ψ,rfl⟩ := QuotientAddGroup.mk_surjective φ
    have he := reflectedRow_spectrum_and_green α C D x y s ψ hC huv hp
    have hj : z ∉ spectrum ℂ (reflectedRow α C D x y s ψ u v) := by
      rw [he.1]
      exact hJ (ψ : 𝕋)
    have hg : G (ψ : 𝕋) = resolvent (reflectedRow α C D x y s ψ u v) z rowOrigin 0 :=
      (he.2 z hj 0).symm
    rw [hg,response_fourier_re]
    have hh : -X/Z+(-ε/Z)*(Real.cos ((m : ℝ)*ψ) : ℂ) =
        -(X+ε*(Real.cos ((m : ℝ)*ψ) : ℂ))/Z := by ring
    rw [hh]
    exact hresponse ψ
  have h := weakVacancy_average_error hm hGi (-X/Z) (-ε/Z) M hb
  rw [planeGreen_complex_phase_mean α hα b hz]
  exact h

private theorem responseSquareRoot_real (x : ℝ) (hx : 0 ≤ 1-x^2) :
    responseSquareRoot (x : ℂ) = (Real.sqrt (1-x^2) : ℂ) := by
  unfold responseSquareRoot
  rw [show 1-(x : ℂ)^2 = ((1-x^2 : ℝ) : ℂ) by push_cast; rfl,
    show (1 : ℂ)/2 = ((1/2 : ℝ) : ℂ) by norm_num,
    ← Complex.ofReal_cpow hx, Real.sqrt_eq_rpow]

private theorem responseSquareRoot_slit {X : ℂ} (hX : X ∈ responseTube) :
    1-X^2 ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff.mpr
  left
  have hx : X.re^2 ≤ (3/4 : ℝ)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg X.re) hX.1 2
  rw [pow_two,Complex.sub_re,Complex.one_re,Complex.mul_re]
  nlinarith [sq_nonneg X.im]

private theorem responseSquareRoot_diff {X : ℂ} (hX : X ∈ responseTube) :
    DifferentiableAt ℂ responseSquareRoot X :=
  ((differentiableAt_const (1 : ℂ) : DifferentiableAt ℂ (fun _ : ℂ => (1 : ℂ)) X).sub
    ((differentiableAt_id (x := X)).pow 2)).cpow_const
    (responseSquareRoot_slit hX)

private theorem responseSquareRoot_ne_zero {X : ℂ} (hX : X ∈ responseTube) :
    responseSquareRoot X ≠ 0 := by
  unfold responseSquareRoot
  have hc : (1 : ℂ)/2 ≠ 0 := by norm_num
  rw [Complex.cpow_ne_zero_iff_of_exponent_ne_zero hc]
  exact fun h => Complex.zero_notMem_slitPlane (h ▸ responseSquareRoot_slit hX)

private theorem response_closedBall_subset_tube {x : ℝ} (hx : |x| ≤ 1/2) :
    Metric.closedBall (x : ℂ) (1/4) ⊆ responseTube := by
  intro X hX
  have hn : ‖X-(x : ℂ)‖ ≤ 1/4 := by simpa only [Metric.mem_closedBall,dist_eq_norm] using hX
  have hr := (Complex.abs_re_le_norm (X-(x : ℂ))).trans hn
  have hi := (Complex.abs_im_le_norm (X-(x : ℂ))).trans hn
  rw [Complex.sub_re,Complex.ofReal_re] at hr
  rw [Complex.sub_im,Complex.ofReal_im,sub_zero] at hi
  have hs := (abs_sub_abs_le_abs_sub X.re x).trans hr
  exact ⟨by linarith,hi⟩

private theorem response_tube_plane_resolvent (H : PlaneOperator) (hH : IsSelfAdjoint H)
    (l r e μ : ℝ) (hg : BoundedGap H l r) (hμ : 0 < μ)
    (hL : l < e-(3/4)*μ) (hR : e+(3/4)*μ < r)
    (X : ℂ) (hX : X ∈ responseTube) :
    (e : ℂ)+(μ : ℂ)*X ∉ spectrum ℂ H := by
  intro hs
  rw [← hH.spectrumRestricts.algebraMap_image] at hs
  obtain ⟨z,hz,hz'⟩ := hs
  have he : z = e+μ*X.re := by
    have hh := congrArg Complex.re hz'
    change (z : ℂ).re = ((e : ℂ)+(μ : ℂ)*X).re at hh
    simpa only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using hh
  have hl : l < z := by
    rw [he]
    linarith [mul_le_mul_of_nonneg_left (abs_le.mp hX.1).1 hμ.le]
  have hr : z < r := by
    rw [he]
    linarith [mul_le_mul_of_nonneg_left (abs_le.mp hX.1).2 hμ.le]
  apply hg.2.2.2 z hl hr
  rw [realSpectrum_eq_real_algebraSpectrum H hH]
  exact hz

private theorem response_profile_derivative_center_error {x v M : ℝ}
    (hv : 0 < v) (hM : 0 ≤ M) (hx : |x| ≤ 1/2) (hxM : |x| ≤ v*M) :
    |(-1 / (v * Real.sqrt (1-x^2)^3)) + v⁻¹| ≤ 24*M := by
  let Y := Real.sqrt (1-x^2)
  have hx₂ : x^2 ≤ (1/2 : ℝ)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hX : 0 ≤ 1-x^2 := by linarith
  have hY₂ : Y^2 = 1-x^2 := Real.sq_sqrt hX
  have hY : 0 ≤ Y := Real.sqrt_nonneg _
  have hYlo : (1/2 : ℝ) ≤ Y := (sq_le_sq₀ (by norm_num) hY).mp (by rw [hY₂]; linarith)
  have hYhi : Y ≤ 1 := (sq_le_sq₀ hY zero_le_one).mp (by rw [hY₂]; nlinarith)
  have hYp : 0 < Y := by linarith
  have hcube : (1/2 : ℝ)^3 ≤ Y^3 ∧ Y^3 ≤ 1 := by
    exact ⟨pow_le_pow_left₀ (by norm_num) hYlo 3, by
      simpa only [one_pow] using pow_le_pow_left₀ hY hYhi 3⟩
  have hpow : 1-Y ≤ x^2 := by
    have hh := mul_nonneg (sub_nonneg.mpr hYhi) hY
    nlinarith
  have hs : 1+Y+Y^2 ≤ 3 := by nlinarith [mul_le_mul_of_nonneg_right hYhi hY]
  have hx' : x^2 ≤ |x| := by
    rw [← sq_abs]
    nlinarith [mul_nonneg (abs_nonneg x) (show 0 ≤ 1-|x| by linarith)]
  have hnum : 1-Y^3 ≤ 3*(v*M) := by
    calc
      _ = (1-Y)*(1+Y+Y^2) := by ring
      _ ≤ x^2*3 := mul_le_mul hpow hs (by positivity) (by positivity)
      _ ≤ _ := by linarith
  have hden : 0 < v*Y^3 := by positivity
  change |(-1 / (v*Y^3))+v⁻¹| ≤ _
  have hEq : (-1 / (v*Y^3))+v⁻¹ = (Y^3-1)/(v*Y^3) := by
    field_simp
    ring
  rw [hEq,abs_div,abs_of_pos hden, abs_of_nonpos (sub_nonpos.mpr hcube.2)]
  apply (div_le_iff₀ hden).mpr
  have hh := mul_le_mul_of_nonneg_left hcube.1 (show 0 ≤ (24*M)*v by positivity)
  nlinarith only [hnum,hh]

/-- Once the complex plane profile is averaged, the stationary vacancy is
unique in the whole gap and its resolvent column has the predicted leading
norm. A fixed X-disk of radius 1/4 supplies the derivative bound. -/
theorem response_vacancy_of_average
    (H : PlaneOperator) (hH : IsSelfAdjoint H) (l r e μ v M : ℝ)
    (hgap : BoundedGap H l r) (hμ : 0 < μ) (hv : 0 < v) (hM : 0 ≤ M)
    (hL : l < e-(3/4)*μ) (hR : e+(3/4)*μ < r)
    (hsmall : M < (1/2)/v)
    (haverage : ∀ X ∈ responseTube,
      ‖originTrace (resolvent H ((e : ℂ)+(μ : ℂ)*X)) -
        (-X/((v : ℂ)*responseSquareRoot X))‖ ≤ M) :
    ∃ X ∈ Icc (-(1/2 : ℝ)) (1/2),
      let E := e+μ*X
      E ∈ Ioo l r ∧ |X| ≤ v*M ∧ planeRealGreen H E = 0 ∧
        (∃ w, PlaneVacancyMode H (E : ℂ) w) ∧
        (∀ E' ∈ Ioo l r, planeRealGreen H E' = 0 → E' = E) ∧
        |v*μ*‖resolvent H (E : ℂ) origin‖^2-1| ≤ 28*v*M := by
  let F (z : ℂ) := originTrace (resolvent H ((e : ℂ)+(μ : ℂ)*z)) +
    z/((v : ℂ)*responseSquareRoot z)
  let G (x : ℝ) := planeRealGreen H (e+μ*x)
  have hrealgap (E : ℝ) (hE : E ∈ Ioo l r) : (E : ℂ) ∉ spectrum ℂ H :=
    hgap.2.2.2 E hE.1 hE.2
  have htube (x : ℝ) (hx : x ∈ Icc (-(1/2 : ℝ)) (1/2)) :
      (x : ℂ) ∈ responseTube := by
    have ha := abs_le.mpr hx
    simp only [responseTube,mem_ofPred_eq,Complex.ofReal_re,Complex.ofReal_im,abs_zero]
    exact ⟨by linarith,by norm_num⟩
  have hscale (x : ℝ) (hx : x ∈ Icc (-(1/2 : ℝ)) (1/2)) : e+μ*x ∈ Ioo l r := by
    refine ⟨?_,?_⟩
    · linarith [mul_le_mul_of_nonneg_left hx.1 hμ.le]
    · linarith [mul_le_mul_of_nonneg_left hx.2 hμ.le]
  have hc : ContinuousOn G (Icc (-(1/2 : ℝ)) (1/2)) :=
    fun x hx => (weakVacancy_scaled_green_derivative hH e μ x
      (hrealgap (e+μ*x) (hscale x hx))).continuousAt.continuousWithinAt
  have ha : StrictAntiOn G (Icc (-(1/2 : ℝ)) (1/2)) := by
    intro x hx y hy hxy
    exact planeRealGreen_strictAntiOn_gap hH hrealgap (hscale x hx) (hscale y hy)
      (by linarith [mul_lt_mul_of_pos_left hxy hμ])
  have hF (z : ℂ) (hz : z ∈ responseTube) : ‖F z‖ ≤ M := by
    simpa only [F,neg_div,sub_neg_eq_add] using haverage z hz
  have hF_real (x : ℝ) (hx : 0 ≤ 1-x^2) :
      (F x).re = G x + x/(v*Real.sqrt (1-x^2)) := by
    unfold F G planeRealGreen
    rw [responseSquareRoot_real x hx, ← Complex.ofReal_mul μ x, ← Complex.ofReal_add e,
      ← Complex.ofReal_mul v, ← Complex.ofReal_div, Complex.add_re, Complex.ofReal_re]
  have hG (x : ℝ) (hx : x ∈ Icc (-(1/2 : ℝ)) (1/2)) :
      |G x + x/(v*Real.sqrt (1-x^2))| ≤ M := by
    have hX : x^2 ≤ (1/2 : ℝ)^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr hx) 2
    rw [← hF_real x (by linarith)]
    exact (Complex.abs_re_le_norm _).trans (hF x (htube x hx))
  obtain ⟨X,⟨hX,hzero,hXM⟩,_⟩ := weakVacancy_zero_of_averaged_profile hv hsmall hc ha hG
  have hXB := response_closedBall_subset_tube (abs_le.mpr hX)
  have hFd : DifferentiableOn ℂ F (Metric.closedBall (X : ℂ) (1/4)) := by
    intro z hz
    have hzt := hXB hz
    have hres := response_tube_plane_resolvent H hH l r e μ hgap hμ hL hR z hzt
    have hd := spectrum.hasDerivAt_resolvent_const_left (spectrum.notMem_iff.mp hres)
    have he : DifferentiableAt ℂ (fun q : ℂ => (e : ℂ)+(μ : ℂ)*q) z :=
      (differentiableAt_const (e : ℂ) : DifferentiableAt ℂ (fun _ : ℂ => (e : ℂ)) z).add
        (differentiableAt_id.const_mul (μ : ℂ))
    have hdi : DifferentiableAt ℂ (fun y : ℂ => originTrace (resolvent H y))
        ((e : ℂ)+(μ : ℂ)*z) := originTrace.differentiableAt.comp _ hd.differentiableAt
    apply DifferentiableAt.differentiableWithinAt
    exact (hdi.comp z he).add (differentiableAt_id.div
      ((responseSquareRoot_diff hzt).const_mul (v : ℂ))
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr hv.ne') (responseSquareRoot_ne_zero hzt)))
  obtain ⟨d,hd,hdb⟩ := weakVacancy_real_derivative_error (x := X) (by norm_num : (0 : ℝ)<1/4)
    hFd (fun z hz => hF z (hXB (Metric.sphere_subset_closedBall hz)))
  have hX₂ : X^2 ≤ (1/2 : ℝ)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr hX) 2
  have hpos : 0 < 1-X^2 := by linarith
  have hD : HasDerivAt G (d + (-1 / (v*Real.sqrt (1-X^2)^3))) X := by
    apply (hd.add (weakVacancy_profile_derivative hpos hv)).congr_of_eventuallyEq
    have hc : ContinuousAt (fun x : ℝ => 1-x^2) X :=
      (continuous_const.sub (continuous_id.pow 2)).continuousAt
    have hN : ∀ᶠ x : ℝ in 𝓝 X, 0 ≤ 1-x^2 := hc.tendsto.eventually (eventually_ge_nhds hpos)
    filter_upwards [hN] with x hx
    change G x = (F (x : ℂ)).re + -(x : ℝ)/(v*Real.sqrt (1-x^2))
    rw [hF_real x hx]
    ring
  have hB : |d + (-1/(v*Real.sqrt (1-X^2)^3)) + v⁻¹| ≤ 28*M := by
    rw [add_assoc]
    exact (abs_add_le _ _).trans (by
      have h := response_profile_derivative_center_error hv hM (abs_le.mpr hX) hXM
      linarith)
  refine ⟨X,hX,hscale X hX,hXM,hzero,
    (planeVacancy_iff_realGreen_zero hH (hrealgap _ (hscale X hX))).mpr hzero,?_ ,?_⟩
  · intro E' hE' hE'zero
    exact (planeRealGreen_strictAntiOn_gap hH hrealgap).injOn hE' (hscale X hX)
      (hE'zero.trans hzero.symm)
  · have hh := weakVacancy_norm_sq_of_scaled_derivative hH e μ X v _ (28*M) hv
      (hrealgap _ (hscale X hX)) hD hB
    exact hh.trans_eq (by ring)

/-- The unique Green zero is the maximum of the logarithmic
potential on the interior of the physical gap. -/
theorem response_gap_max_of_green_zero (H : PlaneOperator) (hH : IsSelfAdjoint H)
    {l r E : ℝ} (hgap : BoundedGap H l r) (hE : E ∈ Ioo l r)
    (hzero : planeRealGreen H E = 0) :
    IsMaxOn (gapLogPotential H hH) (Ioo l r) E := by
  have hres (x : ℝ) (hx : x ∈ Ioo l r) : (x : ℂ) ∉ spectrum ℂ H :=
    hgap.2.2.2 x hx.1 hx.2
  have ha := planeRealGreen_strictAntiOn_gap hH hres
  have hL (x : ℝ) (hx : x ∈ Ioc l E) : x ∈ Ioo l r := ⟨hx.1,hx.2.trans_lt hE.2⟩
  have hR (x : ℝ) (hx : x ∈ Ico E r) : x ∈ Ioo l r := ⟨hE.1.trans_le hx.1,hx.2⟩
  have hmono : MonotoneOn (gapLogPotential H hH) (Ioc l E) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioc ..)
    · exact fun x hx => (gapLogPotential_hasDerivAt hH hres (hL x hx)).continuousAt.continuousWithinAt
    · intro x hx
      exact (gapLogPotential_hasDerivAt hH hres (hL x (interior_subset hx))).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ioc] at hx
      have hxx : x ∈ Ioo l r := ⟨hx.1,hx.2.trans hE.2⟩
      rw [(gapLogPotential_hasDerivAt hH hres hxx).deriv,← hzero]
      exact (ha hxx hE hx.2).le
  have hanti : AntitoneOn (gapLogPotential H hH) (Ico E r) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ico ..)
    · exact fun x hx => (gapLogPotential_hasDerivAt hH hres (hR x hx)).continuousAt.continuousWithinAt
    · intro x hx
      exact (gapLogPotential_hasDerivAt hH hres (hR x (interior_subset hx))).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ico] at hx
      have hxx : x ∈ Ioo l r := ⟨hE.1.trans hx.1,hx.2⟩
      rw [(gapLogPotential_hasDerivAt hH hres hxx).deriv,← hzero]
      exact (ha hE hxx hx.1).le
  intro x hx
  rcases le_total x E with h | h
  · exact hmono ⟨hx.1,h⟩ ⟨hE.1,le_rfl⟩ h
  · exact hanti ⟨le_rfl,hE.2⟩ ⟨h,hx.2⟩ h

end ExtendedHarper
