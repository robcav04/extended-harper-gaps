import ExtendedHarper.JMAvilaAssembly
import ExtendedHarper.ScalarThoulessIntegral
import ExtendedHarper.OriginalLatticeFloor

/-! The zero-exponent theorem of Jitomirskaya–Marx (their Theorem 1.1, zero part),
quoted in Theorem 4.1, Step 2: the canonical extended Harper row in either closed region
II or III has zero divided exponent at every spectral energy, bonds with zeros included.
For a coupling whose bond has no real zero, the real-phase formula (JM Theorem 5.1 at
`ε = 0`) and their Observation 5.1 give the value; a singular coupling is approached
inside the same region, using their joint continuity theorem. The bond-modulus identity
(2.2) and Jensen's formula give the mean logarithmic bond. -/

noncomputable section
namespace ExtendedHarper

open MeasureTheory Set Filter Topology
open scoped Matrix Matrix.Norms.L2Operator

local notation "𝕋" => AddCircle PhasePeriod
local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)

/-- The growth rate of the eastward transfer divided by its right bond. -/
def eastwardDividedLyapunov (α : ℝ) (t : Hoppings) (E : ℂ) : ℝ :=
  dividedScalarLyapunov (fun φ => eastwardBond α t φ 0)
    (fun φ => eastwardSiteEnergy α t φ 0) (longitudinalRotation α 1) E

/-- The real-phase scalar identity for the physical eastward row only
needs almost-everywhere nonzero bonds and integrability of their logarithm. -/
theorem eastwardDividedThouless_real (α : ℝ) (t : Hoppings) (E : ℝ)
    (hb : ∀ᵐ φ ∂μ₀, eastwardBond α t φ 0 ≠ 0)
    (hi : Integrable (fun φ => Real.log ‖eastwardBond α t φ 0‖) μ₀) :
    siteLogPotential (siteEnergyMeasure (hamiltonian α t) (hamiltonian_selfAdjoint α t)) E =
      ((eastwardDividedLyapunov α t (E : ℂ) +
        ∫ φ, Real.log ‖eastwardBond α t φ 0‖ ∂μ₀ : ℝ) : EReal) := by
  let b := fun φ : 𝕋 => eastwardBond α t φ 0
  let V := fun φ : 𝕋 => eastwardSiteEnergy α t φ 0
  let ω := longitudinalRotation α 1
  let ν := siteEnergyMeasure (hamiltonian α t) (hamiltonian_selfAdjoint α t)
  let m := ∫ φ, Real.log ‖b φ‖ ∂μ₀
  have hc : Continuous b := eastwardBond_continuous_phase α t 0
  have hv : Continuous V := eastwardSite_continuous_phase α t 0
  obtain ⟨B,hB⟩ := (isCompact_range hc.norm).bddAbove
  have hB₀ : 0 ≤ B := (norm_nonneg (b 0)).trans (hB ⟨0,rfl⟩)
  have hbound (φ : 𝕋) : ‖b φ‖ ≤ B := hB ⟨φ,rfl⟩
  have heq (n : ℕ) : siteLogPotentialOffReal ν (verticalEnergy E n) =
      dividedScalarLyapunov b V ω (verticalEnergy E n) + m := by
    let z := verticalEnergy E n
    have hz := verticalEnergy_im_ne_zero E n
    have hw := complexDirichletAverage_tendsto_physical α t b V
      (fun _ => rfl) (fun _ => rfl)
      (offRealKernel z) (offRealKernel_continuous hz)
    have hl := scalarThouless_offReal_limit b V ω hc hv hb hi hz hB₀ hbound
      (cocycle_log_norm_integrable_offReal_succ_succ b V hc hv ω hb hi hz hB₀ hbound)
      (fun k => dirichlet_log_entry_integrable_offReal b V hc hv ω z hz k hb hi) ν hw
    have hg := dividedScalarLyapunov_growth b V ω z hc hv hb hi
    have he := tendsto_nhds_unique hl hg
    change siteLogPotentialOffReal ν z - m = dividedScalarLyapunov b V ω z at he
    linarith
  have hL := (dividedScalarLyapunov_vertical_tendsto b V ω E hc hv hb hi).add_const m
  have hE := continuous_coe_real_ereal.continuousAt.tendsto.comp hL
  have hU := siteLogPotential_vertical_tendsto (E := E) ν (fluxSite_support t α)
  exact tendsto_nhds_unique hU (hE.congr (fun n => by simp only [Function.comp_apply, heq n]))

private theorem eastwardBond_same_diagonal_invariants (α : ℝ) (t u : Hoppings)
    (he : u.east = t.east) (hs : u.southeast+u.northeast = t.southeast+t.northeast)
    (hp : u.southeast*u.northeast = t.southeast*t.northeast)
    (φ : 𝕋) (j : ℤ) : ‖eastwardBond α t φ j‖ ^ 2 = ‖eastwardBond α u φ j‖ ^ 2 := by
  obtain ⟨θ,rfl⟩ := Quotient.mk_surjective φ
  rw [eastwardBond_at_angle, eastwardBond_at_angle]
  let x := θ+2*(j : ℝ)*Real.pi*α+Real.pi*α
  have hx : (x : ℂ) = (θ : ℂ)+2*(j : ℂ)*(Real.pi : ℂ)*(α : ℂ)+
      (Real.pi : ℂ)*(α : ℂ) := by dsimp [x]; push_cast; rfl
  have hpos : Complex.I*(x : ℂ) = (x : ℂ)*Complex.I := mul_comm _ _
  have hneg : -Complex.I*(x : ℂ) = ((-x : ℝ) : ℂ)*Complex.I := by push_cast; ring
  rw [← hx,hpos,hneg,squaredBond_formula,squaredBond_formula,he,hs]
  linear_combination (4*(Real.sin x)^2)*hp

theorem eastwardMatched_bond_data (α : ℝ) (t : Hoppings) (C D x : ℝ)
    (hC : 0 < C) (hD : |D| ≤ C) (hx : |x| ≤ C+D)
    (hmatch : ∀ φ : 𝕋, ‖eastwardBond α t φ 0‖ = ‖restoringCircleBond C D x 1 α φ‖) :
    (∀ᵐ φ ∂μ₀, eastwardBond α t φ 0 ≠ 0) ∧
      Integrable (fun φ => Real.log ‖eastwardBond α t φ 0‖) μ₀ ∧
      (∫ φ, Real.log ‖eastwardBond α t φ 0‖ ∂μ₀) = Real.log C := by
  have heq : (fun φ : 𝕋 => Real.log ‖eastwardBond α t φ 0‖) =
      (fun φ : 𝕋 => Real.log ‖restoringCircleBond C D x 1 α φ‖) :=
    funext fun φ => congrArg Real.log (hmatch φ)
  refine ⟨?_,heq.symm ▸ restoringCircleBond_log_integrable C D x 1 α,?_⟩
  · filter_upwards [restoringCircleBond_ae_ne_zero hC D x 1 α] with φ hφ
    exact norm_ne_zero_iff.mp ((hmatch φ).symm ▸ norm_ne_zero_iff.mpr hφ)
  · rw [heq]
    exact restoringCircleBond_log_mean α hC hD hx ⟨zero_le_one,le_rfl⟩

/-- The bond of a canonical coupling in the closed regions II or III has the
modulus of a restoring bond `C + x ζ + D ζ²` with `C = ρ(M; λ₁λ₃)` the larger
root radius at `M = max(λ₂, λ₁+λ₃) ≥ 1` (the bond-modulus identity (2.2)). This
computes JM's mean logarithmic bond by Jensen's formula. -/
theorem jmCanonical_bond_data (α : ℝ) (c : EHCouplings)
    (hc : c.regionII ∨ c.regionIII) :
    let t := jmCanonicalHops (c.leftDiagonal,c.axis,c.rightDiagonal)
    let x := min t.east (t.southeast+t.northeast)
    let C := restoringC t
    let D := restoringD t
    0 < C ∧ |D| ≤ C ∧ |x| ≤ C+D ∧ 1 ≤ magnitude t ∧
      ∀ φ : 𝕋, ‖eastwardBond α t φ 0‖ = ‖restoringCircleBond C D x 1 α φ‖ := by
  intro t x C D
  let s := t.southeast+t.northeast
  let u := restoringHops C D x 1 1
  have h₁ : t.north = 1 := rfl
  have ⟨ha,hs,hm⟩ : 0 ≤ t.east ∧ 0 ≤ s ∧ 1 ≤ max t.east s := by
    rcases hc with h | h
    · exact ⟨zero_le_one.trans h.1,by simpa [t,s,jmCanonicalHops,add_comm] using h.2.1,
        h.1.trans (le_max_left _ _)⟩
    · have hh : max 1 t.east ≤ s := by
        simpa [t,s,jmCanonicalHops,add_comm] using h.2
      exact ⟨h.1,zero_le_one.trans ((le_max_left _ _).trans hh),
        ((le_max_left _ _).trans hh).trans (le_max_right _ _)⟩
  have hM : magnitude t = max t.east s := by
    unfold magnitude
    change max |t.east| (max |t.north| |s|) = _
    rw [h₁,abs_one,abs_of_nonneg ha,abs_of_nonneg hs,← max_left_comm 1, max_eq_right hm]
  have hC : 0 < C := restoringC_pos t (Or.inr (Or.inl (by rw [h₁]; exact one_ne_zero)))
  have hD : |D| ≤ C := restoringC_ge_abs t
  have hsum : C+D = max t.east s := (restoringC_add_D t).trans hM
  have hx : |x| ≤ C+D := by
    rw [abs_of_nonneg (le_min ha hs),hsum]
    exact (min_le_left _ _).trans (le_max_left _ _)
  have hp : u.southeast*u.northeast = t.southeast*t.northeast := by
    simpa [u,restoringHops] using restoringC_mul_D t
  refine ⟨hC,hD,hx,hM ▸ hm,?_⟩
  have hu₁ : u.east = x := by simp [u,restoringHops]
  have hu₂ : u.southeast+u.northeast = max t.east s := by
    simpa [u,restoringHops] using hsum
  intro φ
  change ‖eastwardBond α t φ 0‖ = ‖eastwardBond α u φ 0‖
  by_cases hl : t.east ≤ s
  · have hea : u.east = t.east := hu₁.trans (min_eq_left hl)
    have hes : u.southeast+u.northeast = s := hu₂.trans (max_eq_right hl)
    simpa only [abs_norm] using
      (sq_eq_sq_iff_abs_eq_abs _ _).mp
        (eastwardBond_same_diagonal_invariants α t u hea hes hp φ 0)
  · have hl' := le_of_lt (lt_of_not_ge hl)
    have hea : u.east = s := hu₁.trans (min_eq_right hl')
    have hes : u.southeast+u.northeast = t.east := hu₂.trans (max_eq_left hl')
    simpa only [abs_norm] using
      (sq_eq_sq_iff_abs_eq_abs _ _).mp (eastwardBond_swap_norm_sq α t u hea hes hp φ 0)

/-- JM's Observation 5.1 in the closed regions II and III: the radius
`|1+√(1-4λ₁λ₃)|/2` of the asymptotic matrix is at most the larger root radius
`C = ρ(M; λ₁λ₃)` that gives the mean logarithmic bond, since `M ≥ 1`. -/
theorem jm_radius_le_restoringC (t : Hoppings) (hM : 1 ≤ magnitude t) :
    ‖((1+jmDiscriminantRoot t.northeast t.southeast)/2 : ℂ)‖ ≤ restoringC t := by
  have hd := restoring_discriminant_nonneg t
  have hM0 : 0 ≤ magnitude t := zero_le_one.trans hM
  have hroot : 0 ≤ Real.sqrt ((magnitude t)^2-4*t.southeast*t.northeast) := Real.sqrt_nonneg _
  have hC : magnitude t / 2 ≤ restoringC t := by
    unfold restoringC
    linarith
  unfold jmDiscriminantRoot
  dsimp only
  split_ifs with h
  · have hsq : Real.sqrt (1-4*t.northeast*t.southeast) ≤
        Real.sqrt ((magnitude t)^2-4*t.southeast*t.northeast) :=
      Real.sqrt_le_sqrt (by nlinarith)
    have he : ((1+(Real.sqrt (1-4*t.northeast*t.southeast) : ℂ))/2 : ℂ) =
        (((1+Real.sqrt (1-4*t.northeast*t.southeast))/2 : ℝ) : ℂ) := by push_cast; ring
    rw [he, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    unfold restoringC
    linarith
  · have hneg : 1-4*t.northeast*t.southeast < 0 := lt_of_not_ge h
    let w : ℂ := (1+Complex.I*(Real.sqrt (-(1-4*t.northeast*t.southeast)) : ℂ))/2
    have hw2 : ‖w‖^2 = t.northeast*t.southeast := by
      have hs := Real.sq_sqrt (show 0 ≤ -(1-4*t.northeast*t.southeast) by linarith)
      have hs' := Real.sq_sqrt (show (0 : ℝ) ≤ 4*t.northeast*t.southeast-1 by linarith)
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [w, Complex.div_re, Complex.div_im, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.one_re, Complex.one_im]
      norm_num
      nlinarith [hs, hs']
    have hle : ‖w‖ ≤ magnitude t / 2 := by
      apply (pow_le_pow_iff_left₀ (norm_nonneg w) (by positivity) (by decide : 2 ≠ 0)).1
      rw [hw2]
      nlinarith
    exact hle.trans hC

/-- The real-phase bond mean in JM's formula is the Haar mean of the
logarithmic modulus of the canonical bond. -/
theorem jmPairedRealBondMean_eq_haar (β : ℝ) (p : ℝ × ℝ × ℝ) (E : ℂ)
    (hre : ∀ r : ℝ, jmPairedBond p.1 p.2.1 p.2.2 β (r : ℂ) ≠ 0) :
    jmPairedRealBondMean p.1 p.2.1 p.2.2 β E =
      ∫ φ, Real.log ‖eastwardBond β (jmCanonicalHops p) φ 0‖ ∂μ₀ := by
  rw [jmPairedRealBondMean_eq_bond _ _ _ _ _ hre]
  rw [AddCircle.integral_haarAddCircle, ← AddCircle.intervalIntegral_preimage PhasePeriod 0,
    zero_add, intervalIntegral.integral_of_le phasePeriod_pos.out.le, horizontalPhaseMean,
    integral_Icc_eq_integral_Ioc]
  simp only [PhasePeriod, smul_eq_mul, Complex.ofReal_zero, zero_mul, add_zero]
  congr 1
  apply MeasureTheory.integral_congr_ae
  filter_upwards with r
  have h := jmCanonical_bond_at_angle β p r 0
  simp only [Int.cast_zero, mul_zero, zero_mul, add_zero] at h
  rw [h]

/-- The undivided exponent of JM's numerator is the undivided exponent of the
canonical eastward row whenever its bond has an integrable logarithm. -/
theorem jmShiftLyapunov_eq_unscaled (β : ℝ) (p : ℝ × ℝ × ℝ) (E : ℂ)
    (hb : ∀ᵐ φ ∂μ₀, eastwardBond β (jmCanonicalHops p) φ 0 ≠ 0)
    (hi : Integrable (fun φ => Real.log ‖eastwardBond β (jmCanonicalHops p) φ 0‖) μ₀) :
    jmShiftLyapunov p.1 p.2.1 p.2.2 β E 0 =
      unscaledScalarLyapunov (fun φ => eastwardBond β (jmCanonicalHops p) φ 0)
        (fun φ => eastwardSiteEnergy β (jmCanonicalHops p) φ 0)
        (longitudinalRotation β 1) E := by
  let t := jmCanonicalHops p
  let b := fun φ : 𝕋 => eastwardBond β t φ 0
  let V := fun φ : 𝕋 => eastwardSiteEnergy β t φ 0
  let ω := longitudinalRotation β 1
  have hb₀ (r : ℝ) : b (r : 𝕋) = jmPairedBond p.1 p.2.1 p.2.2 β (r : ℂ) := by
    simpa [b,t] using jmCanonical_bond_at_angle β p r 0
  have hc : Continuous b := eastwardBond_continuous_phase β t 0
  have hv : Continuous V := eastwardSite_continuous_phase β t 0
  unfold jmShiftLyapunov analyticShiftLyapunov
  have hzero : (0 : ℝ) ∈ Ioo (-1) 1 := by norm_num
  rw [dite_eq_left hzero]
  have hω : ((PhasePeriod*β : ℝ) : 𝕋) = ω := by
    simp [ω, longitudinalRotation, PhasePeriod]
  rw [hω]
  rw [← (unscaledScalarLyapunov_growth b V ω _ hc hv hb hi).limUnder_eq]
  congr 1
  funext n
  congr 1
  apply congrArg (fun A => jacobiCocycleLogMean A ω n)
  funext φ
  obtain ⟨u,rfl⟩ := QuotientAddGroup.mk_surjective φ
  rw [analyticShiftCircleTransfer_repr]
  simp only [Complex.ofReal_zero, zero_mul, add_zero]
  change jmTransfer p.1 p.2.1 p.2.2 β E ((u : ℂ)/(PhasePeriod : ℂ) +
    ((0 : ℝ) : ℂ)*Complex.I) = _
  simp only [Complex.ofReal_zero, zero_mul, add_zero]
  change jmPairedNumerator p.1 p.2.1 p.2.2 β E (u : ℂ) = _
  have hsite : V (u : 𝕋) = 2*Real.cos u := by
    change eastwardSiteEnergy β t _ 0 = _
    rw [eastwardSiteEnergy_at_angle]
    simp [t, jmCanonicalHops]
  rw [jmPairedNumerator_explicit, unscaledScalarCocycle, hsite]
  have hprev : (u : 𝕋)-ω = ((u-PhasePeriod*β : ℝ) : 𝕋) := by
    rw [← hω, AddCircle.coe_sub]
  rw [hprev, hb₀, hb₀]
  simp

/-- A canonical bond with unequal diagonals vanishes at a real phase only if
`λ₂ = ±(λ₁+λ₃)`; with nonnegative `λ₂` and `λ₁+λ₃`, only if `λ₂ = λ₁+λ₃`. -/
theorem jm_pairedBond_ne_zero_of_offDiagonal (β : ℝ) (p : ℝ × ℝ × ℝ)
    (h13 : p.1 ≠ p.2.2) (h2 : p.2.1 ≠ p.1+p.2.2) (ha : 0 ≤ p.2.1) (hs : 0 ≤ p.1+p.2.2)
    (r : ℝ) : jmPairedBond p.1 p.2.1 p.2.2 β (r : ℂ) ≠ 0 := by
  intro hz
  let θ := r+Real.pi*β
  have hform := jmPairedBond_formula p.1 p.2.1 p.2.2 β (r : ℂ)
  have hsq := squaredBond_formula p.2.1 p.2.2 p.1 θ
  have hrepr : (p.2.1 : ℂ) + (p.2.2 : ℂ) * Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) +
      (p.1 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) =
      jmPairedBond p.1 p.2.1 p.2.2 β (r : ℂ) := by
    rw [hform]
    have h1 : ((-θ : ℝ) : ℂ) * Complex.I = -(((r : ℂ)+(Real.pi : ℂ)*(β : ℂ))*Complex.I) := by
      simp only [θ]; push_cast; ring
    have h2' : (θ : ℂ) * Complex.I = ((r : ℂ)+(Real.pi : ℂ)*(β : ℂ))*Complex.I := by
      simp only [θ]; push_cast; ring
    rw [h1, h2']
    ring
  rw [hrepr, hz, norm_zero] at hsq
  have hpy := Real.sin_sq_add_cos_sq θ
  -- 0 = (λ₂ + S cos θ)² + (λ₁ - λ₃)² sin² θ
  have hsplit : (p.2.1 + (p.2.2+p.1)*Real.cos θ)^2 + (p.2.2-p.1)^2*(Real.sin θ)^2 = 0 := by
    nlinarith [hsq, hpy]
  have hA : (p.2.1 + (p.2.2+p.1)*Real.cos θ)^2 = 0 := by
    nlinarith [sq_nonneg (p.2.1 + (p.2.2+p.1)*Real.cos θ),
      mul_nonneg (sq_nonneg (p.2.2-p.1)) (sq_nonneg (Real.sin θ))]
  have hB : (p.2.2-p.1)^2*(Real.sin θ)^2 = 0 := by linarith
  have hd : (p.2.2-p.1)^2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr (Ne.symm h13))
  have hsin : Real.sin θ = 0 := by
    have := (mul_eq_zero.mp hB).resolve_left hd
    exact pow_eq_zero_iff (by norm_num) |>.mp this
  have hcos : Real.cos θ ^ 2 = 1 := by rw [hsin] at hpy; linarith
  have hA' : p.2.1 + (p.2.2+p.1)*Real.cos θ = 0 := pow_eq_zero_iff (by norm_num) |>.mp hA
  rcases sq_eq_one_iff.mp hcos with hc | hc
  · rw [hc] at hA'
    apply h2
    linarith
  · rw [hc] at hA'
    apply h2
    linarith

/-- JM Theorem 1.1, zero part, for nonsingular canonical couplings in the
closed regions II and III: the real-phase formula (JM Theorem 5.1 at `ε = 0`)
gives the maximum of the mean logarithmic bond and the logarithmic radius of
the asymptotic matrix, and by Observation 5.1 the maximum is the bond mean. -/
theorem jmCanonical_unscaled_nonsingular (α : ℝ) (hα : Irrational α) (c : EHCouplings)
    (hc : c.regionII ∨ c.regionIII)
    (hre : ∀ r : ℝ, jmPairedBond c.leftDiagonal c.axis c.rightDiagonal α (r : ℂ) ≠ 0)
    (E : ℝ)
    (hE : (E : ℂ) ∈ spectrum ℂ (jmCanonicalRow α (c.leftDiagonal,c.axis,c.rightDiagonal))) :
    unscaledScalarLyapunov
        (fun φ => eastwardBond α (jmCanonicalHops (c.leftDiagonal,c.axis,c.rightDiagonal)) φ 0)
        (fun φ => eastwardSiteEnergy α (jmCanonicalHops (c.leftDiagonal,c.axis,c.rightDiagonal)) φ 0)
        (longitudinalRotation α 1) (E : ℂ) =
      Real.log (restoringC (jmCanonicalHops (c.leftDiagonal,c.axis,c.rightDiagonal))) := by
  let p : ℝ × ℝ × ℝ := (c.leftDiagonal,c.axis,c.rightDiagonal)
  let t := jmCanonicalHops p
  obtain ⟨hC,hD,hx,hM,hnorm⟩ := jmCanonical_bond_data α c hc
  obtain ⟨hb,hi,hlog⟩ := eastwardMatched_bond_data α t _ _ _ hC hD hx hnorm
  have hformula := jmNonzeroProductFormula_of_positiveRegularDichotomy
    jmPositiveRegularDichotomy_actual α hα
  have hf := jm_real_formula_of_nonzeroProduct α hα hformula p hre E hE
  rw [jmPairedRealBondMean_eq_haar α p (E : ℂ) hre, hlog] at hf
  have hrad := jm_radius_le_restoringC t hM
  have hpos : 0 < ‖((1+jmDiscriminantRoot p.1 p.2.2)/2 : ℂ)‖ := by
    apply norm_pos_iff.mpr
    intro he
    have he' : 1+jmDiscriminantRoot p.1 p.2.2 = 0 :=
      (div_eq_zero_iff.mp he).resolve_right (by norm_num)
    have hh := congrArg Complex.re he'
    simp only [Complex.add_re,Complex.one_re,Complex.zero_re] at hh
    linarith [jmDiscriminantRoot_re_nonneg p.1 p.2.2]
  rw [max_eq_left (Real.log_le_log hpos hrad)] at hf
  rw [← jmShiftLyapunov_eq_unscaled α p (E : ℂ) hb hi]
  exact hf

/-- JM Theorem 1.1, zero part, in undivided form, for every canonical coupling
in the closed regions II and III, bonds with zeros included. A singular
coupling is approached inside the same regions by couplings with unequal
diagonals and `λ₂ ≠ λ₁+λ₃`, whose bonds have no real zero; spectral energies
are matched by operator norm, and the undivided exponent is continuous by JM's
joint continuity theorem (JM, footnote 4 to Theorem 1.1). -/
theorem jmCanonical_unscaled_eq_logC (α : ℝ) (hα : Irrational α) (c : EHCouplings)
    (hc : c.regionII ∨ c.regionIII) (E : ℝ)
    (hE : (E : ℂ) ∈ spectrum ℂ (jmCanonicalRow α (c.leftDiagonal,c.axis,c.rightDiagonal))) :
    unscaledScalarLyapunov
        (fun φ => eastwardBond α (jmCanonicalHops (c.leftDiagonal,c.axis,c.rightDiagonal)) φ 0)
        (fun φ => eastwardSiteEnergy α (jmCanonicalHops (c.leftDiagonal,c.axis,c.rightDiagonal)) φ 0)
        (longitudinalRotation α 1) (E : ℂ) =
      Real.log (restoringC (jmCanonicalHops (c.leftDiagonal,c.axis,c.rightDiagonal))) := by
  by_cases hre : ∀ r : ℝ, jmPairedBond c.leftDiagonal c.axis c.rightDiagonal α (r : ℂ) ≠ 0
  · exact jmCanonical_unscaled_nonsingular α hα c hc hre E hE
  -- the coupling, its row and its plane, as functions of the couplings
  let p : ℝ × ℝ × ℝ := (c.leftDiagonal,c.axis,c.rightDiagonal)
  let cpl (q : ℝ × ℝ × ℝ) : EHCouplings := ⟨q.1,q.2.1,q.2.2⟩
  let U (q : (ℝ × ℝ × ℝ) × ℂ) : ℝ := jmShiftLyapunov q.1.1 q.1.2.1 q.1.2.2 α q.2 0
  let Cq (q : ℝ × ℝ × ℝ) : ℝ := restoringC (jmCanonicalHops q)
  let Hq (q : ℝ × ℝ × ℝ) : PlaneOperator := hamiltonian α (jmCanonicalHops q)
  have hHc : Continuous Hq :=
    hamiltonian_continuous_of_hoppings α jmCanonicalHops
      (by unfold jmCanonicalHops; fun_prop) (by unfold jmCanonicalHops; fun_prop)
      (by unfold jmCanonicalHops; fun_prop) (by unfold jmCanonicalHops; fun_prop)
  have hsa (q : ℝ × ℝ × ℝ) : IsSelfAdjoint (Hq q) := hamiltonian_selfAdjoint α _
  have hrow (q : ℝ × ℝ × ℝ) :
      spectrum ℂ (jmCanonicalRow α q) = spectrum ℂ (Hq q) :=
    eastwardJacobi_spectrum_eq_plane α hα (jmCanonicalHops q) 0
  -- undivided exponent of the row equals JM's numerator exponent, at `p`
  obtain ⟨hCp,hDp,hxp,hMp,hnormp⟩ := jmCanonical_bond_data α c hc
  obtain ⟨hbp,hip,_⟩ := eastwardMatched_bond_data α _ _ _ _ hCp hDp hxp hnormp
  rw [← jmShiftLyapunov_eq_unscaled α p (E : ℂ) hbp hip]
  change U (p,(E : ℂ)) = Real.log (Cq p)
  -- an approximating sequence of nonsingular couplings in the same regions
  let δ (n : ℕ) : ℝ := if c.axis = c.leftDiagonal+c.rightDiagonal then verticalHeight n else 0
  let q (n : ℕ) : ℝ × ℝ × ℝ :=
    (c.leftDiagonal+verticalHeight n, c.axis-δ n, c.rightDiagonal-verticalHeight n)
  have hδt : Tendsto δ atTop (𝓝 0) := by
    by_cases h : c.axis = c.leftDiagonal+c.rightDiagonal
    · simpa [δ, h] using verticalHeight_tendsto
    · simp [δ, h]
  have hqt : Tendsto q atTop (𝓝 p) := by
    have h1 := (tendsto_const_nhds (x := c.leftDiagonal)).add verticalHeight_tendsto
    have h2 := (tendsto_const_nhds (x := c.axis)).sub hδt
    have h3 := (tendsto_const_nhds (x := c.rightDiagonal)).sub verticalHeight_tendsto
    simp only [add_zero, sub_zero] at h1 h2 h3
    exact h1.prodMk_nhds (h2.prodMk_nhds h3)
  -- the sum of the diagonals is unchanged along the sequence
  have hqsum (n : ℕ) : (q n).1+(q n).2.2 = c.leftDiagonal+c.rightDiagonal := by
    simp only [q]; ring
  have hS1 : c.axis = c.leftDiagonal+c.rightDiagonal → 1 ≤ c.leftDiagonal+c.rightDiagonal := by
    intro h
    rcases hc with hII | hIII
    · rw [← h]; exact hII.1
    · exact (le_max_left _ _).trans hIII.2
  have hreg : ∀ᶠ n in atTop, (cpl (q n)).regionII ∨ (cpl (q n)).regionIII := by
    by_cases h : c.axis = c.leftDiagonal+c.rightDiagonal
    · have hS := hS1 h
      have hsmall : ∀ᶠ n in atTop, verticalHeight n ≤ c.axis :=
        verticalHeight_tendsto.eventually (eventually_le_nhds (by linarith))
      filter_upwards [hsmall] with n hn
      right
      simp only [cpl, EHCouplings.regionIII, hqsum n]
      simp only [q, δ, h, ite_true]
      refine ⟨by linarith, max_le hS (by linarith [verticalHeight_pos n])⟩
    · refine Eventually.of_forall fun n => ?_
      have hq2 : (q n).2.1 = c.axis := by simp [q, δ, h]
      rcases hc with hII | hIII
      · left
        simp only [cpl, EHCouplings.regionII, hqsum n, hq2]
        exact hII
      · right
        simp only [cpl, EHCouplings.regionIII, hqsum n, hq2]
        exact hIII
  have hdiag : ∀ᶠ n in atTop, (q n).1 ≠ (q n).2.2 := by
    have hinj : Function.Injective verticalHeight := by
      intro a b hab
      unfold verticalHeight at hab
      have h := inv_injective hab
      exact_mod_cast (show (a : ℝ) = b by linarith)
    have hev : ∀ᶠ n in atTop, verticalHeight n ≠ (c.rightDiagonal-c.leftDiagonal)/2 := by
      by_cases hex : ∃ a, verticalHeight a = (c.rightDiagonal-c.leftDiagonal)/2
      · obtain ⟨a, ha⟩ := hex
        filter_upwards [eventually_gt_atTop a] with n hn heq
        exact (ne_of_gt hn) (hinj (heq.trans ha.symm))
      · push_neg at hex
        exact Eventually.of_forall hex
    filter_upwards [hev] with n hn heq
    apply hn
    simp only [q] at heq
    linarith
  have hnonsing : ∀ᶠ n in atTop,
      ∀ r : ℝ, jmPairedBond (q n).1 (q n).2.1 (q n).2.2 α (r : ℂ) ≠ 0 := by
    filter_upwards [hreg, hdiag] with n hn hd
    have h2 : (q n).2.1 ≠ (q n).1+(q n).2.2 := by
      rw [hqsum n]
      by_cases h : c.axis = c.leftDiagonal+c.rightDiagonal
      · simp only [q, δ, h, ite_true]
        linarith [verticalHeight_pos n]
      · simp only [q, δ, h, ite_false, sub_zero]
        exact h
    have ha : 0 ≤ (q n).2.1 := by
      rcases hn with hII | hIII
      · exact zero_le_one.trans hII.1
      · exact hIII.1
    have hs : 0 ≤ (q n).1+(q n).2.2 := by
      rcases hn with hII | hIII
      · exact hII.2.1
      · exact zero_le_one.trans ((le_max_left _ _).trans hIII.2)
    exact jm_pairedBond_ne_zero_of_offDiagonal α (q n) hd h2 ha hs
  -- spectral energies of the approximants converging to `E`
  have hEr : E ∈ spectrum ℝ (Hq p) :=
    (spectrum.algebraMap_mem_iff ℂ (R := ℝ) (A := PlaneOperator) (a := Hq p) (r := E)).mp
      ((hrow p) ▸ hE)
  let : Nontrivial PlaneOperator := ⟨⟨0,1,by
    intro h
    have hu := congrArg (fun A : PlaneOperator => A (lp.single 2 (0 : Site) 1) 0) h
    simp only [ContinuousLinearMap.zero_apply, ContinuousLinearMap.one_apply,
      lp.coeFn_zero, Pi.zero_apply, lp.single_apply_self] at hu
    exact zero_ne_one hu⟩⟩
  have hnear (n : ℕ) : ∃ e ∈ spectrum ℝ (Hq (q n)), |E-e| ≤ ‖Hq p-Hq (q n)‖ :=
    spectral_proximity_of_norm_sub _ _ (hsa p) (hsa (q n)) E hEr
  choose u hu hdist using hnear
  have hclose : Tendsto (fun n => ‖Hq p-Hq (q n)‖) atTop (𝓝 0) := by
    have hh := (tendsto_const_nhds (x := Hq p)).sub (hHc.continuousAt.tendsto.comp hqt)
    simpa only [Function.comp_apply, sub_self, norm_zero] using hh.norm
  have hut : Tendsto u atTop (𝓝 E) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hclose
    simpa [Real.dist_eq, abs_sub_comm] using hdist n
  -- continuity of the undivided exponent at `(p, E)` (JM joint continuity)
  have hdet : ∃ z ∈ analyticDetStrip (-1) 1,
      (jmPairedNumerator p.1 p.2.1 p.2.2 α (E : ℂ) z).det ≠ 0 := by
    have hT : MeasurePreserving (fun φ : 𝕋 => φ-longitudinalRotation α 1) μ₀ μ₀ := by
      simpa only [sub_eq_add_neg] using measurePreserving_add_right μ₀ (-longitudinalRotation α 1)
    have hbp' : ∀ᵐ φ ∂μ₀, eastwardBond α (jmCanonicalHops p)
        (φ-longitudinalRotation α 1) 0 ≠ 0 := hT.quasiMeasurePreserving.ae
          (p := fun φ => eastwardBond α (jmCanonicalHops p) φ 0 ≠ 0) hbp
    obtain ⟨φ,hφ,hφ'⟩ := (hbp.and hbp').exists
    obtain ⟨r,rfl⟩ := QuotientAddGroup.mk_surjective φ
    refine ⟨(r : ℂ), by simp [analyticDetStrip], ?_⟩
    rw [jmPairedNumerator_det]
    have h1 : jmPairedBond p.1 p.2.1 p.2.2 α (r : ℂ) ≠ 0 := by
      have h := jmCanonical_bond_at_angle α p r 0
      simp only [Int.cast_zero, mul_zero, zero_mul, add_zero] at h
      rw [← h]
      exact hφ
    have h2 : jmPairedBond p.1 p.2.1 p.2.2 α
        ((starRingEnd ℂ) (r : ℂ) - ((PhasePeriod*α : ℝ) : ℂ)) ≠ 0 := by
      have h := jmCanonical_bond_at_angle α p (r-PhasePeriod*α) 0
      simp only [Int.cast_zero, mul_zero, zero_mul, add_zero] at h
      rw [Complex.conj_ofReal, show (r : ℂ) - ((PhasePeriod*α : ℝ) : ℂ) =
        ((r-PhasePeriod*α : ℝ) : ℂ) by push_cast; ring, ← h]
      have hw : ((r : 𝕋) - longitudinalRotation α 1) = ((r-PhasePeriod*α : ℝ) : 𝕋) := by
        simp [longitudinalRotation, PhasePeriod, ← QuotientAddGroup.mk_sub]
      rw [← hw]
      exact hφ'
    exact mul_ne_zero h1 ((map_ne_zero (starRingEnd ℂ)).mpr h2)
  have hUc : ContinuousAt U (p,(E : ℂ)) := jmShiftLyapunov_continuousAt α hα _ hdet
  let f (n : ℕ) : (ℝ × ℝ × ℝ) × ℂ := (q n,(u n : ℂ))
  have hft : Tendsto f atTop (𝓝 (p,(E : ℂ))) :=
    hqt.prodMk_nhds (Complex.continuous_ofReal.continuousAt.tendsto.comp hut)
  have hlimU : Tendsto (U ∘ f) atTop (𝓝 (U (p,(E : ℂ)))) := hUc.tendsto.comp hft
  -- continuity of `log C` in the couplings
  have hCc : ContinuousAt (fun r => Real.log (Cq r)) p := by
    have hcont : Continuous Cq := by
      unfold Cq restoringC magnitude jmCanonicalHops
      fun_prop
    exact (hcont.continuousAt).log hCp.ne'
  have hlimC : Tendsto (fun n => Real.log (Cq (q n))) atTop (𝓝 (Real.log (Cq p))) :=
    hCc.tendsto.comp hqt
  -- along the sequence the two sides agree
  have heq : (U ∘ f) =ᶠ[atTop] (fun n => Real.log (Cq (q n))) := by
    filter_upwards [hreg, hnonsing] with n hn hns
    have hm : (u n : ℂ) ∈ spectrum ℂ (jmCanonicalRow α (q n)) := by
      rw [hrow]
      exact (spectrum.algebraMap_mem_iff ℂ (R := ℝ) (A := PlaneOperator)
        (a := Hq (q n)) (r := u n)).mpr (hu n)
    obtain ⟨hC',hD',hx',_,hnorm'⟩ := jmCanonical_bond_data α (cpl (q n)) hn
    obtain ⟨hb',hi',_⟩ := eastwardMatched_bond_data α _ _ _ _ hC' hD' hx' hnorm'
    have h := jmCanonical_unscaled_nonsingular α hα (cpl (q n)) hn hns (u n) hm
    change U (q n,(u n : ℂ)) = Real.log (Cq (q n))
    rw [show U (q n,(u n : ℂ)) = jmShiftLyapunov (q n).1 (q n).2.1 (q n).2.2 α (u n : ℂ) 0
      from rfl, jmShiftLyapunov_eq_unscaled α (q n) (u n : ℂ) hb' hi']
    exact h
  exact tendsto_nhds_unique hlimU (hlimC.congr' heq.symm)

/-- JM Theorem 1.1, zero part (quoted in Theorem 4.1, Step 2): the canonical
extended Harper row in either closed region II or III has zero divided
exponent at every spectral energy, bonds with zeros included. -/
theorem jm_zeroExponent_closedRegions (α : ℝ) (hα : Irrational α)
    (c : EHCouplings) (hc : c.regionII ∨ c.regionIII) (E : ℝ) :
    let t := jmCanonicalHops (c.leftDiagonal,c.axis,c.rightDiagonal)
    let b := fun φ => eastwardBond α t φ 0
    let V := fun φ => eastwardSiteEnergy α t φ 0
    let ω := longitudinalRotation α 1
    (E : ℂ) ∈ spectrum ℂ (jmCanonicalRow α (c.leftDiagonal,c.axis,c.rightDiagonal)) →
      eastwardDividedLyapunov α t (E : ℂ) = 0 ∧
      Tendsto (fun n : ℕ =>
        jacobiCocycleLogMean (dividedJacobiCocycle b V ω (E : ℂ)) ω n / (n : ℝ))
        atTop (𝓝 0) := by
  intro t b V ω hE
  obtain ⟨hC,hD,hx,_,hnorm⟩ := jmCanonical_bond_data α c hc
  obtain ⟨hb,hi,hlog⟩ := eastwardMatched_bond_data α t _ _ _ hC hD hx hnorm
  have hL : eastwardDividedLyapunov α t (E : ℂ) = 0 := by
    unfold eastwardDividedLyapunov dividedScalarLyapunov
    rw [jmCanonical_unscaled_eq_logC α hα c hc E hE, hlog, sub_self]
  refine ⟨hL,?_⟩
  have hG := dividedScalarLyapunov_growth b V ω (E : ℂ)
    (eastwardBond_continuous_phase α t 0) (eastwardSite_continuous_phase α t 0) hb hi
  change Tendsto _ atTop (𝓝 (eastwardDividedLyapunov α t (E : ℂ))) at hG
  simpa only [hL] using hG

end ExtendedHarper
