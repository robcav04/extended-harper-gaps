import ExtendedHarper.JMNormalizationBridge
import ExtendedHarper.JMSL2Acceleration

/-! Quantisation of the acceleration for the determinant-one normalisation of the
extended Harper transfer when the bond has no real zero, and the resulting real-phase
reduction. The implication "positive and regular is impossible on the spectrum" is a
hypothesis here; it is proved in `JMRealFormula`. -/

noncomputable section
namespace ExtendedHarper

open Filter Topology Set MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate
local notation "T" => PhasePeriod
local notation "𝕋" => AddCircle PhasePeriod

private theorem jmPhysicalNumerator_per (ℓ₁ ℓ₂ ℓ₃ β : ℝ) (E z : ℂ) :
    jmPairedNumerator ℓ₁ ℓ₂ ℓ₃ β E (z+(T : ℂ)) =
      jmPairedNumerator ℓ₁ ℓ₂ ℓ₃ β E z := by
  rw [jmPairedNumerator_explicit, jmPairedNumerator_explicit,
    jmPairedBond_periodic]
  have h := jmPairedBond_periodic ℓ₁ ℓ₂ ℓ₃ β (conj z-((T*β : ℝ) : ℂ))
  have ht : conj (z+(T : ℂ))-((T*β : ℝ) : ℂ) =
      (conj z-((T*β : ℝ) : ℂ))+(T : ℂ) := by
    simp only [map_add, Complex.conj_ofReal]
    ring
  rw [ht, h]
  simp [PhasePeriod, Complex.ofReal_mul, Complex.cos_add_two_pi]

/-- The `SL(2,ℂ)` quantisation applied to the paired-bond normalisation: the right
derivatives of the undivided exponent are integer multiples of `2π` in turns. -/
theorem jmPhysical_integer_acceleration (ℓ₁ ℓ₂ ℓ₃ β : ℝ) (E : ℂ)
    (hβ : Irrational β)
    (hre : ∀ x : ℝ, jmPairedBond ℓ₁ ℓ₂ ℓ₃ β (x : ℂ) ≠ 0) :
    JMLocalIntegerAcceleration (jmShiftLyapunov ℓ₁ ℓ₂ ℓ₃ β E) (2*Real.pi) := by
  obtain ⟨r,hr,g,hgper,hdet,hA,hbridge⟩ :=
    jmAcceleration_from_paired_normalized ℓ₁ ℓ₂ ℓ₃ β E hre
  apply hbridge
  let A := jmSqrtNormalized (jmPairedNumerator ℓ₁ ℓ₂ ℓ₃ β E) g
  let hp := jmSqrtNormalized_per (fun z _ => jmPhysicalNumerator_per ℓ₁ ℓ₂ ℓ₃ β E z) hgper
  let N : ℝ → ℝ := fun y => analyticShiftLyapunov A (T*β) y hp
  have hstrip : ∀ᶠ x : ℝ in 𝓝 0, x ∈ Ioo (-r) r := Ioo_mem_nhds (by linarith) hr
  have h0 : (0 : ℂ) ∈ analyticDetStrip (-r) r := by simp [analyticDetStrip, hr]
  have hd0 : ∃ z ∈ analyticDetStrip (-r) r, (A z).det ≠ 0 := by
    refine ⟨0,h0,?_⟩
    change (jmSqrtNormalized (jmPairedNumerator ℓ₁ ℓ₂ ℓ₃ β E) g 0).det ≠ 0
    rw [hdet _ h0]
    exact one_ne_zero
  have hc : ConvexOn ℝ (Ioo (-r) r) N := analyticShiftLyapunov_convex hA hd0 (T*β) hp
  filter_upwards [hstrip.filter_mono nhdsWithin_le_nhds] with x hx
  obtain ⟨k,hk⟩ := jm_analytic_sl2_integer_acceleration_at A hA hp hdet hβ hx
  have hxi : x ∈ interior (Ioo (-r) r) := by simpa using hx
  have hd := hc.hasDerivWithinAt_rightDeriv_of_mem_interior hxi
  change derivWithin N (Ioi x) x = (k:ℝ) at hk
  rw [hk] at hd
  exact ⟨k,hd⟩

/-- The real energy offset is half of the real paired determinant log mean. -/
def jmPairedRealBondMean (ℓ₁ ℓ₂ ℓ₃ β : ℝ) (E : ℂ) : ℝ :=
  horizontalPhaseMean (fun z => Real.log ‖(jmPairedNumerator ℓ₁ ℓ₂ ℓ₃ β E z).det‖) 0 / 2

/-- The half-determinant offset is exactly the usual phase-mean logarithm
of the forward bond, not an additional growth term. -/
theorem jmPairedRealBondMean_eq_bond (ℓ₁ ℓ₂ ℓ₃ β : ℝ) (E : ℂ)
    (hre : ∀ x : ℝ, jmPairedBond ℓ₁ ℓ₂ ℓ₃ β (x : ℂ) ≠ 0) :
    jmPairedRealBondMean ℓ₁ ℓ₂ ℓ₃ β E =
      horizontalPhaseMean (fun z => Real.log ‖jmPairedBond ℓ₁ ℓ₂ ℓ₃ β z‖) 0 := by
  let c := jmPairedBond ℓ₁ ℓ₂ ℓ₃ β
  let f (t : ℝ) := Real.log ‖c (t : ℂ)‖
  let ξ : ℝ := T*β
  have hc : Continuous c := continuousOn_univ.mp (jmPairedBond_entire ℓ₁ ℓ₂ ℓ₃ β).continuousOn
  have hf : Continuous f := (hc.comp Complex.continuous_ofReal).norm.log
    (fun t => norm_ne_zero_iff.mpr (hre t))
  have hp : Function.Periodic f T := by
    intro t
    simp only [f, c, Complex.ofReal_add, jmPairedBond_periodic]
  have hi : IntegrableOn f (Icc 0 T) := hf.continuousOn.integrableOn_compact isCompact_Icc
  have hj : IntegrableOn (fun t => f (t+(-ξ))) (Icc 0 T) :=
    (hf.comp (continuous_id.add continuous_const)).continuousOn.integrableOn_compact isCompact_Icc
  have hshift : (∫ t in Icc 0 T, f (t+(-ξ))) = ∫ t in Icc 0 T, f t := by
    rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le phasePeriod_pos.out.le,
      ← intervalIntegral.integral_of_le phasePeriod_pos.out.le]
    rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm T (-ξ),
      hp.intervalIntegral_add_eq (-ξ) 0, zero_add]
  have hdet (t : ℝ) : Real.log ‖(jmPairedNumerator ℓ₁ ℓ₂ ℓ₃ β E (t : ℂ)).det‖ =
      f t + f (t+(-ξ)) := by
    rw [jmPairedNumerator_det, Complex.conj_ofReal,
      show ((T*β : ℝ) : ℂ) = (ξ : ℂ) from rfl,
      show (t : ℂ)-(ξ : ℂ) = ((t+(-ξ) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_mul, Complex.norm_conj, Real.log_mul (norm_ne_zero_iff.mpr (hre t))
        (norm_ne_zero_iff.mpr (hre (t+(-ξ))))]
  unfold jmPairedRealBondMean horizontalPhaseMean
  simp only [Complex.ofReal_zero, zero_mul,add_zero]
  change (T⁻¹ * ∫ t in Icc 0 T, Real.log ‖(jmPairedNumerator ℓ₁ ℓ₂ ℓ₃ β E (t:ℂ)).det‖)/2 =
    T⁻¹ * ∫ t in Icc 0 T, f t
  simp_rw [hdet]
  rw [integral_add hi hj, hshift]
  ring

private theorem jmPhysical_zero_shift_eq (ℓ₁ ℓ₂ ℓ₃ β : ℝ) (E : ℂ) {r : ℝ} (hr : 0 < r) :
    analyticShiftLyapunov (l := -r) (r := r) (jmPairedNumerator ℓ₁ ℓ₂ ℓ₃ β E)
      (T*β) 0 (fun z _ => jmPhysicalNumerator_per ℓ₁ ℓ₂ ℓ₃ β E z) =
      jmShiftLyapunov ℓ₁ ℓ₂ ℓ₃ β E 0 := by
  have hzero : (0 : ℝ) ∈ Ioo (-1) 1 := by norm_num
  have hrzero : (0 : ℝ) ∈ Ioo (-r) r := ⟨by linarith, hr⟩
  simp only [jmShiftLyapunov, analyticShiftLyapunov, dite_eq_left hzero, dite_eq_left hrzero]
  apply congrArg (fun g : ℕ → ℝ => limUnder atTop g)
  funext n
  apply congrArg (fun A : JacobiCocycle => jacobiCocycleLogMean A ((T*β : ℝ) : 𝕋) n/(n:ℝ))
  funext φ
  obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective φ
  rw [analyticShiftCircleTransfer_repr, analyticShiftCircleTransfer_repr]
  simp only [Complex.ofReal_zero, zero_mul, add_zero]
  change jmTransfer ℓ₁ ℓ₂ ℓ₃ β E ((t:ℂ)/(T:ℂ)) =
    jmTransfer ℓ₁ ℓ₂ ℓ₃ β E ((t:ℂ)/(T:ℂ)+((0:ℝ):ℂ)*Complex.I)
  simp

/-- Divided growth at the real phase is nonnegative, with the explicit
paired-bond correction. The analytic normalized transfer has determinant
one, so its finite products already have norm at least one. -/
theorem jmPhysical_real_nonneg (ℓ₁ ℓ₂ ℓ₃ β : ℝ) (E : ℂ)
    (hre : ∀ x : ℝ, jmPairedBond ℓ₁ ℓ₂ ℓ₃ β (x : ℂ) ≠ 0) :
    0 ≤ jmShiftLyapunov ℓ₁ ℓ₂ ℓ₃ β E 0 - jmPairedRealBondMean ℓ₁ ℓ₂ ℓ₃ β E := by
  obtain ⟨r,hr,g,hg,hgsq,hgn,hgp,hdet,-⟩ := jmPaired_normalization ℓ₁ ℓ₂ ℓ₃ β E hre
  let A := jmPairedNumerator ℓ₁ ℓ₂ ℓ₃ β E
  let N := jmSqrtNormalized A g
  let hp := fun z (_ : z ∈ analyticDetStrip (-r) r) => jmPhysicalNumerator_per ℓ₁ ℓ₂ ℓ₃ β E z
  let hnp := jmSqrtNormalized_per hp hgp
  have hrzero : (0 : ℝ) ∈ Ioo (-r) r := ⟨by linarith,hr⟩
  let B := analyticShiftCircleTransfer N 0 hrzero hnp
  have hA := jmPairedNumerator_analytic ℓ₁ ℓ₂ ℓ₃ β E r
  have hN : AnalyticOnNhd ℂ N (analyticDetStrip (-r) r) :=
    fun z hz => ((hg z hz).inv (hgn z hz)).smul (hA z hz)
  have hB : Continuous B := analyticShiftCircleTransfer_continuous hN hrzero hnp
  have hBdet (φ : 𝕋) : ‖(B φ).det‖ = 1 := by
    obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective φ
    dsimp only [B]
    rw [analyticShiftCircleTransfer_repr]
    have hz : (t : ℂ)+((0 : ℝ) : ℂ)*Complex.I ∈ analyticDetStrip (-r) r := by
      simp [analyticDetStrip, hr]
    change ‖(((g _)⁻¹) • jmPairedNumerator ℓ₁ ℓ₂ ℓ₃ β E _).det‖ = 1
    rw [hdet _ hz, norm_one]
  have hn := normalized_cocycleLyapunov_nonneg B ((T*β : ℝ) : 𝕋) hB hBdet
  have he := jmSqrtNormalized_exponent hr A g hA hg hp hgp hgn hgsq (T*β) hrzero
  rw [jmPhysical_zero_shift_eq ℓ₁ ℓ₂ ℓ₃ β E hr] at he
  have hf : cocycleLyapunov B ((T*β : ℝ) : 𝕋) =
      analyticShiftLyapunov N (T*β) 0 hnp := by
    simp only [cocycleLyapunov, analyticShiftLyapunov, dite_eq_left hrzero, B]
  rw [hf, he] at hn
  exact hn

/-- The real-phase formula for couplings whose bond has no real zero, from the spectral
hypothesis that a spectral energy with exponent above the bond mean is not regular. -/
theorem jmPhysical_real_reduction (ℓ₁ ℓ₂ ℓ₃ β : ℝ) (E : ℂ)
    (hβ : Irrational β) (hprod : ℓ₁*ℓ₃ ≠ 0)
    (hre : ∀ x : ℝ, jmPairedBond ℓ₁ ℓ₂ ℓ₃ β (x : ℂ) ≠ 0)
    (hspectral : 0 < jmShiftLyapunov ℓ₁ ℓ₂ ℓ₃ β E 0 -
      jmPairedRealBondMean ℓ₁ ℓ₂ ℓ₃ β E →
      ¬ JMRegularAtZero (jmShiftLyapunov ℓ₁ ℓ₂ ℓ₃ β E)) :
    jmShiftLyapunov ℓ₁ ℓ₂ ℓ₃ β E 0 =
      max (jmPairedRealBondMean ℓ₁ ℓ₂ ℓ₃ β E)
        (Real.log ‖((1+jmDiscriminantRoot ℓ₁ ℓ₃)/2 : ℂ)‖) :=
  jmShiftLyapunov_real_reduction ℓ₁ ℓ₂ ℓ₃ β E hβ hprod _
    (jmPhysical_integer_acceleration ℓ₁ ℓ₂ ℓ₃ β E hβ hre)
    (jmPhysical_real_nonneg ℓ₁ ℓ₂ ℓ₃ β E hre) hspectral

end ExtendedHarper
