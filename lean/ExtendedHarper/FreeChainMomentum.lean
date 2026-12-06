import ExtendedHarper.StandingWaveFilling
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Uniform free-chain momentum on [-π,π] and its exact count. -/

noncomputable section

namespace ExtendedHarper

open Set MeasureTheory Filter Topology
open scoped ENNReal

def freeMomentumMeasure : Measure ℝ :=
  ENNReal.ofReal ((2*Real.pi)⁻¹) • volume.restrict (Icc (-Real.pi) Real.pi)

def freeEnergyMeasure (C : ℝ) : Measure ℝ :=
  Measure.map (fun p : ℝ => 2*C*Real.cos p) freeMomentumMeasure

private theorem freeMomentum_sublevel (C k : ℝ) (hC : 0 < C) (hk₀ : 0 ≤ k) (hkπ : k ≤ Real.pi) :
    (fun p : ℝ => 2*C*Real.cos p) ⁻¹' Iic (2*C*Real.cos k) ∩ Icc (-Real.pi) Real.pi =
      Icc (-Real.pi) (-k) ∪ Icc k Real.pi := by
  ext p
  simp only [mem_inter_iff,mem_preimage,mem_Iic,mem_Icc,mem_union]
  have hc : 0 < 2*C := by positivity
  rw [mul_le_mul_iff_of_pos_left hc]
  have hiff (hp : -Real.pi ≤ p ∧ p ≤ Real.pi) : Real.cos p ≤ Real.cos k ↔ k ≤ |p| := by
    rw [← Real.cos_abs p]
    exact (Real.strictAntiOn_cos.le_iff_ge ⟨abs_nonneg _,abs_le.mpr hp⟩ ⟨hk₀,hkπ⟩)
  constructor
  · rintro ⟨hcos,hp⟩
    have hpp := (hiff hp).mp hcos
    rcases le_total p 0 with hp₀|hp₀
    · rw [abs_of_nonpos hp₀] at hpp
      exact Or.inl ⟨hp.1,by linarith only [hpp]⟩
    · rw [abs_of_nonneg hp₀] at hpp
      exact Or.inr ⟨hpp,hp.2⟩
  · intro hh
    have hp : -Real.pi ≤ p ∧ p ≤ Real.pi := by
      rcases hh with h|h <;> constructor <;> linarith [h.1,h.2,Real.pi_pos]
    refine ⟨(hiff hp).mpr ?_,hp⟩
    rcases hh with h|h
    · exact (by linarith only [h.2] : k ≤ -p).trans (neg_le_abs _)
    · exact h.1.trans (le_abs_self _)

theorem freeEnergyMeasure_count (C k : ℝ) (hC : 0 < C) (hk₀ : 0 < k) (hkπ : k ≤ Real.pi) :
    (freeEnergyMeasure C).real (Iic (2*C*Real.cos k)) = 1-k/Real.pi := by
  have hf : Measurable (fun p : ℝ => 2*C*Real.cos p) := by fun_prop
  rw [Measure.real,freeEnergyMeasure,Measure.map_apply hf measurableSet_Iic,
    freeMomentumMeasure,Measure.smul_apply,Measure.restrict_apply (hf measurableSet_Iic),
    freeMomentum_sublevel C k hC hk₀.le hkπ,measure_union]
  · rw [Real.volume_Icc,Real.volume_Icc,← ENNReal.ofReal_add (by linarith only [hkπ])
      (sub_nonneg.mpr hkπ),smul_eq_mul,← ENNReal.ofReal_mul (by positivity),
      ENNReal.toReal_ofReal (mul_nonneg (by positivity) (by linarith only [hkπ]))]
    field_simp [Real.pi_ne_zero]
    ring
  · apply disjoint_left.mpr
    intro p hp hq
    exact (not_le_of_gt hk₀) (by linarith only [hp.2,hq.1])
  · exact measurableSet_Icc

theorem freeEnergyMeasure_count_continuous (C k : ℝ) (hC : 0 < C)
    (hk₀ : 0 < k) (hkπ : k < Real.pi) :
    ContinuousAt (fun E => (freeEnergyMeasure C).real (Iic E)) (2*C*Real.cos k) := by
  let E₀ := 2*C*Real.cos k
  have hkLo : -1 < Real.cos k := by
    rw [← Real.cos_pi]
    exact Real.strictAntiOn_cos ⟨hk₀.le,hkπ.le⟩ ⟨Real.pi_pos.le,le_rfl⟩ hkπ
  have hkHi : Real.cos k < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl,Real.pi_pos.le⟩ ⟨hk₀.le,hkπ.le⟩ hk₀
  have h₀ : E₀ ∈ Ioo (-2*C) (2*C) := by
    constructor <;> dsimp [E₀]
    · nlinarith only [mul_lt_mul_of_pos_left hkLo hC]
    · nlinarith only [mul_lt_mul_of_pos_left hkHi hC]
  have hc : ContinuousAt (fun E : ℝ => 1-Real.arccos (E/(2*C))/Real.pi) E₀ := by fun_prop
  apply hc.congr
  filter_upwards [Ioo_mem_nhds h₀.1 h₀.2] with z hz
  have hneg : (-1:ℝ) < z/(2*C) := (lt_div_iff₀ (by positivity)).mpr (by linarith only [hz.1])
  have hpos : z/(2*C) < 1 := (div_lt_iff₀ (by positivity)).mpr (by nlinarith only [hz.2])
  have hangle : 0 < Real.arccos (z/(2*C)) := Real.arccos_pos.mpr hpos
  have heb : 2*C*Real.cos (Real.arccos (z/(2*C))) = z := by
    rw [Real.cos_arccos hneg.le hpos.le]
    field_simp [hC.ne']
  rw [← freeEnergyMeasure_count C _ hC hangle (Real.arccos_le_pi _),heb]

#print axioms freeEnergyMeasure_count
#print axioms freeEnergyMeasure_count_continuous

theorem freeMomentum_probability : IsProbabilityMeasure freeMomentumMeasure := by
  constructor
  rw [freeMomentumMeasure,Measure.smul_apply,Measure.restrict_apply MeasurableSet.univ,
    univ_inter,Real.volume_Icc,smul_eq_mul,← ENNReal.ofReal_mul (by positivity),
    show Real.pi-(-Real.pi) = 2*Real.pi by ring,inv_mul_cancel₀ (by positivity),ENNReal.ofReal_one]

theorem freeEnergy_probability (C : ℝ) : IsProbabilityMeasure (freeEnergyMeasure C) := by
  have hf : Measurable (fun p : ℝ => 2*C*Real.cos p) := by fun_prop
  let := freeMomentum_probability
  exact (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr freeMomentum_probability

theorem freeMomentum_integral (f : ℝ → ℂ) :
    (∫ p, f p ∂freeMomentumMeasure) =
      ((2*Real.pi)⁻¹ : ℝ) • (∫ p in -Real.pi..Real.pi, f p) := by
  rw [freeMomentumMeasure,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),
    integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]

theorem freeMomentum_character_integral (z : ℤ) :
    (∫ p, Reflection.phase ((z : ℝ)*p) ∂freeMomentumMeasure) =
      if z = 0 then (1 : ℂ) else 0 := by
  rw [freeMomentum_integral]
  by_cases hz : z = 0
  · subst z
    simp only [Int.cast_zero,zero_mul,Reflection.phase,Complex.ofReal_zero,Complex.exp_zero,
      intervalIntegral.integral_const,sub_neg_eq_add,ite_true]
    rw [show Real.pi + Real.pi = 2*Real.pi by ring,smul_smul,inv_mul_cancel₀ (by positivity),one_smul]
  · have hc : (z : ℂ)*Complex.I ≠ 0 :=
      mul_ne_zero (by exact_mod_cast hz) Complex.I_ne_zero
    have he : (∫ p in -Real.pi..Real.pi, Reflection.phase ((z : ℝ)*p)) =
        (Complex.exp (((z : ℂ)*Complex.I)*(Real.pi : ℂ))-
          Complex.exp (((z : ℂ)*Complex.I)*(-Real.pi : ℝ)))/((z : ℂ)*Complex.I) := by
      unfold Reflection.phase
      simp only [Complex.ofReal_mul,Complex.ofReal_intCast]
      simp_rw [show ∀ p : ℝ, (z : ℂ)*(p : ℂ)*Complex.I = ((z : ℂ)*Complex.I)*(p : ℂ) by intros; ring]
      exact integral_exp_mul_complex hc
    rw [he,ite_eq_right hz]
    have hh : Complex.exp (((z : ℂ)*Complex.I)*(Real.pi : ℂ)) =
        Complex.exp (((z : ℂ)*Complex.I)*(-Real.pi : ℝ)) := by
      rw [show (z : ℂ)*Complex.I*(Real.pi : ℂ) = (((z : ℝ)*Real.pi : ℝ) : ℂ)*Complex.I by push_cast; ring,
        show (z : ℂ)*Complex.I*((-Real.pi : ℝ) : ℂ) = ((-((z : ℝ)*Real.pi) : ℝ) : ℂ)*Complex.I by push_cast; ring]
      rw [Complex.exp_ofReal_mul_I,Complex.exp_ofReal_mul_I,Real.cos_neg,Real.sin_neg,
        Real.sin_int_mul_pi,neg_zero]
    rw [hh,sub_self,zero_div,smul_zero]

#print axioms freeMomentum_character_integral

private theorem longitudinal_hop_mul (α : ℝ) (p q : ℤ) :
    magneticHop α (p,0) * magneticHop α (q,0) = magneticHop α (p+q,0) := by
  rw [magneticHop_mul]
  simp [straightPhase,determinant]

private theorem longitudinal_hop_pow (α : ℝ) (p : ℤ) (j : ℕ) :
    (magneticHop α (p,0))^j = magneticHop α ((j:ℤ)*p,0) := by
  induction j with
  | zero =>
    simp only [pow_zero,Nat.cast_zero,zero_mul]
    change 1 = magneticHop α (0 : Site)
    exact (magneticHop_zero α).symm
  | succ j ih =>
    rw [pow_succ,ih,longitudinal_hop_mul]
    congr 2
    push_cast
    ring

private theorem diagonal_zero_restoring (α C D x y : ℝ) :
    diagonalHamiltonian α (restoringHops C D x y 0) = pairedHop α C (1,0) := by
  unfold diagonalHamiltonian
  have h0 (v : Site) : pairedHop α 0 v = 0 := by
    unfold pairedHop
    change (0:ℂ) • (magneticHop α v + star (magneticHop α v)) = 0
    exact zero_smul ℂ (magneticHop α v + star (magneticHop α v))
  simp only [restoringHops,zero_mul,zero_pow (by decide : (2:ℕ) ≠ 0),h0,zero_add,add_zero]

private theorem originTrace_free_binomial (α C : ℝ) (n : ℕ) :
    originTrace ((pairedHop α C (1,0))^n) =
      (C : ℂ)^n * (∑ i ∈ Finset.range (n+1),
        (if (i : ℤ) - ((n-i : ℕ) : ℤ) = 0 then (1 : ℂ) else 0) * (n.choose i : ℂ)) := by
  let U := magneticHop α (1,0)
  let V := magneticHop α (-1,0)
  have hPair : pairedHop α C (1,0) = (C : ℂ) • (U+V) := by
    rw [pairedHop,magneticHop_adjoint]
    rfl
  have hComm : Commute U V := by
    change U*V = V*U
    simp only [U,V,longitudinal_hop_mul,add_comm]
  rw [hPair,smul_pow,hComm.add_pow,map_smul,smul_eq_mul,map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have he : U^i*V^(n-i) = magneticHop α ((i : ℤ)-((n-i : ℕ) : ℤ),0) := by
    simp only [U,V,longitudinal_hop_pow,longitudinal_hop_mul,mul_one,mul_neg,sub_eq_add_neg]
  have hn : (n.choose i : PlaneOperator) = (n.choose i : ℂ) • (1 : PlaneOperator) := by
    rw [← Algebra.algebraMap_eq_smul_one,map_natCast]
  rw [he,hn]
  have hmid : magneticHop α ((i : ℤ)-((n-i : ℕ) : ℤ),0) * (n.choose i : ℂ) • (1 : PlaneOperator) =
      (n.choose i : ℂ) • magneticHop α ((i : ℤ)-((n-i : ℕ) : ℤ),0) := by
    rw [mul_smul_comm,mul_one]
  rw [hmid,map_smul,smul_eq_mul,originTrace_hop]
  simp [mul_comm]

private theorem freeMomentum_integral_binomial (C : ℝ) (n : ℕ) :
    (∫ p, ((2*C*Real.cos p : ℝ) : ℂ)^n ∂freeMomentumMeasure) =
      (C : ℂ)^n * (∑ i ∈ Finset.range (n+1),
        (if (i : ℤ) - ((n-i : ℕ) : ℤ) = 0 then (1 : ℂ) else 0) * (n.choose i : ℂ)) := by
  let F (i : ℕ) (p : ℝ) := Reflection.phase (((i : ℤ)-((n-i : ℕ) : ℤ) : ℤ) * p) * (n.choose i : ℂ)
  have he (p : ℝ) : ((2*C*Real.cos p : ℝ) : ℂ) =
      (C : ℂ)*(Reflection.phase p+Reflection.phase (-p)) := by
    rw [← Reflection.phase_inv,Reflection.phase_add_inverse]
    push_cast
    ring
  simp_rw [he,mul_pow,add_pow]
  rw [integral_const_mul]
  congr 1
  have hF (i : ℕ) (p : ℝ) :
      Reflection.phase p ^ i * Reflection.phase (-p) ^ (n-i) * (n.choose i : ℂ) = F i p := by
    rw [Reflection.phase_pow,Reflection.phase_pow,← Reflection.phase_add]
    congr 2
    push_cast
    ring
  simp_rw [hF]
  let := freeMomentum_probability
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    unfold F
    rw [integral_mul_const]
    have he' := freeMomentum_character_integral ((i : ℤ)-((n-i : ℕ) : ℤ))
    rw [he']
  · intro i _
    have hcont : Continuous (F i) := by unfold F Reflection.phase; fun_prop
    apply Integrable.of_bound hcont.aestronglyMeasurable ‖(n.choose i : ℂ)‖
    filter_upwards with p
    unfold F Reflection.phase
    rw [norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]

/-- The actual site measure of the free chains is the uniform
momentum law pushed forward by the free dispersion. The equality
is proved by matching all power moments of the two representations. -/
theorem restoring_zero_site_measure_eq_free (α C D x y : ℝ) :
    siteEnergyMeasure (hamiltonian α (restoringHops C D x y 0))
      (hamiltonian_selfAdjoint α _) = freeEnergyMeasure C := by
  rw [siteEnergyMeasure_diagonalBasis]
  let J := diagonalHamiltonian α (restoringHops C D x y 0)
  let V := siteEnergyMeasure J (diagonalHamiltonian_selfAdjoint α _)
  let W := freeEnergyMeasure C
  let M := max ‖J‖ (2*|C|)
  let : IsProbabilityMeasure W := freeEnergy_probability C
  have hM : 0 ≤ M := (norm_nonneg _).trans (le_max_left _ _)
  have hν : ∀ᵐ e ∂V, e ∈ Icc (-M) M := by
    unfold V siteEnergyMeasure
    rw [ae_map_iff measurable_subtype_coe.aemeasurable]
    · filter_upwards with e
      have h := spectrum.subset_closedBall_norm_mul J e.property
      rw [Metric.mem_closedBall,Real.dist_eq,sub_zero] at h
      have h1 : ‖(1 : PlaneOperator)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
      exact abs_le.mp (h.trans ((mul_le_of_le_one_right (norm_nonneg _) h1).trans (le_max_left _ _)))
    · exact measurableSet_Icc
  have hν' : ∀ᵐ e ∂W, e ∈ Icc (-M) M := by
    unfold W freeEnergyMeasure
    rw [ae_map_iff (by fun_prop : Measurable (fun p : ℝ => 2*C*Real.cos p)).aemeasurable]
    · filter_upwards with p
      apply abs_le.mp
      rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      exact (mul_le_of_le_one_right (by positivity : 0 ≤ 2*|C|) (Real.abs_cos_le_one _)).trans (le_max_right _ _)
    · exact measurableSet_Icc
  change V = W
  apply compact_probability_eq_of_moments V W M hν hν'
  intro n
  rw [show (∫ e : ℝ, e^n ∂V) = (originTrace (J^n)).re by
    rw [integral_siteEnergyMeasure_continuous _ _ _ (by fun_prop),
      cfc_pow_id (R := ℝ) _ n (diagonalHamiltonian_selfAdjoint α _)]
    simp [J,siteMeanReal,originTrace_apply,origin,lp.inner_single_left]]
  have hw : (∫ e : ℝ, e^n ∂W) = ∫ p, (2*C*Real.cos p)^n ∂freeMomentumMeasure := by
    unfold W freeEnergyMeasure
    exact integral_map (by fun_prop) (by fun_prop)
  rw [hw]
  have h₁ := originTrace_free_binomial α C n
  have h₂ := freeMomentum_integral_binomial C n
  have ht : originTrace (J^n) = ∫ p, ((2*C*Real.cos p : ℝ) : ℂ)^n ∂freeMomentumMeasure := by
    unfold J
    rw [diagonal_zero_restoring]
    exact h₁.trans h₂.symm
  rw [ht]
  simp_rw [← Complex.ofReal_pow]
  rw [integral_complex_ofReal,Complex.ofReal_re]

/-- Exact free-chain value and continuity at the manuscript's label. -/
theorem restoring_zero_count_at_label (α C D x y : ℝ) (n m : ℤ)
    (hC : 0 < C) (hN₀ : 0 < (n : ℝ)+(m : ℝ)*α) (hN₁ : (n : ℝ)+(m : ℝ)*α < 1) :
    let E₀ := rowFreeEnergy (Real.pi*α) (1-n) m.natAbs C 0
    let F := integratedCount (hamiltonian α (restoringHops C D x y 0))
    F E₀ = (n : ℝ)+(m : ℝ)*α ∧ ContinuousAt F E₀ := by
  dsimp only
  let k := labelledPositiveMomentum α n m
  let κ := harmonicMomentum (Real.pi*α) (1-n) m.natAbs m.natAbs
  let E₀ := rowFreeEnergy (Real.pi*α) (1-n) m.natAbs C 0
  have hk := labelledPositiveMomentum_mem α n m hN₀ hN₁
  have hcos : Real.cos κ = Real.cos k := by
    have he := labelled_terminalMomentum_wave α n m 1
    change wave κ 1 = wave (if m ≤ 0 then k else -k) 1 at he
    have hh := congrArg Complex.re he
    simp only [wave,Reflection.phase,Int.cast_one,mul_one,Complex.exp_ofReal_mul_I_re] at hh
    split_ifs at hh <;> simpa only [Real.cos_neg] using hh
  have he : E₀ = 2*C*Real.cos k := by
    unfold E₀
    rw [← show rowFreeEnergy (Real.pi*α) (1-n) m.natAbs (C : ℝ) m.natAbs =
      rowFreeEnergy (Real.pi*α) (1-n) m.natAbs C 0 from
      by simpa only [sub_zero] using rowFreeEnergy_reflect (Real.pi*α) (1-n) m.natAbs C 0]
    unfold rowFreeEnergy
    rw [show Real.cos (harmonicMomentum (Real.pi*α) (1-n) m.natAbs m.natAbs) = Real.cos k from hcos]
  have hF : integratedCount (hamiltonian α (restoringHops C D x y 0)) =
      fun E => (freeEnergyMeasure C).real (Iic E) := by
    funext E
    rw [integratedCount_eq_siteCDF _ (hamiltonian_selfAdjoint α _),restoring_zero_site_measure_eq_free]
  change integratedCount (hamiltonian α (restoringHops C D x y 0)) E₀ = _ ∧
    ContinuousAt (integratedCount (hamiltonian α (restoringHops C D x y 0))) E₀
  rw [hF,he]
  change (freeEnergyMeasure C).real (Iic (2*C*Real.cos k)) = _ ∧ _
  rw [freeEnergyMeasure_count C k hC hk.1 hk.2.le]
  refine ⟨?_,freeEnergyMeasure_count_continuous C k hC hk.1 hk.2⟩
  unfold k labelledPositiveMomentum
  field_simp [Real.pi_ne_zero]
  ring

#print axioms restoring_zero_site_measure_eq_free
#print axioms restoring_zero_count_at_label

/-- Along the manuscript's restoring path there is an actual open
gap at the label N, with the prescribed width asymptotic. -/
theorem weak_restoring_gap_at_label (α : ℝ) (hα : Irrational α) (n m : ℤ)
    (hh : 0 < m.natAbs) (C D x y : ℝ) (hC : 0 < C)
    (hN₀ : 0 < (n : ℝ)+(m : ℝ)*α) (hN₁ : (n : ℝ)+(m : ℝ)*α < 1)
    (hA : (forwardAmplitudeAtEnergy (Real.pi*α) (1-n) m.natAbs C D x y
      (rowFreeEnergy (Real.pi*α) (1-n) m.natAbs C 0)).re ≠ 0) :
    let N := (n : ℝ)+(m : ℝ)*α
    let A := (forwardAmplitudeAtEnergy (Real.pi*α) (1-n) m.natAbs C D x y
      (rowFreeEnergy (Real.pi*α) (1-n) m.natAbs C 0)).re
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ s in 𝓝 (0:ℝ), 0 < s →
      let H := hamiltonian α (restoringHops C D x y s)
      leftEdge H N < rightEdge H N ∧
        |(rightEdge H N-leftEdge H N)-2*|A| *s^m.natAbs| ≤ B*s^(m.natAbs+2) := by
  dsimp only
  obtain ⟨hEq,hCont⟩ := restoring_zero_count_at_label α C D x y n m hC hN₀ hN₁
  simpa only [hEq] using
    weak_restoring_width_at_free_filling α hα n m hh C D x y hC hN₀ hN₁ hA hCont

#print axioms weak_restoring_gap_at_label

end ExtendedHarper
