import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FunProp
import ExtendedHarper.HarmonicSchur
import ExtendedHarper.RestoringLayerStack
import ExtendedHarper.JacobiPhase

/-! Identities for the harmonic momenta of §3.1 (the midpoint step and the small distant
detunings) and for the layer stack of §2.2. -/

noncomputable section

namespace ExtendedHarper

open Set

/-- The marked angle is the midpoint of the two resonant momenta
on either side of one forward step. -/
theorem harmonic_step_midpoint (w : ℝ) (R : ℤ) (h j : ℕ) :
    (harmonicMomentum w R h (j : ℤ) + harmonicMomentum w R h ((j : ℤ)+1))/2 =
      Reflection.midpointAngle w R h j := by
  unfold harmonicMomentum Reflection.midpointAngle
  push_cast
  ring

/-- Each splitting of a layer character contributes one cosine, once for
each chain spacing crossed by an arbitrary planar bond. -/
theorem layerStack_hop_character (κ : ℝ) (v : Site) (f : Plane) (j : ℤ) :
    restoringLayerSplits (restoringChainSpacings v)
        (fun i => stackLayerCharacter κ i • f) j =
      stackLayerCharacter κ j •
        (((Real.cos κ : ℝ) : ℂ) ^ restoringChainSpacings v • f) :=
  by simpa only [smul_smul] using restoringLayerSplits_character κ (restoringChainSpacings v) f j

/-- The log-strength derivative of an arbitrary splitting-weighted hopping
amplitude multiplies it by its number of chain spacings. -/
theorem layerStack_hop_log_deriv (v : Site) (amplitude ℓ : ℝ) :
    HasDerivAt (fun u : ℝ => (Real.exp u)^restoringChainSpacings v * amplitude)
      ((restoringChainSpacings v : ℝ) *
        ((Real.exp ℓ)^restoringChainSpacings v * amplitude)) ℓ := by
  let d := restoringChainSpacings v
  change HasDerivAt (fun u : ℝ => (Real.exp u)^d * amplitude)
    ((d : ℝ) * ((Real.exp ℓ)^d * amplitude)) ℓ
  convert ((Real.hasDerivAt_exp ℓ).pow d).mul_const amplitude using 1
  cases d with
  | zero => simp
  | succ d =>
    simp only [Nat.succ_sub_one, pow_succ]
    ring

private theorem denseRange_longitudinalRotation_of_irrational (α : ℝ) (hα : Irrational α) :
    DenseRange (longitudinalRotation α) := by
  have hp : 2 * Real.pi ≠ 0 := by positivity
  have h : Irrational ((2 * Real.pi * α) / PhasePeriod) := by
    convert hα using 1
    change (2 * Real.pi * α) / (2 * Real.pi) = α
    field_simp
  have hd := AddCircle.denseRange_zsmul_coe_iff.mpr h
  convert hd using 1
  ext m
  unfold longitudinalRotation
  rw [← QuotientAddGroup.mk_zsmul]
  congr 1
  rw [zsmul_eq_mul]
  ring

/-- There is no uniform positive free-detuning bound outside any finite
harmonic box. This uses density of the irrational rotation and the fact
that the continuous detuning takes an interval of values near zero. -/
theorem harmonic_small_distant_detuning (α : ℝ) (hα : Irrational α)
    (R : ℤ) (h : ℕ) (C : ℝ) (hC : 0 < C) (box : Finset ℤ) (ε : ℝ) (hε : 0 < ε) :
    ∃ ν : ℤ, ν ∉ box ∧
      0 < |rowFreeEnergy (Real.pi*α) R h C 0-rowFreeEnergy (Real.pi*α) R h C ν| ∧
      |rowFreeEnergy (Real.pi*α) R h C 0-rowFreeEnergy (Real.pi*α) R h C ν| < ε := by
  letI : Fact (0 < PhasePeriod) := phasePeriod_pos
  let k := harmonicMomentum (Real.pi*α) R h 0
  let E := rowFreeEnergy (Real.pi*α) R h C 0
  let hop : Hoppings := ⟨0,C,0,0⟩
  let P : ℤ → AddCircle PhasePeriod :=
    fun ν => (k : AddCircle PhasePeriod)+longitudinalRotation α ν
  let D : AddCircle PhasePeriod → ℝ := fun φ => |E-eastwardSiteEnergy α hop φ 0|
  have hP (ν : ℤ) : P ν =
      (harmonicMomentum (Real.pi*α) R h ν : AddCircle PhasePeriod) := by
    unfold P longitudinalRotation
    rw [← QuotientAddGroup.mk_add]
    congr 1
    dsimp [k, harmonicMomentum]
    push_cast
    ring
  have hDense : DenseRange P := by
    have hs : Function.Surjective
        (fun x : AddCircle PhasePeriod => (k : AddCircle PhasePeriod)+x) :=
      fun y => ⟨y-(k : AddCircle PhasePeriod), by abel⟩
    have hc : Continuous (fun x : AddCircle PhasePeriod => (k : AddCircle PhasePeriod)+x) := by fun_prop
    exact hs.denseRange.comp (denseRange_longitudinalRotation_of_irrational α hα) hc
  have hD : Continuous D := by
    unfold D eastwardSiteEnergy eastwardWeight
    exact (continuous_const.sub (continuous_const.mul
      (Complex.continuous_re.comp
        (continuous_const.mul (fourier (1 : ℤ)).continuous)))).abs
  have hDν (ν : ℤ) :
      D (P ν) =
        |E-rowFreeEnergy (Real.pi*α) R h C ν| := by
    rw [hP]
    dsimp [D]
    rw [eastwardSiteEnergy_at_angle]
    simp [rowFreeEnergy, hop]
  have h0 : 0 ∈ Set.range D := by
    refine ⟨P 0, ?_⟩
    rw [hDν]
    simp [E]
  have hpos : ∃ b ∈ Set.range D, 0 < b := by
    by_cases hs : 0 ≤ E
    · refine ⟨D (Real.pi : AddCircle PhasePeriod), ⟨_,rfl⟩, ?_⟩
      dsimp [D]
      rw [eastwardSiteEnergy_at_angle]
      simp only [hop, Int.cast_zero, mul_zero, zero_mul, add_zero, Real.cos_pi]
      exact abs_pos.mpr (by linarith)
    · refine ⟨D (0 : AddCircle PhasePeriod), ⟨_,rfl⟩, ?_⟩
      change 0 < |E-eastwardSiteEnergy α hop ((0 : ℝ) : AddCircle PhasePeriod) 0|
      rw [eastwardSiteEnergy_at_angle α 0 hop 0]
      simp only [hop, Int.cast_zero, mul_zero, zero_mul, add_zero, Real.cos_zero]
      exact abs_pos.mpr (by linarith)
  obtain ⟨b,hb,hbpos⟩ := hpos
  let V : Set ℝ := (D ∘ P) '' (box : Set ℤ)
  have hV : V.Finite := box.finite_toSet.image _
  let S : Set ℝ := V ∪ ((Ioi 0 ∩ Iio ε)ᶜ)
  have hS : IsClosed S := hV.isClosed.union (isOpen_Ioi.inter isOpen_Iio).isClosed_compl
  by_contra hfail
  have hsub : Set.range (D ∘ P) ⊆ S := by
    rintro _ ⟨ν,rfl⟩
    by_cases hν : ν ∈ box
    · exact Or.inl ⟨ν,hν,rfl⟩
    · right
      rintro ⟨hp, hlt⟩
      change 0 < D (P ν) at hp
      change D (P ν) < ε at hlt
      rw [hDν] at hp hlt
      exact hfail ⟨ν,hν,hp,hlt⟩
  have hpre : Set.range P ⊆ D ⁻¹' S := by
    rintro _ ⟨ν,rfl⟩
    exact hsub ⟨ν,rfl⟩
  have hcl : closure (Set.range P) ⊆ D ⁻¹' S :=
    ((hS.preimage hD).closure_subset_iff).mpr hpre
  rw [hDense.closure_range] at hcl
  have hI : Ioo 0 (min b ε) ⊆ V := by
    intro z hz
    have hzb : z ≤ b := hz.2.le.trans (min_le_left _ _)
    have hze : z < ε := hz.2.trans_le (min_le_right _ _)
    obtain ⟨φ,rfl⟩ :=
      (isConnected_range hD).Icc_subset h0 hb ⟨hz.1.le,hzb⟩
    exact (hcl (mem_univ φ)).resolve_right (fun hnot => hnot ⟨hz.1,hze⟩)
  exact (Set.Ioo_infinite (lt_min hbpos hε)) (hV.subset hI)

end ExtendedHarper

