import ExtendedHarper.StandingWaveBracketing
import ExtendedHarper.FiniteSquareLimit
import ExtendedHarper.SmoothCutoff

/-! Transporting the integrated count at the moving midpoint back to
its continuous free-row value, using the two count comparisons. -/

noncomputable section

namespace ExtendedHarper

open Filter Topology Set

theorem integratedCount_tendsto_moving_of_free_continuous (α : ℝ)
    (t : ℝ → Hoppings) (e : ℝ → ℝ)
    (hH : ContinuousAt (fun s => hamiltonian α (t s)) 0)
    (he : ContinuousAt e 0)
    (hF : ContinuousAt (integratedCount (hamiltonian α (t 0))) (e 0)) :
    Tendsto (fun s => integratedCount (hamiltonian α (t s)) (e s))
      (𝓝 0) (𝓝 (integratedCount (hamiltonian α (t 0)) (e 0))) := by
  let F := integratedCount (hamiltonian α (t 0))
  let D (s : ℝ) := ‖hamiltonian α (t s) - hamiltonian α (t 0)‖
  have hD : ContinuousAt D 0 := (hH.sub continuousAt_const).norm
  have hD₀ : D 0 = 0 := by simp [D]
  have h₁ : Tendsto (fun s => F (e s-D s)) (𝓝 0) (𝓝 (F (e 0))) := by
    have h := (he.sub hD).tendsto
    change Tendsto (fun s => e s-D s) (𝓝 0) (𝓝 (e 0-D 0)) at h
    rw [hD₀,sub_zero] at h
    exact hF.tendsto.comp h
  have h₂ : Tendsto (fun s => F (e s+D s)) (𝓝 0) (𝓝 (F (e 0))) := by
    have h := (he.add hD).tendsto
    change Tendsto (fun s => e s+D s) (𝓝 0) (𝓝 (e 0+D 0)) at h
    rw [hD₀,add_zero] at h
    exact hF.tendsto.comp h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le h₁ h₂
  · intro s
    have h := integratedCount_le_norm_shift α (t 0) (t s) (e s-D s)
    change F (e s-D s) ≤ _
    rw [norm_sub_rev,show e s-D s+‖hamiltonian α (t s)-hamiltonian α (t 0)‖ = e s by
      change e s-D s+D s = e s
      ring] at h
    exact h
  · intro s
    exact integratedCount_le_norm_shift α (t s) (t 0) (e s)

theorem restoringHamiltonian_continuous (α C D x y : ℝ) :
    Continuous (fun s : ℝ => hamiltonian α (restoringHops C D x y s)) := by
  apply hamiltonian_continuous_of_hoppings
  all_goals unfold restoringHops; fun_prop

/-- If a positive small interval stays in the resolvent, and the
free CDF is continuous at the limiting energy, its count is already
the free limiting count throughout that interval. -/
theorem restoring_count_eq_free_count (α C D x y : ℝ)
    (e : ℝ → ℝ) (he : ContinuousAt e 0)
    (heNear : ∀ᶠ s in 𝓝 (0:ℝ), ContinuousAt e s)
    (hg : ∀ᶠ s in 𝓝 (0:ℝ), 0 < s →
      e s ∉ spectrum ℝ (hamiltonian α (restoringHops C D x y s)))
    (hF : ContinuousAt (integratedCount (hamiltonian α (restoringHops C D x y 0))) (e 0)) :
    ∀ᶠ s in 𝓝 (0:ℝ), 0 < s →
      integratedCount (hamiltonian α (restoringHops C D x y s)) (e s) =
        integratedCount (hamiltonian α (restoringHops C D x y 0)) (e 0) := by
  let H (s : ℝ) := hamiltonian α (restoringHops C D x y s)
  let F (s : ℝ) := integratedCount (H s) (e s)
  have hH : Continuous H := restoringHamiltonian_continuous α C D x y
  have hl : Tendsto F (𝓝 0) (𝓝 (F 0)) :=
    integratedCount_tendsto_moving_of_free_continuous α _ e hH.continuousAt he hF
  obtain ⟨ε,hε,hε'⟩ := Metric.eventually_nhds_iff.mp (hg.and heNear)
  let I := Ioo (0:ℝ) ε
  have hI (s : I) : dist s.val 0 < ε := by
    rw [Real.dist_eq,sub_zero,abs_of_pos s.property.1]
    exact s.property.2
  let M : I := ⟨ε/2,by constructor <;> linarith⟩
  letI : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp (isPreconnected_Ioo)
  have heI : Continuous (fun s : I => e s.val) := continuous_iff_continuousAt.mpr fun s =>
    ((hε' (hI s)).2).comp continuous_subtype_val.continuousAt
  have hconst (s : I) : F s.val = F M.val := by
    apply integratedCount_eq_along_resolvent_path α (hH.comp continuous_subtype_val) heI
      (fun z => hamiltonian_selfAdjoint α _) (fun z => hamiltonian_mem_magneticAlgebra α _) ?_ s M
    intro z
    change e z.val ∉ realSpectrum (hamiltonian α (restoringHops C D x y z.val))
    rw [realSpectrum_eq_real_algebraSpectrum _ (hamiltonian_selfAdjoint α _)]
    exact (hε' (hI z)).1 z.property.1
  have hF_M : F M.val = F 0 := by
    let l := 𝓝[>] (0:ℝ)
    have hlim : Tendsto F l (𝓝 (F 0)) := hl.mono_left nhdsWithin_le_nhds
    have hlim' : Tendsto F l (𝓝 (F M.val)) := by
      refine tendsto_const_nhds.congr' ?_
      have hh : ∀ᶠ s : ℝ in l, s ∈ I := by
        change I ∈ 𝓝[Ioi (0:ℝ)] (0:ℝ)
        have hI' : Ioi (0:ℝ) ∩ Iio ε = I := rfl
        rw [← hI']
        exact inter_mem_nhdsWithin (Ioi (0:ℝ)) (Iio_mem_nhds hε)
      filter_upwards [hh] with s hs
      exact (hconst ⟨s,hs⟩).symm
    exact tendsto_nhds_unique hlim' hlim
  have hh : ∀ᶠ s : ℝ in 𝓝 0, s < ε := Iio_mem_nhds hε
  filter_upwards [hh] with s hs hpos
  exact (hconst ⟨s,hpos,hs⟩).trans hF_M

#print axioms integratedCount_tendsto_moving_of_free_continuous
#print axioms restoring_count_eq_free_count

/-- Once the free-chain count has been computed, the quantified
width for the actual spectral gap identifies the quantile edges
at that exact filling. -/
theorem weak_restoring_width_at_free_filling (α : ℝ) (hα : Irrational α) (n m : ℤ)
    (hh : 0 < m.natAbs) (C D x y : ℝ) (hC : 0 < C)
    (hN₀ : 0 < (n : ℝ)+(m : ℝ)*α) (hN₁ : (n : ℝ)+(m : ℝ)*α < 1)
    (hA : (forwardAmplitudeAtEnergy (Real.pi*α) (1-n) m.natAbs C D x y
      (rowFreeEnergy (Real.pi*α) (1-n) m.natAbs C 0)).re ≠ 0)
    (hF : ContinuousAt (integratedCount (hamiltonian α (restoringHops C D x y 0)))
      (rowFreeEnergy (Real.pi*α) (1-n) m.natAbs C 0)) :
    let E₀ := rowFreeEnergy (Real.pi*α) (1-n) m.natAbs C 0
    let A := (forwardAmplitudeAtEnergy (Real.pi*α) (1-n) m.natAbs C D x y E₀).re
    let N := integratedCount (hamiltonian α (restoringHops C D x y 0)) E₀
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ s in 𝓝 (0:ℝ), 0 < s →
      let H := hamiltonian α (restoringHops C D x y s)
      leftEdge H N < rightEdge H N ∧
        |(rightEdge H N-leftEdge H N)-2*|A| *s^m.natAbs| ≤ B*s^(m.natAbs+2) := by
  dsimp only
  let E₀ := rowFreeEnergy (Real.pi*α) (1-n) m.natAbs C 0
  let N := integratedCount (hamiltonian α (restoringHops C D x y 0)) E₀
  obtain ⟨Ef,Eg,hf₀,hg₀,hfAn,hgAn,_,_,B,hB,hGap⟩ :=
    weak_restoring_gap_width α hα n m hh C D x y hC hN₀ hN₁ hA
  let e (s : ℝ) := (Ef s+Eg s)/2
  have he₀ : e 0 = E₀ := by dsimp [e]; rw [hf₀,hg₀]; ring
  have he : ContinuousAt e 0 := (hfAn.continuousAt.add hgAn.continuousAt).div_const 2
  have heNear : ∀ᶠ s in 𝓝 (0:ℝ), ContinuousAt e s := by
    filter_upwards [hfAn.eventually_continuousAt,hgAn.eventually_continuousAt] with s hs ht
    exact (hs.add ht).div_const 2
  have hhGap : ∀ᶠ s in 𝓝 (0:ℝ), 0 < s →
      e s ∉ spectrum ℝ (hamiltonian α (restoringHops C D x y s)) := by
    filter_upwards [hGap] with s hs hpos
    obtain ⟨l,r,_,_,hl,hr,hNo,_⟩ := hs hpos
    exact hNo (e s) ⟨hl,hr⟩
  have hF' : ContinuousAt (integratedCount (hamiltonian α (restoringHops C D x y 0))) (e 0) :=
    he₀.symm ▸ hF
  have hc := restoring_count_eq_free_count α C D x y e he heNear hhGap hF'
  refine ⟨B,hB,?_⟩
  filter_upwards [hc,hGap] with s hcs hgs hs
  let t := restoringHops C D x y s
  let H := hamiltonian α t
  have hcount : integratedCount H (e s) = N := by simpa only [he₀,N] using hcs hs
  obtain ⟨l,r,hl,hr,hle,hre,hNo,hW⟩ := hgs hs
  have hBounded : BoundedGap H l r := by
    refine ⟨hle.trans hre,?_,?_,?_⟩
    · rwa [realSpectrum_eq_real_algebraSpectrum _ (hamiltonian_selfAdjoint α t)]
    · rwa [realSpectrum_eq_real_algebraSpectrum _ (hamiltonian_selfAdjoint α t)]
    · intro z h₁ h₂
      rw [realSpectrum_eq_real_algebraSpectrum _ (hamiltonian_selfAdjoint α t)]
      exact hNo z ⟨h₁,h₂⟩
  obtain ⟨_,_,hL,hR⟩ := boundedGap_eq_edges α t hBounded hle hre
  rw [show integratedCount (hamiltonian α t) ((Ef s+Eg s)/2) = N from hcount] at hL hR
  change leftEdge H N < rightEdge H N ∧ _
  rw [← hL,← hR]
  exact ⟨hle.trans hre,hW⟩

#print axioms weak_restoring_width_at_free_filling

end ExtendedHarper
