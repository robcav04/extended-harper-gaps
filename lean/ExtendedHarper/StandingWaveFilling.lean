import Mathlib.Topology.LocallyConstant.Basic
import ExtendedHarper.StandingWaveResolvent
import ExtendedHarper.DiagonalSpectrum
import ExtendedHarper.FiniteSquareLimit
import ExtendedHarper.MovingFermiCount

/-! Proposition 3.3, Step 5: the filling at the moving centre of the weak gap is the
free filling. For positive strength the stability of the filling keeps it constant while
the energy stays in the resolvent set; as `s → 0`, norm convergence of the Hamiltonians
gives weak convergence of the site spectral probabilities through the continuous
calculus. -/

noncomputable section

namespace ExtendedHarper

open Filter Topology Set

/-- Step 5 of Proposition 3.3. Norm convergence `H_s → H_0` gives weak
convergence of the site spectral probabilities through the continuous
functional calculus: the site means of the continuous cutoffs `countCutoff`
converge. For fixed energies `E₀ ± ρ` on either side of the limit energy,
the filling at the moving energy lies between the fillings at these energies,
and continuity of the limiting distribution at `E₀` identifies the limit. -/
theorem integratedCount_tendsto_moving_of_free_continuous (α : ℝ)
    (t : ℝ → Hoppings) (e : ℝ → ℝ)
    (hH : ContinuousAt (fun s => hamiltonian α (t s)) 0)
    (he : ContinuousAt e 0)
    (hF : ContinuousAt (integratedCount (hamiltonian α (t 0))) (e 0)) :
    Tendsto (fun s => integratedCount (hamiltonian α (t s)) (e s))
      (𝓝 0) (𝓝 (integratedCount (hamiltonian α (t 0)) (e 0))) := by
  let H := fun s => hamiltonian α (t s)
  have hsa (s : ℝ) : IsSelfAdjoint (H s) := hamiltonian_selfAdjoint α (t s)
  let F := integratedCount (H 0)
  let E₀ := e 0
  -- the site mean of a continuous cutoff of `H s`
  let T (s E : ℝ) (k : ℕ) : ℝ := (inner ℂ origin (cfc (countCutoff E k) (H s) origin)).re
  have hTint (s E : ℝ) (k : ℕ) :
      T s E k = ∫ x, countCutoff E k x ∂siteEnergyMeasure (H s) (hsa s) :=
    (integral_siteEnergyMeasure_continuous (H s) (hsa s) _ (continuous_countCutoff E k)).symm
  -- weak convergence, tested on one cutoff
  have hT (E : ℝ) (k : ℕ) : Tendsto (fun s => T s E k) (𝓝 0) (𝓝 (T 0 E k)) := by
    have hc := tendsto_cutoff hH (Eventually.of_forall hsa) (hsa 0) E k
    have hm : Continuous (fun A : PlaneOperator => (inner ℂ origin (A origin)).re) :=
      Complex.continuous_re.comp (continuous_const.inner
        (ContinuousLinearMap.apply ℂ Plane origin).continuous)
    exact (hm.tendsto _).comp hc
  -- the filling is at most each cutoff mean
  have hle (s E : ℝ) (k : ℕ) : integratedCount (H s) E ≤ T s E k := by
    unfold integratedCount
    refine ciInf_le ⟨0, ?_⟩ k
    rintro _ ⟨j, rfl⟩
    change 0 ≤ T s E j
    rw [hTint]
    exact MeasureTheory.integral_nonneg fun x => countCutoff_nonneg E j x
  -- a cutoff mean is at most the filling one cutoff width further up
  have hge (s E : ℝ) (k : ℕ) : T s E k ≤ integratedCount (H s) (E + 1/((k : ℝ)+1)) := by
    rw [hTint, integratedCount_eq_siteCDF (H s) (hsa s)]
    let ν := siteEnergyMeasure (H s) (hsa s)
    have hind : ∫ x, (Set.Iic (E + 1/((k : ℝ)+1))).indicator (fun _ => (1 : ℝ)) x ∂ν =
        ν.real (Set.Iic (E + 1/((k : ℝ)+1))) := by
      rw [MeasureTheory.integral_indicator measurableSet_Iic]
      simp [MeasureTheory.Measure.real_def]
    rw [← hind]
    apply MeasureTheory.integral_mono_of_nonneg
    · exact Filter.Eventually.of_forall fun x => countCutoff_nonneg E k x
    · exact (MeasureTheory.integrable_const (1 : ℝ)).indicator measurableSet_Iic
    · refine Filter.Eventually.of_forall fun x => ?_
      by_cases hx : x ∈ Set.Iic (E + 1/((k : ℝ)+1))
      · rw [Set.indicator_of_mem hx]
        exact countCutoff_le_one E k x
      · rw [Set.indicator_of_notMem hx]
        have hk : (0 : ℝ) < (k : ℝ)+1 := by positivity
        have hx' : E + 1/((k : ℝ)+1) < x := lt_of_not_ge hx
        rw [countCutoff_eq_zero_of_mul_ge_one]
        have h1 : 1/((k : ℝ)+1) < x - E := by linarith
        have h2 := (div_lt_iff₀ hk).mp h1
        nlinarith
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp hF (ε/2) (half_pos hε)
  obtain ⟨k, hk⟩ := exists_nat_gt (3/δ)
  let ρ : ℝ := 1/((k : ℝ)+1)
  have hρ : 0 < ρ := by positivity
  have hρδ : 2*ρ < δ := by
    have hk1 : (0 : ℝ) < (k : ℝ)+1 := by positivity
    have : 3 < δ*((k : ℝ)+1) := by
      have h3 := (div_lt_iff₀ hδ).mp hk
      nlinarith
    change 2*(1/((k : ℝ)+1)) < δ
    rw [show 2*(1/((k : ℝ)+1)) = 2/((k : ℝ)+1) by ring, div_lt_iff₀ hk1]
    linarith
  have hup : |F (E₀+2*ρ) - F E₀| < ε/2 := by
    apply hcont
    rw [Real.dist_eq, show E₀+2*ρ-E₀ = 2*ρ by ring, abs_of_pos (by positivity)]
    exact hρδ
  have hdown : |F (E₀-2*ρ) - F E₀| < ε/2 := by
    apply hcont
    rw [Real.dist_eq, show E₀-2*ρ-E₀ = -(2*ρ) by ring, abs_neg, abs_of_pos (by positivity)]
    exact hρδ
  have hT0up : T 0 (E₀+ρ) k ≤ F (E₀+2*ρ) := by
    have h := hge 0 (E₀+ρ) k
    rwa [show E₀+ρ+1/((k : ℝ)+1) = E₀+2*ρ by dsimp [ρ]; ring] at h
  have hT0down : F (E₀-2*ρ) ≤ T 0 (E₀-2*ρ) k := hle 0 (E₀-2*ρ) k
  have hU := (hT (E₀+ρ) k).eventually (Iio_mem_nhds (show T 0 (E₀+ρ) k < F E₀ + ε by
    have := (abs_lt.mp hup).2
    linarith))
  have hL := (hT (E₀-2*ρ) k).eventually (Ioi_mem_nhds (show F E₀ - ε < T 0 (E₀-2*ρ) k by
    have := (abs_lt.mp hdown).1
    linarith))
  have heU := he.eventually (Iio_mem_nhds (show e 0 < E₀ + ρ by linarith))
  have heL := he.eventually (Ioi_mem_nhds (show E₀ - ρ < e 0 by linarith))
  filter_upwards [hU, hL, heU, heL] with s hsU hsL hesU hesL
  have hmono := integratedCount_mono (H s) (hsa s)
  have h₁ : integratedCount (H s) (e s) ≤ T s (E₀+ρ) k :=
    (hmono (le_of_lt hesU)).trans (hle s (E₀+ρ) k)
  have h₂ : T s (E₀-2*ρ) k ≤ integratedCount (H s) (e s) := by
    have h := hge s (E₀-2*ρ) k
    rw [show E₀-2*ρ+1/((k : ℝ)+1) = E₀-ρ by dsimp [ρ]; ring] at h
    exact h.trans (hmono (le_of_lt hesL))
  rw [Real.dist_eq, abs_lt]
  change integratedCount (H s) (e s) - F E₀ > -ε ∧ integratedCount (H s) (e s) - F E₀ < ε
  constructor
  · have := lt_of_lt_of_le hsL h₂
    linarith
  · have := lt_of_le_of_lt h₁ hsU
    linarith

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
    apply integratedCount_eq_along_resolvent_path_kato α (hH.comp continuous_subtype_val) heI
      (fun z => hamiltonian_selfAdjoint α _) (fun z => hamiltonian_mem_magneticAlgebra α _) ?_ s M
    intro z
    change e z.val ∉ realSpectrum (H z.val)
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

end ExtendedHarper
