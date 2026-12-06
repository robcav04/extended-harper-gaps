import ExtendedHarper.CircleCutRecurrence
import ExtendedHarper.ContinuousCircleDFZSuspend
import ExtendedHarper.ContinuousCircleNoCutOscillation
import ExtendedHarper.ContinuousCircleJacobiIDS

/-! DFZ Case 1 for continuous phase-circle sampling: choose an uncut
orbit, compare the fixed-energy Sturm count with the lifted suspension,
and identify its normalized limit with the integrated density of states. -/

noncomputable section
namespace ExtendedHarper
open Filter Topology MeasureTheory Set
local notation "𝕋" => AddCircle PhasePeriod
local notation "𝕋₁" => AddCircle (1 : ℝ)
local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)

theorem dfz_unitPhase_surjective : Function.Surjective unitPhase := by
  intro φ
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective φ
  refine ⟨x/PhasePeriod,?_⟩
  unfold unitPhase
  congr 1
  have h : PhasePeriod ≠ 0 := phasePeriod_pos.out.ne'
  field_simp

theorem fourier_continuousCircleDFZSuspend_local (α : ℝ) (a b : C(𝕋,ℝ)) (E : ℝ)
    (ha : ∀ φ, 0 ≤ a φ)
    (hE : ∀ φ, (E : ℂ) ∉ spectrum ℂ (continuousCircleJacobi α a b φ))
    (x : ℝ) (j : ℤ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    fourier 1 (continuousCircleDFZSuspend α a b E ha hE (x,(j : ℝ)+u)) =
      continuousCircleDFZLocalValue α a b E (unitPhase x+longitudinalRotation α j,u) := by
  unfold continuousCircleDFZSuspend
  rw [circleSuspensionExtend_on_strip α _ (continuousCircleDFZStrip_seam α a b E ha hE) j _
    (show (j : ℝ)+u ∈ Icc (j : ℝ) ((j : ℝ)+1) from by
      exact ⟨by linarith [hu.1],by linarith [hu.2]⟩)]
  simp only [add_sub_cancel_left]
  rw [fourier_continuousCircleDFZStrip α a b E ha hE _ hu, dfz_unitPhase_longitudinal]

theorem dfz_continuousCircle_case_one (α : ℝ) (hα : Irrational α) (a b : C(𝕋,ℝ))
    (ha : ∀ φ, 0 ≤ a φ) (hcut : μ₀ {φ | a φ = 0} = 0) (E : ℝ)
    (hE₀ : (E : ℂ) ∉ spectrum ℂ (continuousCircleJacobi α a b 0)) :
    ∃ n m : ℤ, continuousCircleIDS α a b E = (n : ℝ)+(m : ℝ)*α := by
  have hE (φ : 𝕋) : (E : ℂ) ∉ spectrum ℂ (continuousCircleJacobi α a b φ) := by
    rwa [continuousCircleJacobi_spectrum_eq α hα a b φ 0]
  obtain ⟨g,hgc,hproj,n,m,B,hBpos,hB⟩ := continuousCircleDFZSuspend_drift α a b E ha hE
  obtain ⟨φ,huncut⟩ := (phaseCircle_ae_orbit_avoids_null α hcut).exists
  obtain ⟨x,rfl⟩ := dfz_unitPhase_surjective φ
  have hapos (j : ℤ) : 0 < continuousCircleSample α a (unitPhase x) j :=
    (ha _).lt_of_ne (Ne.symm (huncut j))
  have hg : Continuous (fun t : ℝ => g (x,t)) := hgc.comp (continuous_const.prodMk continuous_id)
  have hG (j : ℕ) (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      fourier 1 (g (x,(j : ℝ)+u) : 𝕋₁) =
        continuousCircleDFZLocalValue α a b E (unitPhase x+longitudinalRotation α (j : ℤ),u) := by
    rw [hproj]
    simpa only [Int.cast_natCast] using
      fourier_continuousCircleDFZSuspend_local α a b E ha hE x (j : ℤ) hu
  obtain ⟨L,hL,hn⟩ := continuousCircleDrift_exists_cofinal α a b E hE (unitPhase x)
    (g := fun t => g (x,t)) hg hG (hB x) hapos
  have hlim := (tendsto_continuousCircleEmpiricalAbove_of_resolvent α hα a b (unitPhase x) E hE₀).comp hL
  simp only [Function.comp_def,continuousCircleEmpiricalAbove_eq_sturm] at hlim
  have h := tendsto_nhds_unique hn hlim
  refine ⟨1-n,-m,?_⟩
  push_cast
  linarith only [h]

#print axioms dfz_continuousCircle_case_one
end ExtendedHarper
