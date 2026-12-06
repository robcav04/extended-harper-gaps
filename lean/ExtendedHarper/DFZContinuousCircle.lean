import ExtendedHarper.ContinuousCircleDFZCaseTwo
import ExtendedHarper.ContinuousCircleDFZCutIncrement

/-! DFZ Corollary 1.3 in one frequency, with arbitrary continuous
nonnegative off-diagonal and real diagonal samplers. In particular no
restriction is put on the phase measure of the zeros of the bond. -/

noncomputable section
namespace ExtendedHarper
open Filter MeasureTheory Set Topology
local notation "𝕋" => AddCircle PhasePeriod
local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)

/-- The positive-measure-cut branch uses the exact DFZ winding count in
each individual block, then the actual pointwise finite IDS. -/
theorem dfz_continuousCircle_case_two (α : ℝ) (hα : Irrational α) (a b : C(𝕋,ℝ))
    (ha : ∀ φ, 0 ≤ a φ) (hcut : μ₀ {φ | a φ = 0} ≠ 0) (E : ℝ)
    (hE₀ : (E : ℂ) ∉ spectrum ℂ (continuousCircleJacobi α a b 0)) :
    ∃ n m : ℤ, continuousCircleIDS α a b E = (n : ℝ)+(m : ℝ)*α := by
  have hE (φ : 𝕋) : (E : ℂ) ∉ spectrum ℂ (continuousCircleJacobi α a b φ) := by
    rwa [continuousCircleJacobi_spectrum_eq α hα a b φ 0]
  have hsm : MeasurableSet {φ | a φ = 0} := (isClosed_eq a.continuous continuous_const).measurableSet
  obtain ⟨φ,c,h0,hmono,hcuts,hinternal⟩ := irrationalPhaseCircle_exists_cutBlocks α hα a hsm hcut
  obtain ⟨x,rfl⟩ := dfz_unitPhase_surjective φ
  obtain ⟨g,hg,hproj,n₀,m₀,B,hBpos,hB⟩ := continuousCircleDFZSuspend_drift α a b E ha hE
  let A (j : ℤ) := continuousCircleSample α a (unitPhase x) j
  let D (j : ℤ) := continuousCircleSample α b (unitPhase x) j
  have hblock (i : ℕ) : g (x,c (i+1))-g (x,c i) =
      (dfzFiniteAboveCount
        (jacobiCutShift (c i) (fun j : ℕ => A (j : ℤ)))
        (jacobiCutShift (c i) (fun j : ℕ => D (j : ℤ)))
        E (c (i+1)-c i) : ℝ) := by
    let k := c i
    let n := c (i+1)-k-1
    have hlt : k < c (i+1) := hmono (Nat.lt_succ_self i)
    have hlen : n+1 = c (i+1)-k := by dsimp [n]; omega
    have hsum : k+(n+1) = c (i+1) := by omega
    have hleft : A ((k : ℤ)-1) = 0 := hcuts i
    have hright : A ((k : ℤ)+(n : ℤ)) = 0 := by
      have h : (k : ℤ)+(n : ℤ) = (c (i+1) : ℤ)-1 := by omega
      rw [h]
      exact hcuts (i+1)
    have hi (j : ℤ) (hj : 0 ≤ j) (hjn : j < (n : ℤ)) : 0 < A ((k : ℤ)+j) := by
      let w := Int.toNat j
      have hw : (w : ℤ) = j := Int.toNat_of_nonneg hj
      have hwi : w < n := by omega
      have hne : a (unitPhase x+longitudinalRotation α ((k+w : ℕ) : ℤ)) ≠ 0 :=
        hinternal i (k+w) (Nat.le_add_right ..) (by omega)
      have he : ((k+w : ℕ) : ℤ) = (k : ℤ)+j := by omega
      rw [he] at hne
      exact (ha _).lt_of_ne hne.symm
    have h := continuousCircleDFZ_cut_increment_eq_count_of_gap α a b E ha hE
      g hg hproj x k n hleft hright hi
    have ht : (c (i+1) : ℝ) = (k : ℝ)+(n : ℝ)+1 := by
      rw [← hsum]
      push_cast
      ring
    change g (x,c (i+1))-g (x,k) = (dfzFiniteAboveCount
      (jacobiCutShift k (fun j : ℕ => A (j : ℤ)))
      (jacobiCutShift k (fun j : ℕ => D (j : ℤ))) E (c (i+1)-k) : ℝ)
    rw [ht,← hlen]
    have hA : jacobiCutShift k (fun j : ℕ => A (j : ℤ)) = (fun j : ℕ => A ((k : ℤ)+(j : ℤ))) := by
      funext j
      change A ((k+j : ℕ) : ℤ) = _
      rw [Nat.cast_add]
    have hD : jacobiCutShift k (fun j : ℕ => D (j : ℤ)) = (fun j : ℕ => D ((k : ℤ)+(j : ℤ))) := by
      funext j
      change D ((k+j : ℕ) : ℤ) = _
      rw [Nat.cast_add]
    rw [dfzFiniteAboveCount,hA,hD]
    exact h
  have he := dfz_cut_block_limit α hα a b E hE₀ (unitPhase x) c h0 hmono hcuts
    (fun t => g (x,t)) (hB x) hblock
  refine ⟨1-n₀,-m₀,?_⟩
  push_cast
  linarith only [he]

/-- One-frequency DFZ Corollary 1.3: arbitrary nonnegative continuous
bond sampling, including the full positive-measure cut case. -/
theorem dfz_corollary_1_3_continuous_circle (α : ℝ) (hα : Irrational α) (a b : C(𝕋,ℝ))
    (ha : ∀ φ, 0 ≤ a φ) (E : ℝ)
    (hE : (E : ℂ) ∉ spectrum ℂ (continuousCircleJacobi α a b 0)) :
    ∃ n m : ℤ, continuousCircleIDS α a b E = (n : ℝ)+(m : ℝ)*α := by
  by_cases hcut : μ₀ {φ | a φ = 0} = 0
  · exact dfz_continuousCircle_case_one α hα a b ha hcut E hE
  · exact dfz_continuousCircle_case_two α hα a b ha hcut E hE

#print axioms dfz_continuousCircle_case_two
#print axioms dfz_corollary_1_3_continuous_circle
end ExtendedHarper
