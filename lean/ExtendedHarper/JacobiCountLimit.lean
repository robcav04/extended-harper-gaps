import ExtendedHarper.JacobiDriftComparison
import ExtendedHarper.JacobiGenericEnergy
import ExtendedHarper.JacobiFiniteEmpirical
import ExtendedHarper.JacobiLabelInputs
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! On uncut phases, finite counts above a generic gap energy
converge, after normalization, to the suspension's winding. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace ExtendedHarper
set_option maxHeartbeats 2200000
local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)

def rowEmpiricalAbove (α : ℝ) (t : Hoppings) (N : ℕ) (E : ℝ) (φ : AddCircle PhasePeriod) : ℝ :=
  (∑ i : Fin N, if E < eastwardCompressedEigenvalues α t N φ i then (1 : ℝ) else 0)/(N : ℝ)

theorem measurable_rowEmpiricalAbove (α : ℝ) (t : Hoppings) (N : ℕ) (E : ℝ) :
    Measurable (rowEmpiricalAbove α t N E) := by
  apply Measurable.div_const
  apply Finset.measurable_sum
  intro i _
  exact Measurable.ite (measurableSet_lt measurable_const
    (continuous_eastwardCompressedEigenvalues α t N i).measurable) measurable_const measurable_const

theorem rowEmpiricalAbove_bounds (α : ℝ) (t : Hoppings) (N : ℕ) (E : ℝ) (φ : AddCircle PhasePeriod) :
    0 ≤ rowEmpiricalAbove α t N E φ ∧ rowEmpiricalAbove α t N E φ ≤ 1 := by
  have hn : ∀ i : Fin N, 0 ≤ (if E < eastwardCompressedEigenvalues α t N φ i then (1 : ℝ) else 0) :=
    fun i => by split <;> norm_num
  constructor
  · exact div_nonneg (Finset.sum_nonneg (fun i _ => hn i)) (by positivity)
  · by_cases h : N = 0
    · simp [rowEmpiricalAbove,h]
    · apply (div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h))).mpr
      rw [one_mul]
      calc
        _ ≤ ∑ _ : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ => by split <;> norm_num
        _ = _ := by simp

private theorem unitPhase_surjective : Function.Surjective unitPhase := by
  intro φ
  obtain ⟨x,hx⟩ := Quotient.exists_rep φ
  refine ⟨x/PhasePeriod,?_⟩
  unfold unitPhase
  rw [show PhasePeriod*(x/PhasePeriod) = x by
    field_simp [show PhasePeriod ≠ 0 from (phasePeriod_pos.out : 0 < PhasePeriod).ne']]
  exact hx

private theorem finite_sturmCount_eq_sum (N : ℕ) (f : Fin N → ℝ) (E : ℝ) :
    (∑ i : Fin N, if E < f i then (1 : ℝ) else 0) = ({i : Fin N | E < f i}.ncard : ℝ) := by
  rw [Set.ncard_eq_toFinset_card' ({i : Fin N | E < f i} : Set (Fin N))]
  simp only [Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,nsmul_eq_mul,mul_one]
  have h : ((Finset.univ : Finset (Fin N)).filter fun i => E < f i) =
      ({i : Fin N | E < f i} : Set (Fin N)).toFinset := by
    ext i
    simp
  rw [h]

private theorem rowEmpiricalAbove_eq_sturm (α : ℝ) (t : Hoppings) (N : ℕ) (E : ℝ) (φ : AddCircle PhasePeriod) :
    rowEmpiricalAbove α t N E φ =
      ({i : Fin N | E < jacobiFiniteEigenvalues (eastwardFiniteBond α t φ)
          (eastwardFiniteSite α t φ) N i}.ncard : ℝ)/(N : ℝ) := by
  unfold rowEmpiricalAbove
  rw [← finite_sturmCount_eq_sum]
  congr 1
  have h := congrArg (fun a : Multiset ℝ => (a.map (fun x => if E < x then (1 : ℝ) else 0)).sum)
    (eastwardCompressedEigenvalues_multiset α t N φ)
  simpa only [Multiset.map_map,Function.comp_def,Finset.sum] using h

theorem ae_tendsto_rowEmpiricalAbove (α : ℝ) (hα : Irrational α) (t : Hoppings)
    (ht : t.east ≠ 0 ∨ t.southeast ≠ 0 ∨ t.northeast ≠ 0)
    (E : ℝ) (hE : (E : ℂ) ∉ spectrum ℂ (hamiltonian α t))
    (hminor : ∀ᵐ φ ∂μ₀, ∀ N,
      jacobiLeadingMinor (eastwardFiniteBond α t φ) (eastwardFiniteSite α t φ) E N ≠ 0) :
    ∃ n m : ℤ, ∀ᵐ φ ∂μ₀, Tendsto (fun N => rowEmpiricalAbove α t N E φ) atTop
      (𝓝 ((n : ℝ)+(m : ℝ)*α)) := by
  obtain ⟨g,hg,hG,n,m,B,hB₀,hB⟩ := eastwardSuspension_drift α hα t E hE
  let ρ := (n : ℝ)+(m : ℝ)*α
  refine ⟨n,m,?_⟩
  filter_upwards [hminor,ae_eastwardOrbit_uncut α t ht] with φ hφ ha
  obtain ⟨x,rfl⟩ := unitPhase_surjective φ
  have hb := eastwardDrift_count_bound α hα t E hE hg hG hB x ha hφ
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (g := fun N : ℕ => (B+2+|ρ|)/(N : ℝ)) (Eventually.of_forall (fun _ => dist_nonneg))
  · filter_upwards [eventually_gt_atTop 0] with N hN
    have hn : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    rw [rowEmpiricalAbove_eq_sturm,Real.dist_eq,div_sub' _,abs_div,abs_of_pos hn] <;> try exact hn.ne'
    exact div_le_div_of_nonneg_right (hb N) hn.le
  · simpa [div_eq_mul_inv,ρ] using
      ((tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (B+2+|ρ|))

theorem tendsto_rowAveragedEmpiricalAbove (α : ℝ) (hα : Irrational α) (t : Hoppings)
    (ht : t.east ≠ 0 ∨ t.southeast ≠ 0 ∨ t.northeast ≠ 0)
    (E : ℝ) (hE : (E : ℂ) ∉ spectrum ℂ (hamiltonian α t))
    (hminor : ∀ᵐ φ ∂μ₀, ∀ N,
      jacobiLeadingMinor (eastwardFiniteBond α t φ) (eastwardFiniteSite α t φ) E N ≠ 0) :
    ∃ n m : ℤ, Tendsto (fun N => ∫ φ, rowEmpiricalAbove α t N E φ ∂μ₀) atTop
      (𝓝 ((n : ℝ)+(m : ℝ)*α)) := by
  obtain ⟨n,m,hlim⟩ := ae_tendsto_rowEmpiricalAbove α hα t ht E hE hminor
  refine ⟨n,m,?_⟩
  have h := tendsto_integral_of_dominated_convergence (fun _ : AddCircle PhasePeriod => (1 : ℝ))
    (fun N => (measurable_rowEmpiricalAbove α t N E).aestronglyMeasurable)
    (integrable_const _) (fun N => Eventually.of_forall fun φ => by
      have hN := rowEmpiricalAbove_bounds α t N E φ
      simpa [Real.norm_of_nonneg hN.1] using hN.2) hlim
  simpa using h

#print axioms ae_tendsto_rowEmpiricalAbove
#print axioms tendsto_rowAveragedEmpiricalAbove
end ExtendedHarper
