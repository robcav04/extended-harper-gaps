import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecificLimits.Basic
import ExtendedHarper.TrialForce

/-! Orthogonality of finitely many distinct unit harmonics in a growing interval mean,
used for the endpoint cut-off waves of Proposition A.1. -/

noncomputable section
open Filter Topology Finset Set
open scoped BigOperators ComplexConjugate
namespace ExtendedHarper

private theorem geometric_mean_zero (z : ℂ) (hz : ‖z‖ = 1) (hne : z ≠ 1) :
    Tendsto (fun n : ℕ => (∑ j ∈ range n, z^j)/(n : ℂ)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hn : ∀ n : ℕ, ‖(∑ j ∈ range n, z^j)/(n : ℂ)‖ ≤ (2/‖z-1‖)/(n : ℝ) := by
    intro n
    rw [geom_sum_eq hne, norm_div,norm_div, Complex.norm_natCast]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply div_le_div_of_nonneg_right _ (norm_nonneg _)
    calc
      ‖z^n-1‖ ≤ ‖z^n‖+‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by simp [norm_pow,hz]; norm_num
  have ht : Tendsto (fun n : ℕ => (2/‖z-1‖)/(n : ℝ)) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop _
  exact squeeze_zero (fun _ => norm_nonneg _) hn ht

private theorem unit_character_mul_conj (z : ℂ) (hz : ‖z‖ = 1) :
    z * conj z = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow, Complex.ofReal_one]

private theorem harmonic_pair_mean {ι : Type*} [DecidableEq ι] (z a : ι → ℂ)
    (hz : ∀ i, ‖z i‖ = 1) (hi : Function.Injective z) (i l : ι) :
    Tendsto (fun n : ℕ => (∑ j ∈ range n,
      ((a i * conj (a l)) * (z i * conj (z l))^j))/(n : ℂ)) atTop
      (𝓝 (if i = l then a i * conj (a l) else 0)) := by
  classical
  by_cases h : i = l
  · subst l
    rw [if_pos rfl]
    apply Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
    simp [unit_character_mul_conj _ (hz i), hn, Finset.sum_const, nsmul_eq_mul,
      mul_comm (n : ℂ)]
  · rw [if_neg h]
    have hunit : ‖z i*conj (z l)‖ = 1 := by simp [norm_mul,Complex.norm_conj,hz]
    have hne : z i*conj (z l) ≠ 1 := by
      intro hh
      have he : z i = z l := by
        calc
          z i = z i*(z l*conj (z l)) := by rw [unit_character_mul_conj _ (hz l),mul_one]
          _ = (z i*conj (z l))*z l := by ring
          _ = z l := by rw [hh,one_mul]
      exact h (hi he)
    have ht := (geometric_mean_zero _ hunit hne).const_mul (a i * conj (a l))
    simp only [mul_zero] at ht
    convert ht using 1
    ext n
    rw [← mul_div_assoc, Finset.mul_sum]

/-- Pairwise distinct unit frequencies are orthogonal in the large-interval
mean. A carrier with modulus one contributes one to the limiting mean. -/
theorem finite_harmonic_mean_square {ι : Type*} [Fintype ι]
    (z a : ι → ℂ) (hz : ∀ i, ‖z i‖ = 1) (hi : Function.Injective z) :
    Tendsto (fun n : ℕ => (∑ j ∈ range n, ‖∑ i, a i*(z i)^j‖^2)/(n : ℝ)) atTop
      (𝓝 (∑ i, ‖a i‖^2)) := by
  classical
  have h := tendsto_finset_sum (s := (univ : Finset ι)) fun i _ =>
    tendsto_finset_sum (s := (univ : Finset ι)) fun l _ => harmonic_pair_mean z a hz hi i l
  have hs : (∑ i : ι, ∑ l : ι, if i = l then a i * conj (a l) else 0) =
      ∑ i : ι, a i * conj (a i) := by
    apply Finset.sum_congr rfl
    intro i _
    simp
  rw [hs] at h
  have hre := Complex.continuous_re.continuousAt.tendsto.comp h
  have hc (w : ℂ) : (w*conj w).re = ‖w‖^2 := by rw [Complex.mul_conj,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  simp only [Complex.re_sum,hc] at hre
  convert hre using 1
  ext n
  -- Move both finite sums back inside each empirical norm square.
  simp only [Function.comp_apply]
  have hm : (∑ j ∈ range n, ((‖∑ i, a i * z i ^ j‖^2 : ℝ) : ℂ)) / (n : ℂ) =
      ∑ i, ∑ l, (∑ j ∈ range n, (a i * conj (a l)) * (z i * conj (z l)) ^ j) / (n : ℂ) := by
    simp_rw [← Finset.sum_div]
    congr 1
    calc
      _ = ∑ j ∈ range n, ∑ i, ∑ l, (a i * conj (a l)) * (z i * conj (z l)) ^ j := by
        apply Finset.sum_congr rfl
        intro j _
        rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
        simp only [map_sum,map_mul,map_pow,Finset.sum_mul,Finset.mul_sum,mul_pow]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro l _
        ring
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
  have hreal := congrArg Complex.re hm
  have hcCast : ((↑((∑ j ∈ range n, ‖∑ i, a i * z i ^ j‖^2)/(n : ℝ)) : ℂ)) =
      (∑ j ∈ range n, ((‖∑ i, a i * z i ^ j‖^2 : ℝ) : ℂ))/(n : ℂ) := by
    push_cast
    rfl
  rw [← hcCast, Complex.ofReal_re] at hreal
  exact hreal

end ExtendedHarper
