import ExtendedHarper.RationalMagneticBlock
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-! Choosing rational approximants in lowest terms whose denominators
tend to infinity, as in the irrational limit of §4.2. -/

noncomputable section
namespace ExtendedHarper
open Filter Topology Set

private theorem boundedDenominator_goodApprox_finite (α : ℝ) (B : ℕ) :
    {r : ℚ | |α - (r : ℝ)| < 1/(r.den : ℝ)^2 ∧ r.den ≤ B}.Finite := by
  obtain ⟨N,hN⟩ := exists_int_gt ((|α|+1)*(B : ℝ))
  let f (r : ℚ) := (r.num,r.den)
  apply Set.Finite.of_injOn (f := f) (t := Icc (-N) N ×ˢ Iic B)
  · intro r hr
    obtain ⟨ha,hb⟩ := hr
    have hd : 0 < (r.den : ℝ) := by exact_mod_cast r.pos
    have hd₁ : 1 ≤ (r.den : ℝ) := by exact_mod_cast r.pos
    have hq : 1/(r.den : ℝ)^2 ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
    have hr' : |(r : ℝ)| ≤ |α|+1 := by
      have ht := abs_sub_abs_le_abs_sub (r : ℝ) α
      rw [abs_sub_comm] at ht
      linarith
    have hnum : (r.num : ℝ) = (r : ℝ)*(r.den : ℝ) := by
      rw [Rat.cast_def, div_mul_cancel₀ _ hd.ne']
    have hab : |(r.num : ℝ)| ≤ (|α|+1)*(B : ℝ) := by
      rw [hnum,abs_mul,abs_of_pos hd]
      gcongr
    have hin : (r.num : ℤ) ∈ Icc (-N) N := by
      have h := abs_le.mp (hab.trans hN.le)
      exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
    exact ⟨hin,hb⟩
  · intro r _ t _ h
    have hn : r.num = t.num := congrArg Prod.fst h
    have hd : r.den = t.den := congrArg Prod.snd h
    rw [← r.num_div_den, ← t.num_div_den,hn,hd]
  · exact (Set.finite_Icc _ _).prod (Set.finite_Iic _)

theorem irrational_has_reduced_rationalFlux_sequence (α : ℝ) (hα : Irrational α) :
    ∃ (p : ℕ → ℤ) (q : ℕ → ℕ),
      (∀ n, 0 < q n) ∧ (∀ n, Int.gcd (q n : ℤ) (p n) = 1) ∧
      Tendsto q atTop atTop ∧ Tendsto (fun n => rationalFlux (p n) (q n)) atTop (𝓝 α) := by
  have hi := Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational hα
  have hr (n : ℕ) : ∃ r : ℚ, |α-(r : ℝ)| < 1/(r.den : ℝ)^2 ∧ n < r.den := by
    obtain ⟨r,hr,hn⟩ := hi.exists_notMem_finite (boundedDenominator_goodApprox_finite α n)
    exact ⟨r,hr,lt_of_not_ge (fun h => hn ⟨hr,h⟩)⟩
  choose r hdist hden using hr
  refine ⟨fun n => (r n).num, fun n => (r n).den, fun n => (r n).pos, ?_, ?_, ?_⟩
  · intro n
    rw [Int.gcd_eq_natAbs_gcd_natAbs,Int.natAbs_natCast]
    exact (r n).reduced.symm
  · exact tendsto_atTop.mpr fun b => eventually_atTop.mpr ⟨b,fun n hn => hn.trans (hden n).le⟩
  · apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := exists_nat_gt (1/ε)
    refine ⟨N,fun n hn => ?_⟩
    have hdenR : (N : ℝ) ≤ ((r n).den : ℝ) := by exact_mod_cast hn.trans (hden n).le
    have h₁ : 1 ≤ ((r n).den : ℝ) := by exact_mod_cast (r n).pos
    have hcmp : (1/ε : ℝ) < ((r n).den : ℝ)^2 := by
      have h := hN.trans_le hdenR
      nlinarith
    rw [Real.dist_eq,abs_sub_comm,show rationalFlux (r n).num (r n).den = (r n : ℝ) from
      (Rat.cast_def _).symm]
    exact (hdist n).trans ((div_lt_iff₀ (by positivity)).mpr ((div_lt_iff₀ hε).mp hcmp |>.trans_eq (mul_comm _ _)))

#print axioms irrational_has_reduced_rationalFlux_sequence
end ExtendedHarper
