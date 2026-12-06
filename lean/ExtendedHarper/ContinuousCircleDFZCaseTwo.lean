import ExtendedHarper.ContinuousCircleCutBlocks
import ExtendedHarper.ContinuousCircleDFZCaseOne
import ExtendedHarper.JacobiFiniteCutCounts

/-! The exact telescoping and pointwise IDS limit for the cut blocks in
DFZ Case 2. Including or excluding a zero Dirichlet value inside a block
is handled by the fixed-energy finite Sturm statement, not by moving E. -/

noncomputable section
namespace ExtendedHarper
open Filter MeasureTheory Set Topology
local notation "𝕋" => AddCircle PhasePeriod
local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)

/-- Strict-above count including algebraic multiplicities. -/
def dfzFiniteAboveCount (a b : ℕ → ℝ) (E : ℝ) (N : ℕ) : ℕ :=
  {i : Fin N | E < jacobiFiniteEigenvalues a b N i}.ncard

private theorem dfzFiniteAboveCount_zero (a b : ℕ → ℝ) (E : ℝ) :
    dfzFiniteAboveCount a b E 0 = 0 := by
  unfold dfzFiniteAboveCount
  have h : {i : Fin 0 | E < jacobiFiniteEigenvalues a b 0 i} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr (fun i => Fin.elim0 i)
  rw [h,ncard_empty]

private theorem dfzFiniteAboveCount_cut (a b : ℕ → ℝ) (E : ℝ) (N M : ℕ)
    (hcut : N = 0 ∨ a (N-1) = 0) :
    dfzFiniteAboveCount a b E (N+M) =
      dfzFiniteAboveCount a b E N +
      dfzFiniteAboveCount (jacobiCutShift N a) (jacobiCutShift N b) E M := by
  rcases hcut with rfl | hcut
  · have hz (f : ℕ → ℝ) : jacobiCutShift 0 f = f := funext (fun j => by simp [jacobiCutShift])
    rw [Nat.zero_add,dfzFiniteAboveCount_zero,hz,hz,Nat.zero_add]
  · exact jacobiFinite_eigenvalue_count_cut a b E hcut

/-- The individual cut-block increments telescope exactly to the count
in the full initial segment. There is no error term per cut. -/
theorem dfz_cut_block_telescope (a b : ℕ → ℝ) (E : ℝ) (c : ℕ → ℕ)
    (h0 : c 0 = 0) (hc : Monotone c)
    (hcut : ∀ i : ℕ, c i = 0 ∨ a (c i-1) = 0)
    (g : ℝ → ℝ)
    (hblock : ∀ i : ℕ, g (c (i+1))-g (c i) =
      (dfzFiniteAboveCount (jacobiCutShift (c i) a) (jacobiCutShift (c i) b)
        E (c (i+1)-c i) : ℝ)) :
    ∀ i : ℕ, g (c i)-g 0 = (dfzFiniteAboveCount a b E (c i) : ℝ) := by
  intro i
  induction i with
  | zero => simp only [h0,dfzFiniteAboveCount_zero,Nat.cast_zero,sub_self]
  | succ i ih =>
    have hi : c i ≤ c (i+1) := hc (Nat.le_succ i)
    have hN : c i + (c (i+1)-c i) = c (i+1) := Nat.add_sub_of_le hi
    have h := dfzFiniteAboveCount_cut a b E (c i) (c (i+1)-c i) (hcut i)
    rw [hN] at h
    rw [h,Nat.cast_add]
    linarith only [ih,hblock i]

theorem dfz_cut_block_limit (α : ℝ) (hα : Irrational α) (a b : C(𝕋,ℝ))
    (E : ℝ) (hE : (E : ℂ) ∉ spectrum ℂ (continuousCircleJacobi α a b 0))
    (φ : 𝕋) (c : ℕ → ℕ) (h0 : c 0 = 0) (hc : StrictMono c)
    (hcut : ∀ i : ℕ, a (φ+longitudinalRotation α ((c i : ℤ)-1)) = 0)
    (g : ℝ → ℝ) {ρ B : ℝ} (hB : ∀ n : ℕ, |g n-g 0-(n : ℝ)*ρ| ≤ B)
    (hblock : ∀ i : ℕ, g (c (i+1))-g (c i) =
      (dfzFiniteAboveCount
        (jacobiCutShift (c i) (fun j : ℕ => continuousCircleSample α a φ (j : ℤ)))
        (jacobiCutShift (c i) (fun j : ℕ => continuousCircleSample α b φ (j : ℤ)))
        E (c (i+1)-c i) : ℝ)) :
    ρ = 1-continuousCircleIDS α a b E := by
  let A (j : ℕ) := continuousCircleSample α a φ (j : ℤ)
  let D (j : ℕ) := continuousCircleSample α b φ (j : ℤ)
  have hcut' (i : ℕ) : c i = 0 ∨ A (c i-1) = 0 := by
    by_cases hci : c i = 0
    · exact Or.inl hci
    · right
      unfold A continuousCircleSample
      have he : ((c i-1 : ℕ) : ℤ) = (c i : ℤ)-1 := by omega
      rw [he]
      exact hcut i
  have ht := dfz_cut_block_telescope A D E c h0 hc.monotone hcut' g hblock
  have hInf : Tendsto c atTop atTop := hc.tendsto_atTop
  have hfinite := (tendsto_continuousCircleEmpiricalAbove_of_resolvent α hα a b φ E hE).comp hInf
  let F (i : ℕ) := (g (c i)-g 0)/(c i : ℝ)
  have hF : Tendsto F atTop (𝓝 ρ) := by
    refine tendsto_iff_dist_tendsto_zero.mpr ?_
    refine squeeze_zero' (g := fun i => B/(c i : ℝ))
      (Eventually.of_forall fun _ => dist_nonneg) ?_ ?_
    · filter_upwards [hInf.eventually (eventually_gt_atTop (0 : ℕ))] with i hi
      have hp : 0 < (c i : ℝ) := Nat.cast_pos.mpr hi
      change dist ((g (c i)-g 0)/(c i : ℝ)) ρ ≤ B/(c i : ℝ)
      rw [Real.dist_eq,div_sub' hp.ne',abs_div,abs_of_nonneg hp.le]
      exact div_le_div_of_nonneg_right (hB (c i)) hp.le
    · have ht' : Tendsto (fun i => (c i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hInf
      simpa only [div_eq_mul_inv,mul_zero,Function.comp_def] using
        (tendsto_inv_atTop_zero.comp ht').const_mul B
  have hcomp (i : ℕ) : F i = continuousCircleEmpiricalAbove α a b (c i) E φ := by
    simp only [F,ht,continuousCircleEmpiricalAbove_eq_sturm,dfzFiniteAboveCount,A,D]
  exact tendsto_nhds_unique hF (hfinite.congr (fun i => (hcomp i).symm))

#print axioms dfz_cut_block_telescope
#print axioms dfz_cut_block_limit
end ExtendedHarper
