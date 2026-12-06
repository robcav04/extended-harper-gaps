import ExtendedHarper.JacobiSturmCount
import Mathlib.Topology.Algebra.Module.Cardinality

/-! Fixed-energy finite Jacobi oscillation with isolated zero nodes.
A zero is counted on arrival, not departure. Perturbation is confined
to the finite counting lemma. -/

noncomputable section
open Set Finset Filter Topology Polynomial
namespace ExtendedHarper
set_option maxHeartbeats 1500000

def jacobiNodeRise (v : ℕ → ℝ) (j : ℕ) : ℤ :=
  if v (j+1) = 0 ∨ v j * v (j+1) < 0 then 1 else 0

theorem jacobiDirichletResponse_recurrence (a b : ℕ → ℝ) (E : ℝ)
    (ha : ∀ j, 0 < a j) (j : ℕ) :
    a (j+1) * jacobiDirichletResponse a b E (j+2) =
    (E-b (j+1))*jacobiDirichletResponse a b E (j+1) -
      a j*jacobiDirichletResponse a b E j := by
  rw [jacobiDirichletResponse]
  field_simp [(ha (j+1)).ne']

theorem jacobiDirichletResponse_adjacent_nonzero (a b : ℕ → ℝ) (E : ℝ)
    (ha : ∀ j, 0 < a j) (j : ℕ) :
    jacobiDirichletResponse a b E j ≠ 0 ∨ jacobiDirichletResponse a b E (j+1) ≠ 0 := by
  induction j with
  | zero => exact Or.inl (by simp [jacobiDirichletResponse])
  | succ j ih =>
    by_contra! h
    have hr := jacobiDirichletResponse_recurrence a b E ha j
    rw [show jacobiDirichletResponse a b E (j+2) = 0 from h.2, h.1, mul_zero, mul_zero, zero_sub,
      eq_comm, neg_eq_zero] at hr
    exact ih.elim (fun h => h ((mul_eq_zero.mp hr).resolve_left (ha j).ne')) (fun h' => h' h.1)

theorem jacobiDirichletResponse_zero_opposite (a b : ℕ → ℝ) (E : ℝ)
    (ha : ∀ j, 0 < a j) {j : ℕ} (h : jacobiDirichletResponse a b E (j+1) = 0) :
    jacobiDirichletResponse a b E j * jacobiDirichletResponse a b E (j+2) < 0 := by
  have hn := (jacobiDirichletResponse_adjacent_nonzero a b E ha j).resolve_right (not_not_intro h)
  have hr := jacobiDirichletResponse_recurrence a b E ha j
  rw [h,mul_zero,zero_sub] at hr
  have hk := congrArg (fun x : ℝ => jacobiDirichletResponse a b E j * x) hr
  have hh : a (j+1) * (jacobiDirichletResponse a b E j * jacobiDirichletResponse a b E (j+2)) =
      -(a j * (jacobiDirichletResponse a b E j)^2) := by
    convert hk using 1 <;> ring
  exact neg_of_mul_neg_right (hh ▸ neg_neg_of_pos (mul_pos (ha j) (sq_pos_of_ne_zero hn))) (ha (j+1)).le

private theorem jacobiDirichletResponse_continuous (a b : ℕ → ℝ) (j : ℕ) :
    Continuous (fun E : ℝ => jacobiDirichletResponse a b E j) := by
  induction j using Nat.twoStepInduction with
  | zero => simpa only [jacobiDirichletResponse] using (continuous_const : Continuous (fun _ : ℝ => (1 : ℝ)))
  | one => simp only [jacobiDirichletResponse]; fun_prop
  | more j ih₀ ih₁ =>
    simp only [jacobiDirichletResponse]
    exact (((continuous_id.sub continuous_const).mul ih₁).sub (continuous_const.mul ih₀)).div_const _

private theorem jacobiNodeRise_two (v : ℕ → ℝ) (j : ℕ)
    (h : v j*v (j+2) < 0) (h₁ : v (j+1) ≠ 0) :
    jacobiNodeRise v j + jacobiNodeRise v (j+1) = 1 := by
  have h₂ : v (j+2) ≠ 0 := right_ne_zero_of_mul (ne_of_lt h)
  rcases mul_neg_iff.mp h with h | h <;> rcases lt_or_gt_of_ne h₁ with hm | hm
  all_goals simp [jacobiNodeRise,h₁,h₂,mul_neg_iff,h.1,h.2,hm,
    not_lt_of_gt]

private theorem jacobiNodeRise_sign_congr (u v : ℕ → ℝ) (j : ℕ)
    (hu' : u (j+1) ≠ 0) (hv' : v (j+1) ≠ 0)
    (hs : (u j < 0 ↔ v j < 0) ∧ (0 < u j ↔ 0 < v j))
    (hs' : (u (j+1) < 0 ↔ v (j+1) < 0) ∧ (0 < u (j+1) ↔ 0 < v (j+1))) :
    jacobiNodeRise u j = jacobiNodeRise v j := by
  simp only [jacobiNodeRise, hu', hv', false_or, mul_neg_iff, hs.1, hs.2, hs'.1, hs'.2]

private theorem jacobiNodeRise_sum_invariant (u v : ℕ → ℝ) (N : ℕ)
    (hu₀ : u 0 ≠ 0) (huN : u N ≠ 0)
    (hv : ∀ j, v j ≠ 0)
    (hzero : ∀ j, u (j+1) = 0 → u j*u (j+2) < 0)
    (hs : ∀ j ≤ N, u j ≠ 0 →
      (u j < 0 ↔ v j < 0) ∧ (0 < u j ↔ 0 < v j)) :
    (∑ j ∈ range N, jacobiNodeRise v j) = ∑ j ∈ range N, jacobiNodeRise u j := by
  let d (j : ℕ) := jacobiNodeRise v j-jacobiNodeRise u j
  let w (j : ℕ) := if u j = 0 then d (j-1) else 0
  have hw (j : ℕ) (hj : j < N) : d j = w (j+1)-w j := by
    by_cases h : u (j+1) = 0
    · have hj0 : u j ≠ 0 := left_ne_zero_of_mul (ne_of_lt (hzero j h))
      simp [w,h,hj0]
    · by_cases hj0 : u j = 0
      · rcases j with _ | k
        · contradiction
        · have hu := hzero k hj0
          have hk : u k ≠ 0 := left_ne_zero_of_mul (ne_of_lt hu)
          have hkv : v k*v (k+2) < 0 := by
            simpa only [mul_neg_iff, ← (hs k (by omega) hk).1, ← (hs k (by omega) hk).2,
              ← (hs (k+2) (by omega) h).1, ← (hs (k+2) (by omega) h).2] using hu
          have hvsum := jacobiNodeRise_two v k hkv (hv (k+1))
          have husum : jacobiNodeRise u k + jacobiNodeRise u (k+1) = 1 := by
            simp [jacobiNodeRise,hj0,h]
          simp only [w, hj0, h, ite_false, ite_true, Nat.add_sub_cancel, zero_sub]
          dsimp [d]
          omega
      · simp only [w,h,hj0,ite_false,sub_zero]
        dsimp [d]
        rw [jacobiNodeRise_sign_congr u v j h (hv _) (hs _ hj.le hj0) (hs _ hj h),sub_self]
  have h := sum_congr (rfl : range N = range N) (fun j hj => hw j (mem_range.mp hj))
  change (∑ j ∈ range N, (jacobiNodeRise v j-jacobiNodeRise u j)) = _ at h
  rw [Finset.sum_sub_distrib, Finset.sum_range_sub] at h
  simp [w,hu₀,huN] at h
  exact sub_eq_zero.mp h

private theorem jacobiDirichletResponse_ne_zero_of_minor (a b : ℕ → ℝ) (E : ℝ)
    (ha : ∀ j, 0 < a j) {j : ℕ} (h : jacobiLeadingMinor a b E j ≠ 0) :
    jacobiDirichletResponse a b E j ≠ 0 := by
  intro hz
  exact h (by rw [← jacobiDirichletResponse_mul_bonds a b E (fun j => (ha j).ne'),hz,zero_mul])

private theorem jacobiFinite_small_perturbation (a b : ℕ → ℝ) (E : ℝ) (N : ℕ)
    (ha : ∀ j, 0 < a j) (hN : jacobiDirichletResponse a b E N ≠ 0) :
    ∃ F : ℝ, (∀ j, jacobiLeadingMinor a b F j ≠ 0) ∧
      (∀ i : Fin N, E < jacobiFiniteEigenvalues a b N i ↔ F < jacobiFiniteEigenvalues a b N i) ∧
      (∀ j ≤ N, jacobiDirichletResponse a b E j ≠ 0 →
        (jacobiDirichletResponse a b E j < 0 ↔ jacobiDirichletResponse a b F j < 0) ∧
        (0 < jacobiDirichletResponse a b E j ↔ 0 < jacobiDirichletResponse a b F j)) := by
  let eigs := jacobiFiniteEigenvalues a b N
  have hminor : jacobiLeadingMinor a b E N ≠ 0 := by
    rw [← jacobiDirichletResponse_mul_bonds a b E (fun j => (ha j).ne')]
    exact mul_ne_zero hN (Finset.prod_ne_zero_iff.mpr (fun j _ => (ha j).ne'))
  have hEig (i : Fin N) : E ≠ eigs i := by
    intro hei
    apply hminor
    rw [jacobiLeadingMinor,(realJacobiFiniteMatrix_isHermitian a b N).charpoly_eq,Polynomial.eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hei,eigs,jacobiFiniteEigenvalues]
  have hnearEig (i : Fin N) : ∀ᶠ F in 𝓝 E, E < eigs i ↔ F < eigs i := by
    rcases lt_or_gt_of_ne (hEig i) with hl | hr
    · filter_upwards [Iio_mem_nhds hl] with F hF
      exact iff_of_true hl hF
    · filter_upwards [Ioi_mem_nhds hr] with F hF
      exact iff_of_false hr.not_gt hF.not_gt
  have hnearEig' : ∀ᶠ F in 𝓝 E, ∀ i : Fin N, E < eigs i ↔ F < eigs i :=
    (eventually_all_finite (Set.finite_univ (α := Fin N))).mpr (fun i _ => hnearEig i) |>.mono
      (fun _ hf i => hf i (Set.mem_univ i))
  have hn (j : ℕ) : ∀ᶠ F in 𝓝 E, jacobiDirichletResponse a b E j ≠ 0 →
      (jacobiDirichletResponse a b E j < 0 ↔ jacobiDirichletResponse a b F j < 0) ∧
      (0 < jacobiDirichletResponse a b E j ↔ 0 < jacobiDirichletResponse a b F j) := by
    by_cases h : jacobiDirichletResponse a b E j = 0
    · exact Eventually.of_forall (fun _ hn => (hn h).elim)
    · have hc := (jacobiDirichletResponse_continuous a b j).continuousAt (x := E)
      rcases lt_or_gt_of_ne h with hneg | hpos
      · filter_upwards [hc.eventually_lt continuousAt_const hneg] with F hF _
        exact ⟨iff_of_true hneg hF, iff_of_false hneg.not_gt hF.not_gt⟩
      · filter_upwards [continuousAt_const.eventually_lt hc hpos] with F hF _
        exact ⟨iff_of_false hpos.not_gt hF.not_gt, iff_of_true hpos hF⟩
  have hn' := (eventually_all_finite (Set.finite_Iic N)).mpr (fun j _ => hn j)
  let bad : Set ℝ := ⋃ j : ℕ, {x | jacobiLeadingMinor a b x j = 0}
  have hd : Dense badᶜ :=
    (Set.countable_iUnion (fun j => (jacobiLeadingMinor_finite_roots a b j).countable)).dense_compl ℝ
  obtain ⟨F,hF,hgood⟩ := hd.inter_nhds_nonempty (hnearEig'.and hn')
  refine ⟨F,fun j hj => hF (Set.mem_iUnion.mpr ⟨j,hj⟩), hgood.1, ?_⟩
  exact fun j hj => hgood.2 j hj

/-- Finite Sturm count at the given energy, permitting isolated interior
zeros of the Dirichlet response. Only the terminal node must be nonzero. -/
theorem jacobiFinite_sturm_count_zero_nodes (a b : ℕ → ℝ) (E : ℝ) (N : ℕ)
    (ha : ∀ j, 0 < a j) (hN : jacobiDirichletResponse a b E N ≠ 0) :
    ({i : Fin N | E < jacobiFiniteEigenvalues a b N i}.ncard : ℤ) =
      ∑ j ∈ Finset.range N, jacobiNodeRise (jacobiDirichletResponse a b E) j := by
  obtain ⟨F,hF,hEig,hs⟩ := jacobiFinite_small_perturbation a b E N ha hN
  have he : {i : Fin N | E < jacobiFiniteEigenvalues a b N i} =
      {i : Fin N | F < jacobiFiniteEigenvalues a b N i} := Set.ext hEig
  have hv (j : ℕ) := jacobiDirichletResponse_ne_zero_of_minor a b F ha (hF j)
  have hinv := jacobiNodeRise_sum_invariant (jacobiDirichletResponse a b E)
      (jacobiDirichletResponse a b F) N (by simp [jacobiDirichletResponse]) hN hv
      (fun _ => jacobiDirichletResponse_zero_opposite a b E ha) hs
  rw [he, ← hinv, jacobiFinite_sturm_count a b F N ha hF]
  let P (j : ℕ) := (jacobiDirichletResponse a b F (j+1) < 0 ∧ 0 < jacobiDirichletResponse a b F j) ∨
      (0 < jacobiDirichletResponse a b F (j+1) ∧ jacobiDirichletResponse a b F j < 0)
  have hr (j : ℕ) : jacobiNodeRise (jacobiDirichletResponse a b F) j = if P j then 1 else 0 := by
    simp [jacobiNodeRise,hv,mul_neg_iff,P,and_comm]
  simp_rw [hr]
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,nsmul_eq_mul,mul_one]
  congr 1
  rw [Set.ncard_eq_toFinset_card' ({i : Fin N | P i.val} : Set (Fin N))]
  congr 1
  ext i
  simp

#print axioms jacobiFinite_sturm_count_zero_nodes
end ExtendedHarper
