import ExtendedHarper.JacobiStepLift
import ExtendedHarper.JacobiSturmCount

/-! The lifted Dirichlet trajectory in DFZ (3.9). The integer offsets
at the joins are precisely the finite sign-flip counts. -/

noncomputable section
open Matrix Set Filter Topology Finset
namespace ExtendedHarper
set_option maxHeartbeats 1650000

def dirichletPair (a b : ℤ → ℝ) (E : ℝ) (n : ℕ) : Fin 2 → ℝ :=
  ![jacobiDirichletResponse (fun j => a (j : ℤ)) (fun j => b (j : ℤ)) E n,
    if n = 0 then 0 else
      jacobiDirichletResponse (fun j => a (j : ℤ)) (fun j => b (j : ℤ)) E (n-1)]

theorem dirichletPair_first_ne_zero (a b : ℤ → ℝ) (E : ℝ)
    (ha : ∀ j, 0 < a j)
    (h : ∀ n, jacobiLeadingMinor (fun j => a (j : ℤ)) (fun j => b (j : ℤ)) E n ≠ 0)
    (n : ℕ) : dirichletPair a b E n 0 ≠ 0 := by
  intro hz
  change jacobiDirichletResponse (fun j => a (j : ℤ)) (fun j => b (j : ℤ)) E n = 0 at hz
  have hh := jacobiDirichletResponse_mul_bonds (fun j => a (j : ℤ)) (fun j => b (j : ℤ)) E
    (fun j => (ha j).ne') n
  rw [hz,zero_mul] at hh
  exact h n hh.symm

theorem dirichletPair_transfer (a b : ℤ → ℝ) (E : ℝ) (ha : ∀ j, a j ≠ 0) (n : ℕ) :
    (jacobiDFZTransfer E (b n) (a ((n : ℤ)-1)) (a n)).mulVec (dirichletPair a b E n) =
      a n • dirichletPair a b E (n+1) := by
  let v := jacobiDirichletResponse (fun j => a (j : ℤ)) (fun j => b (j : ℤ)) E
  cases n with
  | zero =>
    have h : a (-1)*0+b 0*v 0+a 0*v 1 = E*v 0 := by
      dsimp only [v]
      rw [jacobiDirichletResponse,jacobiDirichletResponse]
      change a (-1)*0+b 0*1+a 0*((E-b 0)/a 0)=E*1
      field_simp [ha 0]
      ring
    simpa [dirichletPair,v] using jacobiDFZTransfer_recurrence E (b 0) (a (-1)) (a 0) (v 0) 0 (v 1) h
  | succ n =>
    have h : a ((n : ℤ)+1-1)*v n+b ((n : ℤ)+1)*v (n+1)+a ((n : ℤ)+1)*v (n+2) = E*v (n+1) := by
      have hh : v (n+2) = ((E-b ((n : ℤ)+1))*v (n+1)-a n*v n)/a ((n : ℤ)+1) := by
        unfold v
        rw [jacobiDirichletResponse]
        push_cast
        rfl
      rw [hh,add_sub_cancel_right, ← mul_div_assoc,mul_div_cancel_left₀ _ (ha _)]
      ring
    simpa [dirichletPair,v,Nat.succ_eq_add_one] using
      jacobiDFZTransfer_recurrence E (b ((n : ℤ)+1)) (a ((n : ℤ)+1-1)) (a ((n : ℤ)+1))
        (v (n+1)) (v n) (v (n+2)) h

def dirichletLiftOffset (a b : ℤ → ℝ) (E : ℝ) (n : ℕ) : ℤ :=
  ∑ j ∈ range n, ⌊principalProjectiveAngle (dirichletPair a b E j)+1/2⌋

def dirichletLiftStep (a b : ℤ → ℝ) (E : ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  (dirichletLiftOffset a b E n : ℝ) +
    jacobiStepLift E (b n) (a ((n : ℤ)-1)) (a n) (dirichletPair a b E n) u

theorem dirichletLiftStep_join (a b : ℤ → ℝ) (E : ℝ) (ha : ∀ j, 0 < a j)
    (h : ∀ n, jacobiLeadingMinor (fun j => a (j : ℤ)) (fun j => b (j : ℤ)) E n ≠ 0)
    (n : ℕ) :
    dirichletLiftStep a b E n 1 = dirichletLiftStep a b E (n+1) 0 := by
  have hv : dirichletPair a b E (n+1) ≠ 0 := fun h' =>
    dirichletPair_first_ne_zero a b E ha h (n+1) (congrFun h' 0)
  unfold dirichletLiftStep
  rw [jacobiStepLift_one,jacobiStepLift_zero,dirichletPair_transfer a b E (fun j => (ha j).ne'),
    principalProjectiveAngle_smul hv (ha n).ne']
  rw [dirichletLiftOffset,dirichletLiftOffset,Finset.sum_range_succ,Int.cast_add]
  ring

theorem dirichletLiftStep_continuousOn (a b : ℤ → ℝ) (E : ℝ) (ha : ∀ j, 0 < a j)
    (h : ∀ n, jacobiLeadingMinor (fun j => a (j : ℤ)) (fun j => b (j : ℤ)) E n ≠ 0)
    (n : ℕ) : ContinuousOn (dirichletLiftStep a b E n) (Icc (0 : ℝ) 1) :=
  continuousOn_const.add (jacobiStepLift_continuousOn _ _ _ _ (ha n)
    (dirichletPair_first_ne_zero a b E ha h n))

theorem dirichletLiftStep_projects (a b : ℤ → ℝ) (E : ℝ) (ha : ∀ j, 0 < a j)
    (h : ∀ n, jacobiLeadingMinor (fun j => a (j : ℤ)) (fun j => b (j : ℤ)) E n ≠ 0)
    (n : ℕ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    fourier 1 (dirichletLiftStep a b E n u : AddCircle (1 : ℝ)) =
      realProjectiveValue ((jacobiSuspensionMatrix E (b n) (a ((n : ℤ)-1)) (a n) u).mulVec
        (dirichletPair a b E n)) := by
  have hi : (((dirichletLiftOffset a b E n : ℤ) : ℝ) : AddCircle (1 : ℝ)) = 0 :=
    (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨dirichletLiftOffset a b E n,by simp⟩
  rw [dirichletLiftStep,AddCircle.coe_add,hi,zero_add,jacobiStepLift_projects _ _ _ _ (ha n)
    (dirichletPair_first_ne_zero a b E ha h n) hu]

def dirichletGlobalLift (a b : ℤ → ℝ) (E : ℝ) (u : ℝ) : ℝ :=
  dirichletLiftStep a b E ⌊u⌋₊ (u-(⌊u⌋₊ : ℝ))

theorem dirichletGlobalLift_on_strip (a b : ℤ → ℝ) (E : ℝ) (ha : ∀ j, 0 < a j)
    (h : ∀ n, jacobiLeadingMinor (fun j => a (j : ℤ)) (fun j => b (j : ℤ)) E n ≠ 0)
    (n : ℕ) (u : ℝ) (hu : u ∈ Icc (n : ℝ) ((n : ℝ)+1)) :
    dirichletGlobalLift a b E u = dirichletLiftStep a b E n (u-n) := by
  by_cases hu₁ : u < (n : ℝ)+1
  · have hn := (Nat.floor_eq_iff (show 0 ≤ u from (Nat.cast_nonneg n).trans hu.1)).mpr ⟨hu.1,hu₁⟩
    rw [dirichletGlobalLift,hn]
  · have he : u = (n : ℝ)+1 := le_antisymm hu.2 (le_of_not_gt hu₁)
    rw [he,dirichletGlobalLift,← Nat.cast_succ,Nat.floor_natCast,sub_self,Nat.cast_succ,
      show (n : ℝ)+1-n = 1 by ring,dirichletLiftStep_join a b E ha h]

theorem dirichletGlobalLift_continuousOn (a b : ℤ → ℝ) (E : ℝ) (ha : ∀ j, 0 < a j)
    (h : ∀ n, jacobiLeadingMinor (fun j => a (j : ℤ)) (fun j => b (j : ℤ)) E n ≠ 0) :
    ContinuousOn (dirichletGlobalLift a b E) (Ici 0) := by
  let S := fun n : ℕ => Icc (n : ℝ) ((n : ℝ)+1)
  have hS (n : ℕ) : IsClosed (S n) := isClosed_Icc
  have hC (n : ℕ) : ContinuousOn (dirichletGlobalLift a b E) (S n) := by
    have hc := (dirichletLiftStep_continuousOn a b E ha h n).comp
      (continuous_id.sub continuous_const).continuousOn
      (show MapsTo (fun u : ℝ => u-(n : ℝ)) (S n) (Icc 0 1) from by
        intro u hu
        exact ⟨sub_nonneg.mpr hu.1,by linarith [hu.2]⟩)
    exact hc.congr (dirichletGlobalLift_on_strip a b E ha h n)
  intro u hu
  let n := ⌊u⌋₊
  have h₀ : (n : ℝ) ≤ u := Nat.floor_le hu
  have h₁ : u < (n : ℝ)+1 := Nat.lt_floor_add_one u
  have hun : u ∈ S n := ⟨h₀,h₁.le⟩
  by_cases hn : n = 0
  · have hsub : S n ∈ 𝓝[Ici 0] u := by
      rw [hn]
      have hmem : ∀ᶠ v in 𝓝[Ici 0] u, v ∈ Ici (0 : ℝ) := self_mem_nhdsWithin
      have hup : ∀ᶠ v in 𝓝[Ici 0] u, v ∈ Iio (1 : ℝ) :=
        nhdsWithin_le_nhds (Iio_mem_nhds (by simpa [hn] using h₁))
      filter_upwards [hmem,hup] with v hv hv'
      exact ⟨by simpa using hv,by simpa using (show v < 1 from hv').le⟩
    exact (hC n u hun).mono_of_mem_nhdsWithin hsub
  · have hpred : ((n-1 : ℕ) : ℝ) = (n : ℝ)-1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]
    have hsub : S (n-1) ∪ S n ∈ 𝓝 u := by
      refine mem_of_superset (Ioo_mem_nhds (show (n : ℝ)-1 < u by linarith) h₁) ?_
      intro v hv
      by_cases hv₀ : v ≤ (n : ℝ)
      · left
        change v ∈ Icc ((n-1 : ℕ) : ℝ) (((n-1 : ℕ) : ℝ)+1)
        rw [hpred]
        exact ⟨hv.1.le,by linarith⟩
      · exact Or.inr ⟨le_of_not_ge hv₀,hv.2.le⟩
    exact (((hC (n-1)).union_of_isClosed (hC n) (hS _) (hS _)) u (Or.inr hun)).continuousAt hsub
      |>.continuousWithinAt

#print axioms dirichletGlobalLift_continuousOn
end ExtendedHarper
