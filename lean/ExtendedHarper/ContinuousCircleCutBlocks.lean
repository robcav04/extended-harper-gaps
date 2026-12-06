import ExtendedHarper.CircleCutRecurrence

/-! Choosing consecutive blocks for a recurrent orbit with bond cuts.
The new origin is the first site after a real cut; each next cut is the
first one after the previous cut. No exceptional energy is selected. -/

noncomputable section
namespace ExtendedHarper
open Filter MeasureTheory Set
local notation "𝕋" => AddCircle PhasePeriod
local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)

theorem irrationalPhaseCircle_exists_cutBlocks (α : ℝ) (hα : Irrational α) (a : 𝕋 → ℝ)
    (hsm : MeasurableSet {φ | a φ = 0}) (hpos : μ₀ {φ | a φ = 0} ≠ 0) :
    ∃ (φ : 𝕋) (c : ℕ → ℕ), c 0 = 0 ∧ StrictMono c ∧
      (∀ i : ℕ, a (φ+longitudinalRotation α ((c i : ℤ)-1)) = 0) ∧
      ∀ i j : ℕ, c i ≤ j → j+1 < c (i+1) → a (φ+longitudinalRotation α (j : ℤ)) ≠ 0 := by
  classical
  obtain ⟨ψ,hψ,-⟩ := (irrationalPhaseCircle_ae_recurrent α hα hsm hpos).exists
  obtain ⟨k,_,hk⟩ := hψ 0
  let φ := ψ+longitudinalRotation α ((k+1 : ℕ) : ℤ)
  have hφ : a (φ+longitudinalRotation α (-1)) = 0 := by
    have h : ((k+1 : ℕ) : ℤ) + (-1) = (k : ℤ) := by omega
    simpa only [φ,add_assoc,← longitudinalRotation_add,h,mem_ofPred_eq] using hk
  have hcut (n : ℕ) : ∃ j : ℕ, n ≤ j ∧ a (φ+longitudinalRotation α (j : ℤ)) = 0 := by
    obtain ⟨l,hl,hzero⟩ := hψ (k+1+n)
    let j := l-(k+1)
    have hj : n ≤ j := by dsimp [j]; omega
    have h : ((k+1 : ℕ) : ℤ) + (j : ℤ) = (l : ℤ) := by dsimp [j]; omega
    exact ⟨j,hj,by simpa only [φ,add_assoc,← longitudinalRotation_add,h,mem_ofPred_eq] using hzero⟩
  let pred (n j : ℕ) := n ≤ j ∧ a (φ+longitudinalRotation α (j : ℤ)) = 0
  have hex (n : ℕ) : ∃ j, pred n j := hcut n
  let next (n : ℕ) : ℕ := @Nat.find (pred n) (fun j => Classical.propDecidable (pred n j)) (hex n)
  have hnext (n : ℕ) : pred n (next n) :=
    @Nat.find_spec (pred n) (fun j => Classical.propDecidable (pred n j)) (hex n)
  have hmin (n j : ℕ) (hj : pred n j) : next n ≤ j :=
    @Nat.find_min' (pred n) (fun j => Classical.propDecidable (pred n j)) (hex n) j hj
  let c : ℕ → ℕ := Nat.rec 0 (fun _ n => next n+1)
  have h0 : c 0 = 0 := rfl
  have hstep (i : ℕ) : c (i+1) = next (c i)+1 := rfl
  have hmono : StrictMono c := strictMono_nat_of_lt_succ (fun i => by
    rw [hstep]
    exact (hnext (c i)).1.trans_lt (Nat.lt_succ_self _))
  refine ⟨φ,c,h0,hmono,?_,?_⟩
  · intro i
    cases i with
    | zero => simpa only [h0,Nat.cast_zero,zero_sub] using hφ
    | succ i =>
      have hi : ((c (i+1) : ℕ) : ℤ)-1 = (next (c i) : ℤ) := by
        rw [hstep]; omega
      rw [hi]
      exact (hnext (c i)).2
  · intro i j hij hj hzero
    have hm := hmin (c i) j ⟨hij,hzero⟩
    rw [hstep] at hj
    omega

#print axioms irrationalPhaseCircle_exists_cutBlocks
end ExtendedHarper
