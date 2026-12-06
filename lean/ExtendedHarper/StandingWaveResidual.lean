import ExtendedHarper.StandingWaveReconstruction

/-! Zero extension of the finite harmonic waves. The physical row
residual is a finite sum supported on the four halo harmonics. -/

noncomputable section

namespace ExtendedHarper

open Filter Topology
open scoped ComplexConjugate BigOperators Matrix Matrix.Norms.Operator

def haloIndices (h : ℕ) : Finset ℤ := Finset.Icc (-(h : ℤ)-3) (2*(h : ℤ)+3)

def harmonicStencil (i : ℤ) : Finset ℤ := {i,i+1,i+2,i-1,i-2}

theorem harmonicStencil_subset_halo {h : ℕ} {ν : ℤ} (hν : ν ∈ guardedIndices h) :
    harmonicStencil ν ⊆ haloIndices h := by
  intro i hi
  simp only [harmonicStencil,Finset.mem_insert,Finset.mem_singleton] at hi
  have hb := Finset.mem_Icc.mp hν
  simp only [haloIndices,Finset.mem_Icc]
  rcases hi with rfl|rfl|rfl|rfl|rfl <;> omega

theorem harmonicEntry_eq_zero_of_not_mem_stencil (w : ℝ) (R : ℤ) (h : ℕ)
    (C D x y s : ℝ) (i ν : ℤ) (hi : i ∉ harmonicStencil ν) :
    harmonicEntry w R h C D x y s i ν = 0 := by
  simp only [harmonicStencil,Finset.mem_insert,Finset.mem_singleton] at hi
  unfold harmonicEntry
  split_ifs <;> first | rfl | omega

theorem row_wave_halo_sum (α C D x y s : ℝ) (R : ℤ) (h : ℕ)
    (ν j : ℤ) (hν : ν ∈ guardedIndices h) :
    let w := Real.pi*α
    diagonalRowAction α (restoringHops C D x y s) 0
        (wave (harmonicMomentum w R h ν)) j =
      ∑ i ∈ haloIndices h, harmonicEntry w R h C D x y s i ν *
        wave (harmonicMomentum w R h i) j := by
  dsimp only
  let w := Real.pi*α
  rw [← Finset.sum_subset (harmonicStencil_subset_halo hν) (fun i _ hi => by
    rw [harmonicEntry_eq_zero_of_not_mem_stencil w R h C D x y s i ν hi,zero_mul])]
  rw [row_wave_expansion]
  have h₀ : ν ∉ ({ν+1,ν+2,ν-1,ν-2} : Finset ℤ) := by simp only [Finset.mem_insert,Finset.mem_singleton]; omega
  have h₁ : ν+1 ∉ ({ν+2,ν-1,ν-2} : Finset ℤ) := by simp only [Finset.mem_insert,Finset.mem_singleton]; omega
  have h₂ : ν+2 ∉ ({ν-1,ν-2} : Finset ℤ) := by simp only [Finset.mem_insert,Finset.mem_singleton]; omega
  have h₃ : ν-1 ∉ ({ν-2} : Finset ℤ) := by simp only [Finset.mem_singleton]; omega
  simp only [harmonicStencil,Finset.sum_insert h₀,Finset.sum_insert h₁,
    Finset.sum_insert h₂,Finset.sum_insert h₃,Finset.sum_singleton]
  have hzero : harmonicEntry w R h C D x y s ν ν = (rowFreeEnergy w R h C ν : ℂ) := if_pos rfl
  have hplus : harmonicEntry w R h C D x y s (ν+1) ν = harmonicSingle w R h x y s ν := by
    unfold harmonicEntry
    split_ifs <;> first | rfl | omega
  have hplus₂ : harmonicEntry w R h C D x y s (ν+2) ν = harmonicDouble w R h D s ν := by
    unfold harmonicEntry
    split_ifs <;> first | rfl | omega
  have hminus : harmonicEntry w R h C D x y s (ν-1) ν = conj (harmonicSingle w R h x y s (ν-1)) := by
    unfold harmonicEntry
    split_ifs <;> first | rfl | omega
  have hminus₂ : harmonicEntry w R h C D x y s (ν-2) ν = conj (harmonicDouble w R h D s (ν-2)) := by
    unfold harmonicEntry
    split_ifs <;> first | rfl | omega
  change _ = harmonicEntry w R h C D x y s ν ν * _ +
    (harmonicEntry w R h C D x y s (ν+1) ν * _ +
      (harmonicEntry w R h C D x y s (ν+2) ν * _ +
        (harmonicEntry w R h C D x y s (ν-1) ν * _ +
          harmonicEntry w R h C D x y s (ν-2) ν * _)))
  rw [hzero,hplus,hplus₂,hminus,hminus₂]
  have hshift (v : ℤ) : harmonicMomentum w R h (ν-v) =
      harmonicMomentum w R h ν - 2*(v : ℝ)*w := by
    rw [sub_eq_add_neg,harmonicMomentum_add]
    push_cast
    ring
  rw [harmonicMomentum_add,harmonicMomentum_add,hshift,hshift]
  simp only [rowFreeEnergy,harmonicSingle,harmonicDouble,map_mul,map_add,Complex.conj_ofReal]
  rw [show harmonicMomentum w R h (ν-1)+w = harmonicMomentum w R h (ν-(1:ℤ))+(1:ℤ)*w by norm_num]
  rw [show harmonicMomentum w R h (ν-2)+2*w = harmonicMomentum w R h (ν-(2:ℤ))+(2:ℤ)*w by norm_num]
  rw [harmonic_reverse_phases w R h ν 1,harmonic_reverse_phases w R h ν 2]
  push_cast
  norm_num
  dsimp only [w]
  ring_nf

#print axioms row_wave_halo_sum

abbrev GuardedWaveIndex (h : ℕ) := Fin 2 ⊕ HarmonicInterior h

def guardedWaveCoord (h : ℕ) : GuardedWaveIndex h → ℤ :=
  Sum.elim (resonantHarmonic h) Subtype.val

def coeffOnGuard (w : ℝ) (R : ℤ) (h : ℕ) (C D x y E s : ℝ) (a : Fin 2 → ℂ) :
    GuardedWaveIndex h → ℂ :=
  Sum.elim a (guardedInteriorAmplitude w R h C D x y E s a)

private theorem guardedWaveCoord_mem (h : ℕ) (ν : GuardedWaveIndex h) :
    guardedWaveCoord h ν ∈ guardedIndices h := by
  cases ν with
  | inl i =>
    fin_cases i <;> simp only [guardedWaveCoord,Sum.elim_inl,resonantHarmonic] <;>
      simp only [guardedIndices,Finset.mem_Icc] <;> omega
  | inr i => exact (Finset.mem_filter.mp i.property).1

private theorem guardedWaveCoord_injective {h : ℕ} (hh : 0 < h) :
    Function.Injective (guardedWaveCoord h) := by
  intro i j he
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      congr 1
      fin_cases i <;> fin_cases j <;> simp_all [guardedWaveCoord,resonantHarmonic] <;> omega
    | inr j =>
      have hj := (Finset.mem_filter.mp j.property).2
      change resonantHarmonic h i = j.val at he
      fin_cases i <;> simp_all [resonantHarmonic]
  | inr i =>
    cases j with
    | inl j =>
      have hi := (Finset.mem_filter.mp i.property).2
      change i.val = resonantHarmonic h j at he
      fin_cases j <;> simp_all [resonantHarmonic]
    | inr j => exact congrArg Sum.inr (Subtype.ext he)

private theorem guardedWaveCoord_exists {h : ℕ} {i : ℤ} (hi : i ∈ guardedIndices h) :
    ∃ ν : GuardedWaveIndex h, guardedWaveCoord h ν = i := by
  by_cases h₀ : i = 0
  · exact ⟨Sum.inl 0,by simp [guardedWaveCoord,resonantHarmonic,h₀]⟩
  by_cases hh : i = (h:ℤ)
  · exact ⟨Sum.inl 1,by simp [guardedWaveCoord,resonantHarmonic,hh]⟩
  exact ⟨Sum.inr ⟨i,Finset.mem_filter.mpr ⟨hi,h₀,hh⟩⟩,rfl⟩

private theorem guardedWave_eq_sum (w : ℝ) (R : ℤ) (h : ℕ)
    (C D x y E s : ℝ) (a : Fin 2 → ℂ) (j : ℤ) :
    guardedStandingWave w R h C D x y E s a j =
      ∑ ν : GuardedWaveIndex h, coeffOnGuard w R h C D x y E s a ν *
        wave (harmonicMomentum w R h (guardedWaveCoord h ν)) j := by
  rw [Fintype.sum_sum_type]
  rfl

def harmonicResidualCoeff (w : ℝ) (R : ℤ) (h : ℕ) (C D x y E s : ℝ)
    (a : Fin 2 → ℂ) (i : ℤ) : ℂ :=
  ∑ ν : GuardedWaveIndex h,
    (harmonicEntry w R h C D x y s i (guardedWaveCoord h ν) -
        if i = guardedWaveCoord h ν then (E : ℂ) else 0) *
      coeffOnGuard w R h C D x y E s a ν

private theorem recordedEnergy_eq_sum (w : ℝ) (R : ℤ) (h : ℕ)
    (E : ℝ) (ν : GuardedWaveIndex h) (j : ℤ) :
    (E : ℂ)*wave (harmonicMomentum w R h (guardedWaveCoord h ν)) j =
      ∑ i ∈ haloIndices h, (if i = guardedWaveCoord h ν then (E : ℂ) else 0) *
        wave (harmonicMomentum w R h i) j := by
  have hm : guardedWaveCoord h ν ∈ haloIndices h := by
    have hp := Finset.mem_Icc.mp (guardedWaveCoord_mem h ν)
    simp only [haloIndices,Finset.mem_Icc]
    omega
  rw [Finset.sum_eq_single_of_mem _ hm]
  · simp
  · intro i _ hi
    simp [hi]

/-- The pointwise row residual equals the harmonic residual computed
by the same coefficients on the guarded harmonic expansion. -/
theorem guardedWave_residual_eq_halo (α C D x y E s : ℝ) (R : ℤ) (h : ℕ)
    (a : Fin 2 → ℂ) (j : ℤ) :
    let w := Real.pi*α
    let f := guardedStandingWave w R h C D x y E s a
    diagonalRowAction α (restoringHops C D x y s) 0 f j - (E : ℂ)*f j =
      ∑ i ∈ haloIndices h, harmonicResidualCoeff w R h C D x y E s a i *
        wave (harmonicMomentum w R h i) j := by
  dsimp only
  let w := Real.pi*α
  let b := coeffOnGuard w R h C D x y E s a
  let c := guardedWaveCoord h
  let F (ν : GuardedWaveIndex h) := wave (harmonicMomentum w R h (c ν))
  have hlinearity :
      diagonalRowAction α (restoringHops C D x y s) 0 (guardedStandingWave w R h C D x y E s a) j =
        ∑ ν : GuardedWaveIndex h, b ν*diagonalRowAction α (restoringHops C D x y s) 0 (F ν) j := by
    unfold diagonalRowAction
    simp_rw [guardedWave_eq_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [b,F,c]
    ring
  rw [hlinearity,guardedWave_eq_sum]
  change (∑ ν : GuardedWaveIndex h, b ν*diagonalRowAction α (restoringHops C D x y s) 0 (F ν) j) -
    (E : ℂ)*(∑ ν : GuardedWaveIndex h, b ν*F ν j) = _
  simp_rw [Finset.mul_sum, mul_left_comm (E : ℂ), ← Finset.sum_sub_distrib, ← mul_sub,
    show ∀ ν, diagonalRowAction α (restoringHops C D x y s) 0 (F ν) j =
      ∑ i ∈ haloIndices h, harmonicEntry w R h C D x y s i (c ν)*
        wave (harmonicMomentum w R h i) j from
      fun ν => row_wave_halo_sum α C D x y s R h (c ν) j (guardedWaveCoord_mem h ν),
    show ∀ ν, (E : ℂ)*F ν j = _ from
      fun ν => recordedEnergy_eq_sum w R h E ν j,
    ← Finset.sum_sub_distrib,Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold harmonicResidualCoeff
  simp_rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro ν _
  dsimp only [b,c]
  ring

#print axioms guardedWave_residual_eq_halo

theorem harmonicResidualCoeff_eq_zero_inside (w : ℝ) (R : ℤ) (h : ℕ) (hh : 0 < h)
    (C D x y E s : ℝ) (a : Fin 2 → ℂ) (i : ℤ) (hi : i ∈ guardedIndices h)
    (hI : IsUnit (interiorDetuning w R h C D x y E s))
    (he : effectiveResonantBlock w R h C D x y E s *ᵥ a = (E : ℂ) • a) :
    harmonicResidualCoeff w R h C D x y E s a i = 0 := by
  obtain ⟨ν,rfl⟩ := guardedWaveCoord_exists hi
  let b := coeffOnGuard w R h C D x y E s a
  let c := guardedWaveCoord h
  have heq := guardedStandingWave_equations w R h C D x y E s a hI he
  have hentry :
      (∑ μ : GuardedWaveIndex h, harmonicEntry w R h C D x y s (c ν) (c μ) * b μ) =
        (E : ℂ)*b ν := by
    rw [Fintype.sum_sum_type]
    cases ν with
    | inl ν =>
      exact congrFun heq.2 ν
    | inr ν =>
      exact (add_comm _ _).trans (congrFun heq.1 ν)
  have hdelta :
      (∑ μ : GuardedWaveIndex h, (if c ν = c μ then (E : ℂ) else 0)*b μ) = (E : ℂ)*b ν := by
    rw [Finset.sum_eq_single_of_mem ν (Finset.mem_univ _)]
    · simp
    · intro μ _ hμ
      simp [show c ν ≠ c μ from fun he => hμ ((guardedWaveCoord_injective hh he).symm)]
  unfold harmonicResidualCoeff
  simp_rw [sub_mul]
  rw [Finset.sum_sub_distrib,hentry,hdelta,sub_self]

theorem distanceToPair_outside (h : ℕ) (i : ℤ) (hi : i ∉ guardedIndices h) :
    h+2 ≤ distanceToPair h i := by
  simp only [guardedIndices,Finset.mem_Icc,not_and_or,not_le] at hi
  unfold distanceToPair
  rw [le_min_iff]
  constructor <;> omega

private theorem distanceToPair_triangle (h : ℕ) (i ν : ℤ) :
    distanceToPair h i ≤ (i-ν).natAbs + distanceToPair h ν := by
  have htri (u : ℤ) : (i-u).natAbs ≤ (i-ν).natAbs + (ν-u).natAbs := by
    rw [show i-u = (i-ν)+(ν-u) by ring]
    exact Int.natAbs_add_le _ _
  unfold distanceToPair
  rw [← Nat.add_min_add_left]
  rw [le_min_iff]
  exact ⟨(min_le_left _ _).trans (by simpa only [sub_zero] using htri 0),
    (min_le_right _ _).trans (htri (h:ℤ))⟩

private theorem coeffOnGuard_bound (α : ℝ) (hα : Irrational α) (R : ℤ)
    (h : ℕ) (C D x y : ℝ) (hC : C ≠ 0) (a : Fin 2 → ℂ) (ν : GuardedWaveIndex h) :
    let w := Real.pi*α
    let E₀ := rowFreeEnergy w R h C 0
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ p : ℝ × ℝ in 𝓝 (E₀,(0:ℝ)),
      ‖coeffOnGuard w R h C D x y p.1 p.2 a ν‖ ≤ K*|p.2|^(distanceToPair h (guardedWaveCoord h ν)) := by
  dsimp only
  cases ν with
  | inr i => exact guardedInteriorAmplitude_bound α hα R h C D x y hC a i
  | inl i =>
    refine ⟨‖a i‖,norm_nonneg _,Eventually.of_forall (fun p => ?_)⟩
    have hz : distanceToPair h (resonantHarmonic h i) = 0 := by
      fin_cases i <;> simp [distanceToPair,resonantHarmonic]
    simp [coeffOnGuard,guardedWaveCoord,hz]

/-- Each exterior harmonic has the manuscript's extra two powers
from the guard distance. There is no diagonal energy term outside. -/
theorem harmonicResidualCoeff_outside_bound (α : ℝ) (hα : Irrational α) (R : ℤ)
    (h : ℕ) (C D x y : ℝ) (hC : C ≠ 0) (a : Fin 2 → ℂ) (i : ℤ)
    (hi : i ∉ guardedIndices h) :
    let w := Real.pi*α
    let E₀ := rowFreeEnergy w R h C 0
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ p : ℝ × ℝ in 𝓝 (E₀,(0:ℝ)),
      ‖harmonicResidualCoeff w R h C D x y p.1 p.2 a i‖ ≤ K*|p.2|^(h+2) := by
  dsimp only
  let w := Real.pi*α
  let E₀ := rowFreeEnergy w R h C 0
  let c := guardedWaveCoord h
  choose K hK hk using coeffOnGuard_bound α hα R h C D x y hC a
  let W (ν : GuardedWaveIndex h) := ‖harmonicEntry w R h C D x y 1 i (c ν)‖ * K ν
  have hW (ν : GuardedWaveIndex h) : 0 ≤ W ν :=
    mul_nonneg (norm_nonneg _) (hK ν)
  have hs : ∀ᶠ p : ℝ × ℝ in 𝓝 (E₀,(0:ℝ)), |p.2| ≤ 1 :=
    (continuous_snd.continuousAt (x := (E₀,(0:ℝ)))).tendsto.eventually abs_eventually_le_one
  refine ⟨∑ ν, W ν,Finset.sum_nonneg (fun ν _ => hW ν),?_⟩
  filter_upwards [eventually_all.mpr hk,hs] with p hp hs'
  unfold harmonicResidualCoeff
  apply (norm_sum_le _ _).trans
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro ν _
  change ‖(harmonicEntry w R h C D x y p.2 i (c ν) -
        if i = c ν then (p.1 : ℂ) else 0) *
      coeffOnGuard w R h C D x y p.1 p.2 a ν‖ ≤ _
  have hn : i ≠ c ν := fun he => hi (he ▸ guardedWaveCoord_mem h ν)
  rw [ite_eq_right hn,sub_zero,harmonicEntry_grading w R h C D x y p.2 i (c ν),
    norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
  have hpow := (distanceToPair_outside h i hi).trans (distanceToPair_triangle h i (c ν))
  calc
    _ ≤ (|p.2|^((i-c ν).natAbs)*‖harmonicEntry w R h C D x y 1 i (c ν)‖) *
        (K ν*|p.2|^(distanceToPair h (c ν))) :=
      mul_le_mul_of_nonneg_left (hp ν) (by positivity)
    _ = W ν*|p.2|^((i-c ν).natAbs+distanceToPair h (c ν)) := by rw [pow_add]; dsimp [W]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (abs_pow_order hs' hpow) (hW ν)

#print axioms harmonicResidualCoeff_eq_zero_inside
#print axioms harmonicResidualCoeff_outside_bound

/-- Zero extension leaves exactly the four exterior harmonics. The
uniform pointwise estimate, including the guard's extra two orders,
holds for the true physical row action. -/
theorem guardedStandingWave_uniform_residual (α : ℝ) (hα : Irrational α) (R : ℤ)
    (h : ℕ) (hh : 0 < h) (C D x y : ℝ) (hC : C ≠ 0) (a : Fin 2 → ℂ) :
    let w := Real.pi*α
    let E₀ := rowFreeEnergy w R h C 0
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ p : ℝ × ℝ in 𝓝 (E₀,(0:ℝ)),
      effectiveResonantBlock w R h C D x y p.1 p.2 *ᵥ a = (p.1 : ℂ) • a →
        ∀ j : ℤ, let f := guardedStandingWave w R h C D x y p.1 p.2 a
        ‖diagonalRowAction α (restoringHops C D x y p.2) 0 f j - (p.1 : ℂ)*f j‖ ≤
          K*|p.2|^(h+2) := by
  dsimp only
  let w := Real.pi*α
  let E₀ := rowFreeEnergy w R h C 0
  let S := haloIndices h \ guardedIndices h
  have hb (i : S) := harmonicResidualCoeff_outside_bound α hα R h C D x y hC a i.val
    (Finset.mem_sdiff.mp i.property).2
  choose K hK hk using hb
  refine ⟨∑ i : S, K i,Finset.sum_nonneg (fun i _ => hK i),?_⟩
  filter_upwards [eventually_all.mpr hk,detuning_isUnit_near α hα R h C D x y hC] with p hp hI he
  intro j
  rw [guardedWave_residual_eq_halo]
  have ht : S ⊆ haloIndices h := Finset.sdiff_subset
  refine le_trans (le_of_eq (congrArg (fun z : ℂ => ‖z‖) (Finset.sum_subset ht ?_).symm)) ?_
  · intro i hi his
    have hg : i ∈ guardedIndices h := by
      by_contra hn
      exact his (Finset.mem_sdiff.mpr ⟨hi,hn⟩)
    rw [harmonicResidualCoeff_eq_zero_inside w R h hh C D x y p.1 p.2 a i hg hI he,zero_mul]
  rw [← Finset.sum_attach S]
  apply (norm_sum_le _ _).trans
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [norm_mul,harmonicWave_norm,mul_one]
  exact hp i

#print axioms guardedStandingWave_uniform_residual

end ExtendedHarper
