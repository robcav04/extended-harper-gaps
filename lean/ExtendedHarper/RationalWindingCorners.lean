import ExtendedHarper.RationalWindingPeriods

/-! Each corner is supported on just one permutation and one label
assignment: a pure circuit along the corresponding diagonal. -/

noncomputable section
namespace ExtendedHarper

private theorem windingExtreme {q : ℕ} (b : Fin q → Fin 3) (c : Fin 3)
    (hc : c ≠ 1) (h : (∑ j, (((b j).val : ℤ)-1)) = (q : ℤ)*((c.val : ℤ)-1)) :
    b = fun _ => c := by
  funext j
  have hr (k : Fin q) : (-1 : ℤ) ≤ ((b k).val : ℤ)-1 ∧ ((b k).val : ℤ)-1 ≤ 1 := by
    have hb := (b k).isLt
    omega
  fin_cases c
  · apply Fin.ext
    change (b j).val = 0
    by_contra hj
    have hh : (∑ _k : Fin q, (-1 : ℤ)) < (∑ k, (((b k).val : ℤ)-1)) :=
      Finset.sum_lt_sum (fun k _ => (hr k).1)
        ⟨j,Finset.mem_univ _,by omega⟩
    simp at hh h
    omega
  · exact False.elim (hc rfl)
  · apply Fin.ext
    change (b j).val = 2
    by_contra hj
    have hbj := (b j).isLt
    have hh : ((∑ k, (((b k).val : ℤ)-1))) < ∑ _k : Fin q, (1 : ℤ) :=
      Finset.sum_lt_sum (fun k _ => (hr k).2)
        ⟨j,Finset.mem_univ _,by omega⟩
    simp at hh h
    omega

/-- Any coefficient on a maximal-period winding is independent of
the spectral parameter. An extreme displacement in either coordinate
forces every row to use a hop, not the stationary energy label. -/
theorem windingCoefficient_extreme_energy_independent
    (p : ℤ) (q : ℕ) (hq : 0 < q) (t : Hoppings) (z z' : ℂ) (u v : ℤ)
    (he : u = -(q : ℤ) ∨ u = (q : ℤ) ∨ v = -(q : ℤ) ∨ v = (q : ℤ)) :
    windingCoefficient p q hq t z u v = windingCoefficient p q hq t z' u v := by
  classical
  unfold windingCoefficient
  apply Finset.sum_congr rfl
  intro σ _
  apply Finset.sum_congr rfl
  intro a _
  split_ifs with h <;> try rfl
  unfold windingTerm
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  have hstep : (a j).1 ≠ 1 ∨ (a j).2 ≠ 1 := by
    rcases he with hu | hu | hv | hv
    · left
      have hm : (∑ k, (((a k).1.val : ℤ)-1)) = (q : ℤ)*(((0 : Fin 3).val : ℤ)-1) := by
        simpa [windingX, windingDisplacement, hu] using h.1
      rw [congrFun (windingExtreme _ 0 (by decide) hm) j]
      decide
    · left
      have hm : (∑ k, (((a k).1.val : ℤ)-1)) = (q : ℤ)*(((2 : Fin 3).val : ℤ)-1) := by
        simpa [windingX, windingDisplacement, hu] using h.1
      rw [congrFun (windingExtreme _ 2 (by decide) hm) j]
      decide
    · right
      have hm : (∑ k, (((a k).2.val : ℤ)-1)) = (q : ℤ)*(((0 : Fin 3).val : ℤ)-1) := by
        simpa [windingY, windingDisplacement, hv] using h.2
      rw [congrFun (windingExtreme _ 0 (by decide) hm) j]
      decide
    · right
      have hm : (∑ k, (((a k).2.val : ℤ)-1)) = (q : ℤ)*(((2 : Fin 3).val : ℤ)-1) := by
        simpa [windingY, windingDisplacement, hv] using h.2
      rw [congrFun (windingExtreme _ 2 (by decide) hm) j]
      decide
  rcases hstep with hx | hy
  · simp [windingEntry,windingWeight,hx]
  · simp [windingEntry,windingWeight,hy]

/-- All eight noncentral coefficients of the whole-period determinant
are energy-independent, including periods one and two. -/
theorem windingCoefficient_noncentral_energy_independent
    (p : ℤ) (q : ℕ) (hq : 0 < q) (t : Hoppings) (z z' : ℂ) (u v : ℤ)
    (hu : u ∈ wholeWindingPowers q) (hv : v ∈ wholeWindingPowers q)
    (h : ¬ (u = 0 ∧ v = 0)) :
    windingCoefficient p q hq t z u v = windingCoefficient p q hq t z' u v := by
  apply windingCoefficient_extreme_energy_independent p q hq t z z' u v
  simp only [wholeWindingPowers,Finset.mem_insert,Finset.mem_singleton] at hu hv
  rcases hu with hu | hu | hu
  · exact Or.inl hu
  · rcases hv with hv | hv | hv
    · exact Or.inr (Or.inr (Or.inl hv))
    · exact (h ⟨hu,hv⟩).elim
    · exact Or.inr (Or.inr (Or.inr hv))
  · exact Or.inr (Or.inl hu)

/-- The exact Chambers separation: the central coefficient contains
all energy dependence; the eight wrap coefficients can be taken at
zero energy. -/
theorem rationalCharacteristic_central_add_wraps (p : ℤ) (q : ℕ) (hq : 0 < q)
    (hpq : Int.gcd (q : ℤ) p = 1) (θ φ : ℝ) (t : Hoppings) (z : ℂ) :
    rationalCharacteristic p q hq θ φ t z = windingCoefficient p q hq t z 0 0 +
      ∑ u ∈ wholeWindingPowers q, ∑ v ∈ wholeWindingPowers q,
        if u = 0 ∧ v = 0 then 0 else
          windingCoefficient p q hq t 0 u v * Reflection.phase ((u : ℝ)*θ+(v : ℝ)*φ) := by
  classical
  rw [rationalCharacteristic_whole_windings p q hq hpq]
  let P := windingCoefficient p q hq t z 0 0
  have h0 : (0 : ℤ) ∈ wholeWindingPowers q := by simp [wholeWindingPowers]
  have hsplit :
      (∑ u ∈ wholeWindingPowers q, ∑ v ∈ wholeWindingPowers q,
        if u = 0 ∧ v = 0 then P else (0 : ℂ)) = P := by
    rw [Finset.sum_eq_single_of_mem 0 h0 (by intro u _ hu; simp [hu])]
    simp [h0]
  change _ = P + _
  rw [← hsplit,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u hu
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v hv
  by_cases h : u = 0 ∧ v = 0
  · obtain ⟨rfl,rfl⟩ := h
    simp [P, Reflection.phase]
  · rw [if_neg h,if_neg h,zero_add,
      windingCoefficient_noncentral_energy_independent p q hq t z 0 u v hu hv h]

theorem windingCoefficient_corner (p : ℤ) (q : ℕ) (hq : 0 < q) (t : Hoppings) (z : ℂ)
    (c : WindingStep) (hx : c.1 ≠ 1) (hy : c.2 ≠ 1) :
    windingCoefficient p q hq t z ((q : ℤ)*(windingDisplacement c).1) ((q : ℤ)*(windingDisplacement c).2) =
      windingTerm p q hq t z (blockSiteShift q hq (windingDisplacement c).1) (fun _ => c) := by
  classical
  let a₀ : Fin q → WindingStep := fun _ => c
  let σ₀ := blockSiteShift q hq (windingDisplacement c).1
  have hw (a : Fin q → WindingStep) :
      (windingX a = (q : ℤ)*(windingDisplacement c).1 ∧
        windingY a = (q : ℤ)*(windingDisplacement c).2) ↔ a = a₀ := by
    constructor
    · rintro ⟨ha,hb⟩
      have he := windingExtreme (fun j => (a j).1) c.1 hx ha
      have hf := windingExtreme (fun j => (a j).2) c.2 hy hb
      funext j
      exact Prod.ext (congrFun he j) (congrFun hf j)
    · intro ha
      subst a
      simp [windingX,windingY,a₀]
  unfold windingCoefficient
  simp_rw [hw]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [Finset.sum_eq_single_of_mem σ₀ (Finset.mem_univ σ₀)]
  intro σ _ hσ
  have hj : ∃ j, σ j ≠ σ₀ j := by
    by_contra! h
    exact hσ (Equiv.ext h)
  obtain ⟨j,hj⟩ := hj
  have he : windingEntry p q hq 0 0 t z j (σ j) (a₀ j) = 0 := by
    exact mul_eq_zero_of_right _ (ite_eq_right (Ne.symm hj))
  unfold windingTerm
  rw [Finset.prod_eq_zero (Finset.mem_univ j) he,smul_zero]

/-- Even at periods one and two, where several steps may coincide in a
matrix entry, a corner coefficient has precisely the magnitude of its
diagonal hopping to the qth power. -/
theorem windingCoefficient_corner_norm (p : ℤ) (q : ℕ) (hq : 0 < q)
    (t : Hoppings) (z : ℂ) (c : WindingStep) (hx : c.1 ≠ 1) (hy : c.2 ≠ 1) :
    ‖windingCoefficient p q hq t z ((q : ℤ)*(windingDisplacement c).1)
      ((q : ℤ)*(windingDisplacement c).2)‖ =
      (if c.1 = c.2 then |t.northeast| else |t.southeast|)^q := by
  rw [windingCoefficient_corner p q hq t z c hx hy]
  unfold windingTerm
  rw [Units.smul_def,norm_zsmul (𝕜 := ℝ)]
  have hs (σ : Equiv.Perm (Fin q)) : ‖((Equiv.Perm.sign σ : ℤ) : ℝ)‖ = 1 := by
    rw [Real.norm_eq_abs,← Int.cast_abs,Equiv.Perm.sign_abs,Int.cast_one]
  rw [hs,one_mul,norm_prod]
  have hj (j : Fin q) :
      ‖windingEntry p q hq 0 0 t z j (blockSiteShift q hq (windingDisplacement c).1 j) c‖ =
        if c.1 = c.2 then |t.northeast| else |t.southeast| := by
    unfold windingEntry rationalBlockHop
    rw [ite_eq_left (show blockIndex q hq ((j.val : ℤ)+(windingDisplacement c).1) = blockSiteShift q hq (windingDisplacement c).1 j from rfl)]
    simp only [Complex.norm_mul,blockHopPhase,phase_norm,mul_one,windingWeight,hx,hy,ite_false]
    split_ifs <;> simp
  simp [hj]

theorem windingCoefficient_southeast_norm (p : ℤ) (q : ℕ) (hq : 0 < q)
    {C D x y s : ℝ} (hC : 0 < C) (z : ℂ) :
    ‖windingCoefficient p q hq (restoringHops C D x y s) z (q : ℤ) (-(q : ℤ))‖ = C^q := by
  simpa [windingDisplacement,restoringHops,abs_of_pos hC] using
    windingCoefficient_corner_norm p q hq (restoringHops C D x y s) z (2,0)
      (by decide) (by decide)

theorem windingCoefficient_corner_bound (p : ℤ) (q : ℕ) (hq : 0 < q)
    {C D x y s : ℝ} (hC : 0 < C) (hD : |D| ≤ C) (hs : s ∈ Set.Icc 0 1)
    (z : ℂ) (c : WindingStep) (hx : c.1 ≠ 1) (hy : c.2 ≠ 1) :
    ‖windingCoefficient p q hq (restoringHops C D x y s) z
      ((q : ℤ)*(windingDisplacement c).1) ((q : ℤ)*(windingDisplacement c).2)‖ ≤ C^q := by
  rw [windingCoefficient_corner_norm p q hq _ z c hx hy]
  simp only [restoringHops]
  split_ifs
  · rw [abs_mul,abs_of_nonneg (sq_nonneg s)]
    have hs' : s^2 ≤ 1 := by nlinarith [mul_nonneg hs.1 (sub_nonneg.mpr hs.2),hs.2]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    calc
      s^2 * |D| ≤ 1 * |D| := mul_le_mul_of_nonneg_right hs' (abs_nonneg D)
      _ ≤ C := by simpa using hD
  · simp [abs_of_pos hC]

end ExtendedHarper
