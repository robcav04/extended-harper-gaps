import ExtendedHarper.RationalWindingExpansion
import ExtendedHarper.FreeChainMomentum

/-! Fourier selection of whole-period winding terms. -/

noncomputable section
namespace ExtendedHarper
open MeasureTheory

theorem phase_norm (r : ℝ) : ‖Reflection.phase r‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I r

private theorem phase_eq_one_iff (r : ℝ) :
    Reflection.phase r = 1 ↔ ∃ k : ℤ, r = (k : ℝ)*(2*Real.pi) := by
  constructor
  · intro h
    obtain ⟨k,hk⟩ := Complex.exp_eq_one_iff.mp h
    refine ⟨k,?_⟩
    have hki := congrArg Complex.im hk
    simpa [Complex.mul_im] using hki
  · rintro ⟨k,rfl⟩
    exact Reflection.phase_int_twopi k

theorem windingIntegrable (c : ℂ) (n : ℤ) :
    Integrable (fun t : ℝ => c * Reflection.phase ((n : ℝ)*t)) freeMomentumMeasure := by
  let := freeMomentum_probability
  apply Integrable.of_bound (C := ‖c‖)
  · apply Continuous.aestronglyMeasurable
    unfold Reflection.phase
    fun_prop
  · exact Filter.Eventually.of_forall fun t => by simp [phase_norm]

theorem momentum_extract (s : Finset ℤ) (c : ℤ → ℂ) (k : ℤ) (hk : k ∈ s) :
    (∫ t, (∑ n ∈ s, c n * Reflection.phase ((n : ℝ)*t)) *
      Reflection.phase ((-(k : ℤ) : ℝ)*t) ∂freeMomentumMeasure) = c k := by
  have he (t : ℝ) :
      (∑ n ∈ s, c n * Reflection.phase ((n : ℝ)*t)) * Reflection.phase ((-(k : ℤ) : ℝ)*t) =
      ∑ n ∈ s, c n * Reflection.phase (((n-k : ℤ) : ℝ)*t) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro n _
    rw [mul_assoc,← Reflection.phase_add]
    congr 2
    push_cast
    ring
  simp_rw [he]
  rw [integral_finsetSum s (fun n _ => windingIntegrable (c n) (n-k))]
  simp_rw [integral_const_mul,freeMomentum_character_integral]
  rw [Finset.sum_eq_single_of_mem k hk]
  · simp
  · intro n _ hn
    simp [sub_ne_zero.mpr hn]

/-- A finite trigonometric polynomial's coefficients are unique. -/
theorem winding_one_variable_unique (s : Finset ℤ) (f g : ℤ → ℂ)
    (h : ∀ θ : ℝ, ∑ n ∈ s, f n * Reflection.phase ((n : ℝ)*θ) =
      ∑ n ∈ s, g n * Reflection.phase ((n : ℝ)*θ)) (k : ℤ) (hk : k ∈ s) : f k = g k := by
  rw [← momentum_extract s f k hk,← momentum_extract s g k hk]
  simp_rw [h]

theorem winding_two_variable_unique (s : Finset ℤ) (f g : ℤ → ℤ → ℂ)
    (h : ∀ θ φ : ℝ,
      ∑ u ∈ s, ∑ v ∈ s, f u v * Reflection.phase ((u : ℝ)*θ+(v : ℝ)*φ) =
      ∑ u ∈ s, ∑ v ∈ s, g u v * Reflection.phase ((u : ℝ)*θ+(v : ℝ)*φ))
    (u v : ℤ) (hu : u ∈ s) (hv : v ∈ s) : f u v = g u v := by
  apply winding_one_variable_unique s (f u) (g u) _ v hv
  intro φ
  apply winding_one_variable_unique s
    (fun u => ∑ v ∈ s, f u v * Reflection.phase ((v : ℝ)*φ))
    (fun u => ∑ v ∈ s, g u v * Reflection.phase ((v : ℝ)*φ)) _ u hu
  intro θ
  simp only [Reflection.phase_add] at h
  simpa only [Finset.sum_mul,mul_assoc,mul_comm (Reflection.phase ((_:ℝ)*φ))] using h θ φ

theorem windingCoefficient_period (p : ℤ) (q : ℕ) (hq : 0 < q) (t : Hoppings) (z : ℂ)
    (d e : ℝ)
    (h : ∀ θ φ, rationalCharacteristic p q hq (θ+d) (φ+e) t z =
      rationalCharacteristic p q hq θ φ t z)
    (u v : ℤ) (hu : u ∈ windingRange q) (hv : v ∈ windingRange q) :
      windingCoefficient p q hq t z u v * Reflection.phase ((u : ℝ)*d+(v : ℝ)*e) =
        windingCoefficient p q hq t z u v := by
  apply winding_two_variable_unique (windingRange q) _ _ _ u v hu hv
  intro θ φ
  have hr (u v : ℤ) :
      (u : ℝ)*(θ+d)+(v : ℝ)*(φ+e) =
      ((u : ℝ)*d+(v : ℝ)*e)+((u : ℝ)*θ+(v : ℝ)*φ) := by ring
  simpa only [rationalCharacteristic_winding_range,hr,Reflection.phase_add,← mul_assoc] using h θ φ

/-- For reduced p/q, either a coefficient vanishes or each exponent
is divisible by q. This uses both finite block symmetries. -/
theorem windingCoefficient_period_dvd (p : ℤ) (q : ℕ) (hq : 0 < q)
    (hpq : Int.gcd (q : ℤ) p = 1) (t : Hoppings) (z : ℂ) (u v : ℤ)
    (hu : u ∈ windingRange q) (hv : v ∈ windingRange q)
    (hc : windingCoefficient p q hq t z u v ≠ 0) :
    (q : ℤ) ∣ u ∧ (q : ℤ) ∣ v := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hπ : (2*Real.pi : ℝ) ≠ 0 := by positivity
  have h₁ := windingCoefficient_period p q hq t z (horizontalWrapStep q) 0 (by
    intro θ φ
    simpa using rationalCharacteristic_shift_longitudinal p q hq θ φ t z) u v hu hv
  have h₂ := windingCoefficient_period p q hq t z 0 (2*Real.pi*rationalFlux p q) (by
    intro θ φ
    simpa using rationalCharacteristic_shift_transverse p q hq θ φ t z) u v hu hv
  have h₁' := mul_left_cancel₀ hc (h₁.trans (mul_one _).symm)
  have h₂' := mul_left_cancel₀ hc (h₂.trans (mul_one _).symm)
  obtain ⟨k,hk⟩ := (phase_eq_one_iff _).mp h₁'
  obtain ⟨l,hl⟩ := (phase_eq_one_iff _).mp h₂'
  simp only [mul_zero,add_zero,horizontalWrapStep] at hk
  simp only [mul_zero,zero_add,rationalFlux] at hl
  have hku : (u : ℝ) = (q : ℝ)*(k : ℝ) := by
    apply mul_right_cancel₀ hπ
    field_simp at hk
    rw [hk]
  have hlv : (v : ℝ)*(p : ℝ) = (q : ℝ)*(l : ℝ) := by
    apply mul_right_cancel₀ hπ
    field_simp at hl
    rw [hl]
  exact ⟨⟨k,by exact_mod_cast hku⟩,
    Int.dvd_of_dvd_mul_left_of_gcd_one ⟨l,by exact_mod_cast hlv⟩ hpq⟩

def wholeWindingPowers (q : ℕ) : Finset ℤ := {-(q : ℤ),0,(q : ℤ)}

theorem wholeWindingPowers_subset (q : ℕ) : wholeWindingPowers q ⊆ windingRange q := by
  intro i hi
  simp only [wholeWindingPowers,Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl <;> apply Finset.mem_Icc.mpr <;> omega

private theorem wholeWindingPowers_mem_of_dvd {q : ℕ} (hq : 0 < q) {i : ℤ}
    (hi : i ∈ windingRange q) (hd : (q : ℤ) ∣ i) : i ∈ wholeWindingPowers q := by
  obtain ⟨ha,hb⟩ := Finset.mem_Icc.mp hi
  obtain ⟨k,rfl⟩ := hd
  have hq' : 0 < (q : ℤ) := by positivity
  have hk₁ : -1 ≤ k := by
    by_contra! hk
    have h := mul_lt_mul_of_pos_left hk hq'
    linarith
  have hk₂ : k ≤ 1 := by
    by_contra! hk
    have h := mul_lt_mul_of_pos_left hk hq'
    linarith
  have hk : k = -1 ∨ k = 0 ∨ k = 1 := by omega
  rcases hk with rfl | rfl | rfl <;> simp [wholeWindingPowers]

/-- The actual characteristic function has only the nine frequencies
corresponding to $X_U^i X_V^j$ with $|i|,|j|≤1$. -/
theorem rationalCharacteristic_whole_windings (p : ℤ) (q : ℕ) (hq : 0 < q)
    (hpq : Int.gcd (q : ℤ) p = 1) (θ φ : ℝ) (t : Hoppings) (z : ℂ) :
    rationalCharacteristic p q hq θ φ t z =
      ∑ u ∈ wholeWindingPowers q, ∑ v ∈ wholeWindingPowers q,
        windingCoefficient p q hq t z u v * Reflection.phase ((u : ℝ)*θ+(v : ℝ)*φ) := by
  classical
  rw [rationalCharacteristic_winding_range]
  symm
  calc
    _ = ∑ u ∈ wholeWindingPowers q, ∑ v ∈ windingRange q,
        windingCoefficient p q hq t z u v * Reflection.phase ((u : ℝ)*θ+(v : ℝ)*φ) := by
      apply Finset.sum_congr rfl
      intro u hu
      apply Finset.sum_subset (wholeWindingPowers_subset q)
      intro v hv hnv
      have hc : windingCoefficient p q hq t z u v = 0 := by
        by_contra hn
        exact hnv (wholeWindingPowers_mem_of_dvd hq hv
          (windingCoefficient_period_dvd p q hq hpq t z u v
            (wholeWindingPowers_subset q hu) hv hn).2)
      simp [hc]
    _ = _ := by
      apply Finset.sum_subset (wholeWindingPowers_subset q)
      intro u hu hnu
      apply Finset.sum_eq_zero
      intro v hv
      have hc : windingCoefficient p q hq t z u v = 0 := by
        by_contra hn
        exact hnu (wholeWindingPowers_mem_of_dvd hq hu
          (windingCoefficient_period_dvd p q hq hpq t z u v hu hv hn).1)
      simp [hc]

#print axioms rationalCharacteristic_whole_windings

end ExtendedHarper
