import ExtendedHarper.PhaseLiftEstimates
import ExtendedHarper.GuardLeakage
import ExtendedHarper.ResponseWaveBasis

/-! Complex-offset lift of the tridiagonal guarded harmonic modes.
The bounds are uniform in the site and phase and retain explicit
finite-block norm hypotheses. -/

noncomputable section
namespace ExtendedHarper
open scoped Matrix Matrix.Norms.Operator BigOperators ComplexConjugate

/-- The two complex offsets use the same center as the real finite pair. -/
def responseOffset (t₀ μ v : ℝ) (Y : ℂ) : Bool → ℂ
  | true => (t₀ : ℂ) + Complex.I*(μ : ℂ)*Y/(v : ℂ)
  | false => (t₀ : ℂ) - Complex.I*(μ : ℂ)*Y/(v : ℂ)

def responseRatio (X Y ε : ℂ) : Bool → ℂ
  | true => ε*(X + Complex.I*Y)
  | false => ε*(X - Complex.I*Y)

/-- The same two Laurent hopping directions as the harmonic defect. -/
def complexGuardBand (w y : ℝ) (R : ℤ) (h : ℕ) (u v t : ℂ) (i j : ℤ) : ℂ :=
  let k := Complex.exp ((t + (harmonicMomentum w R h j : ℂ))*Complex.I)
  let q := Reflection.phase w
  if i = j+1 then laurentHop u v y (k*q)
  else if i = j-1 then laurentReverse u v y (k*conj q)
  else 0

def complexGuardFreeInverse (w C s : ℝ) (R : ℤ) (h : ℕ) (u v t E : ℂ)
    (j : ℤ) : ℂ :=
  let k := Complex.exp ((t + (harmonicMomentum w R h j : ℂ))*Complex.I)
  let c := reflectedConstant C s u v
  (E - (c*k + conj c*k⁻¹))⁻¹

/-- Neumann matrix on nonresonant guarded indices and its two insertion
columns, including the initial factor of s. -/
def complexGuardQ (w C s y : ℝ) (R : ℤ) (h : ℕ) (u v t E : ℂ) :
    Matrix (HarmonicInterior h) (HarmonicInterior h) ℂ :=
  fun i j => complexGuardFreeInverse w C s R h u v t E i.val *
    (s : ℂ) * complexGuardBand w y R h u v t i.val j.val

def complexGuardF (w C s y : ℝ) (R : ℤ) (h : ℕ) (u v t E : ℂ) :
    Matrix (HarmonicInterior h) (Fin 2) ℂ :=
  fun i j => complexGuardFreeInverse w C s R h u v t E i.val *
    (s : ℂ) * complexGuardBand w y R h u v t i.val (resonantHarmonic h j)

def complexGuardLift (w C s y : ℝ) (R : ℤ) (h : ℕ) (u v t E : ℂ)
    (f : Fin 2 → ℂ) : HarmonicInterior h → ℂ :=
  (Ring.inverse (1-complexGuardQ w C s y R h u v t E) *
    complexGuardF w C s y R h u v t E) *ᵥ f

private theorem complexGuardBand_far (w y : ℝ) (R : ℤ) (h : ℕ) (u v t : ℂ)
    (i j : ℤ) (hij : j+1 < i ∨ i+1 < j) :
    complexGuardBand w y R h u v t i j = 0 := by
  simp [complexGuardBand, show i ≠ j+1 by omega, show i ≠ j-1 by omega]

/-- Uniform coefficient bounds for the complex guarded lift. A distance
of n+1 to both resonant sites costs at least n+1 hopping factors. -/
theorem complexGuardLift_bound (w C s y : ℝ) (R : ℤ) (h n : ℕ) (u v t E : ℂ)
    (f : Fin 2 → ℂ) (i : HarmonicInterior h) (M L U : ℝ)
    (hsmall : ‖complexGuardQ w C s y R h u v t E‖ ≤ 1/2)
    (hQ : ‖complexGuardQ w C s y R h u v t E‖ ≤ M*|s|)
    (hF : ‖complexGuardF w C s y R h u v t E‖ ≤ L*|s|)
    (hf : ∀ j, ‖f j‖ ≤ U)
    (hd : ∀ j : Fin 2, resonantHarmonic h j+(n : ℤ)+1 ≤ i.val ∨
      i.val+(n : ℤ)+1 ≤ resonantHarmonic h j) :
    ‖complexGuardLift w C s y R h u v t E f i‖ ≤ 4*M^n*L*U*|s|^(n+1) := by
  let Q := complexGuardQ w C s y R h u v t E
  let F := complexGuardF w C s y R h u v t E
  let G := Ring.inverse (1-Q)*F
  have hQzero (p q : HarmonicInterior h) (hpq : q.val+1 < p.val ∨ p.val+1 < q.val) :
      Q p q = 0 := by
    dsimp only [Q, complexGuardQ]
    rw [complexGuardBand_far _ _ _ _ _ _ _ _ _ hpq, mul_zero]
  have hFzero (p : HarmonicInterior h) (q : Fin 2)
      (hpq : resonantHarmonic h q+1 < p.val ∨ p.val+1 < resonantHarmonic h q) :
      F p q = 0 := by
    dsimp only [F, complexGuardF]
    rw [complexGuardBand_far _ _ _ _ _ _ _ _ _ hpq, mul_zero]
  change ‖(G *ᵥ f) i‖ ≤ _
  rw [Matrix.mulVec, dotProduct]
  calc
    _ ≤ ∑ j : Fin 2, ‖G i j * f j‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin 2, (2*M^n*L)*|s|^(n+1)*U := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul]
      exact mul_le_mul (guard_neumann_bound Subtype.val (resonantHarmonic h)
        Q F hQzero hFzero hsmall hQ hF n i j (hd j)) (hf j) (norm_nonneg _)
        ((norm_nonneg _).trans (guard_neumann_bound Subtype.val (resonantHarmonic h)
          Q F hQzero hFzero hsmall hQ hF n i j (hd j)))
    _ = _ := by simp; ring

/-- Specializing the distance to either physical cut gives the
outer coefficients at order `s^(h+1)`. -/
theorem complexGuardLift_end_bound (w C s y : ℝ) (R : ℤ) (h : ℕ) (u v t E : ℂ)
    (f : Fin 2 → ℂ) (e : Fin 2) (M L U : ℝ)
    (hsmall : ‖complexGuardQ w C s y R h u v t E‖ ≤ 1/2)
    (hQ : ‖complexGuardQ w C s y R h u v t E‖ ≤ M*|s|)
    (hF : ‖complexGuardF w C s y R h u v t E‖ ≤ L*|s|)
    (hf : ∀ j, ‖f j‖ ≤ U) :
    ‖complexGuardLift w C s y R h u v t E f (guardEnd h e)‖ ≤
      4*M^h*L*U*|s|^(h+1) := by
  apply complexGuardLift_bound w C s y R h h u v t E f _ M L U hsmall hQ hF hf
  intro j
  dsimp only [guardEnd, resonantHarmonic]
  split_ifs <;> omega

/-- The pair imported into guarded order; this permits either sign of
the filling label. The first argument is the index of the positive carrier. -/
def responsePair (iPlus : Fin 2) (r : ℂ) : Fin 2 → ℂ :=
  fun i => if i = iPlus then 1 else r

/-- Reconstructed coefficients, rephased relative to the
positive carrier, with no coefficient outside the finite guard. -/
def responseLiftCoefficients (w C s y φ : ℝ) (R : ℤ) (h : ℕ) (u v t E r : ℂ)
    (iPlus iMinus : Fin 2) : ℤ →₀ ℂ :=
  let νPlus := resonantHarmonic h iPlus
  let phase (ν : ℤ) := Reflection.phase (((ν-νPlus : ℤ) : ℝ)*φ)
  Finsupp.single νPlus 1 +
    Finsupp.single (resonantHarmonic h iMinus) (phase (resonantHarmonic h iMinus)*r) +
    ∑ i : HarmonicInterior h, Finsupp.single i.val
      (phase i.val * complexGuardLift w C s y R h u v t E (responsePair iPlus r) i)

private theorem response_mem_pair (h : ℕ) (i : HarmonicInterior h) (j : Fin 2) :
    i.val ≠ resonantHarmonic h j := by
  have hi := (Finset.mem_filter.mp i.property).2
  fin_cases j
  · exact hi.1
  · exact hi.2

private theorem response_demod_single (w : ℝ) (R : ℤ) (h : ℕ)
    (t : ℂ) (j ν : ℤ) (z : ℂ) :
    harmonicWave w R h t j (Finsupp.single ν z) / complexCarrier t j =
      z * Reflection.phase (harmonicMomentum w R h ν * (j : ℝ)) := by
  simp only [harmonicWave, Finsupp.linearCombination_single, smul_eq_mul]
  change z * complexCarrier (t + (harmonicMomentum w R h ν : ℂ)) j /
      complexCarrier t j = _
  have he : complexCarrier (t + (harmonicMomentum w R h ν : ℂ)) j =
      complexCarrier t j * Reflection.phase (harmonicMomentum w R h ν*(j : ℝ)) := by
    unfold complexCarrier Reflection.phase
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [he]
  field_simp [complexCarrier, Complex.exp_ne_zero]

/-- Profile at every site, with the two resonant entries,
complex offset, and the contribution of all eliminated sites estimated
by the tridiagonal Neumann response. The two momentum identities state
only the choice of representatives of the two resonant carriers. -/
theorem responseLift_profile (w C s y φ k : ℝ) (R : ℤ) (h : ℕ)
    (u v t E r : ℂ) (iPlus iMinus : Fin 2) (M L U : ℝ)
    (hsmall : ‖complexGuardQ w C s y R h u v t E‖ ≤ 1/2)
    (hQ : ‖complexGuardQ w C s y R h u v t E‖ ≤ M*|s|)
    (hF : ‖complexGuardF w C s y R h u v t E‖ ≤ L*|s|)
    (hU : 1 ≤ U) (hr : ‖r‖ ≤ U)
    (m : ℤ) (hm : resonantHarmonic h iMinus - resonantHarmonic h iPlus = m)
    (hk₁ : ∀ j : ℤ, Reflection.phase (harmonicMomentum w R h (resonantHarmonic h iPlus)*(j : ℝ)) =
      Reflection.phase ((j : ℝ)*k))
    (hk₂ : ∀ j : ℤ, Reflection.phase (harmonicMomentum w R h (resonantHarmonic h iMinus)*(j : ℝ)) =
      Reflection.phase (-(j : ℝ)*k))
    (j : ℤ) :
    let a := responseLiftCoefficients w C s y φ R h u v t E r iPlus iMinus
    ‖harmonicWave w R h t j a / complexCarrier t j -
        responseCarrier k (Reflection.phase ((m : ℝ)*φ)) r j‖ ≤
      (Fintype.card (HarmonicInterior h) : ℝ)*4*L*U*|s| := by
  dsimp only
  let z := complexGuardLift w C s y R h u v t E (responsePair iPlus r)
  let g (ν : ℤ) := Reflection.phase (((ν-resonantHarmonic h iPlus : ℤ) : ℝ)*φ)
  have hf (l : Fin 2) : ‖responsePair iPlus r l‖ ≤ U := by
    unfold responsePair
    split
    · simpa only [norm_one] using hU
    · exact hr
  have hz (i : HarmonicInterior h) : ‖z i‖ ≤ 4*L*U*|s| := by
    simpa only [pow_zero, mul_one, Nat.zero_add, pow_one, z] using
      complexGuardLift_bound w C s y R h 0 u v t E _ i M L U hsmall hQ hF hf
        (fun l => by have hn := response_mem_pair h i l; omega)
  simp only [responseLiftCoefficients, map_add, map_sum, add_div, Finset.sum_div,
    response_demod_single, one_mul, hk₁, hk₂, hm]
  change ‖Reflection.phase ((j : ℝ)*k) +
    Reflection.phase ((m : ℝ)*φ)*r*Reflection.phase (-(j : ℝ)*k) +
    (∑ i : HarmonicInterior h, g i.val*z i*
      Reflection.phase (harmonicMomentum w R h i.val*(j : ℝ))) -
    responseCarrier k (Reflection.phase ((m : ℝ)*φ)) r j‖ ≤ _
  rw [responseCarrier, add_sub_cancel_left]
  calc
    _ ≤ ∑ i : HarmonicInterior h, ‖g i.val*z i*
        Reflection.phase (harmonicMomentum w R h i.val*(j : ℝ))‖ := norm_sum_le _ _
    _ ≤ ∑ _ : HarmonicInterior h, 4*L*U*|s| := by
      apply Finset.sum_le_sum
      intro i _
      simp only [norm_mul, show ‖g i.val‖ = 1 from phase_norm _, phase_norm, one_mul, mul_one]
      exact hz i
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]; ring

private theorem response_sum_single_apply {I : Type*} [Fintype I]
    (p : I → ℤ) (f : I → ℂ) (j : ℤ) :
    (∑ i : I, Finsupp.single (p i) (f i)) j =
      ∑ i : I, if p i = j then f i else 0 := by
  change (Finsupp.lapply (R := ℂ) (M := ℂ) j) (∑ i : I, Finsupp.single (p i) (f i)) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => Finsupp.single_apply

theorem responseLiftCoefficients_outside (w C s y φ : ℝ) (R : ℤ) (h : ℕ)
    (u v t E r : ℂ) (iPlus iMinus : Fin 2) (j : ℤ)
    (hj : j < -(h : ℤ)-1 ∨ 2*(h : ℤ)+1 < j) :
    responseLiftCoefficients w C s y φ R h u v t E r iPlus iMinus j = 0 := by
  have he (i : Fin 2) : resonantHarmonic h i ≠ j := by
    dsimp only [resonantHarmonic]
    have hn : 0 ≤ (h : ℤ) := by exact_mod_cast Nat.zero_le h
    split_ifs <;> omega
  simp only [responseLiftCoefficients, Finsupp.add_apply, Finsupp.single_apply,
    he, ite_false, zero_add]
  rw [response_sum_single_apply]
  apply Finset.sum_eq_zero
  intro i _
  have hi := Finset.mem_Icc.mp (Finset.mem_filter.mp i.property).1
  rw [ite_eq_right (show i.val ≠ j by omega)]

theorem responseLiftCoefficients_interior (w C s y φ : ℝ) (R : ℤ) (h : ℕ)
    (u v t E r : ℂ) (iPlus iMinus : Fin 2) (i : HarmonicInterior h) :
    responseLiftCoefficients w C s y φ R h u v t E r iPlus iMinus i.val =
      Reflection.phase (((i.val-resonantHarmonic h iPlus : ℤ) : ℝ)*φ) *
        complexGuardLift w C s y R h u v t E (responsePair iPlus r) i := by
  simp only [responseLiftCoefficients, Finsupp.add_apply, Finsupp.single_apply,
    Ne.symm (response_mem_pair h i iPlus),
    Ne.symm (response_mem_pair h i iMinus), ite_false, zero_add]
  rw [response_sum_single_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    exact ite_eq_right (fun hh => hj (Subtype.ext hh))
  · simp

/-- One further hop leaves the guard. The two halo entries of the
complex residual cost (h+2) powers, one more than the cut amplitudes. -/
theorem responseLift_halo_bound (w C s y φ : ℝ) (R : ℤ) (h : ℕ)
    (u v t E r : ℂ) (iPlus iMinus : Fin 2) (M L U H : ℝ)
    (hsmall : ‖complexGuardQ w C s y R h u v t E‖ ≤ 1/2)
    (hQ : ‖complexGuardQ w C s y R h u v t E‖ ≤ M*|s|)
    (hF : ‖complexGuardF w C s y R h u v t E‖ ≤ L*|s|)
    (hU : 1 ≤ U) (hr : ‖r‖ ≤ U)
    (hH : ∀ i j, ‖complexGuardBand w y R h u v t i j‖ ≤ H) :
    let lo := -(h : ℤ)-1
    let hi := 2*(h : ℤ)+1
    let a := responseLiftCoefficients w C s y φ R h u v t E r iPlus iMinus
    let Def := harmonicDefect w C s y φ R h u v t E a
    ‖Def (lo-1)‖ ≤ 4*M^h*L*U*H*|s|^(h+2) ∧
      ‖Def (hi+1)‖ ≤ 4*M^h*L*U*H*|s|^(h+2) := by
  intro lo hi a Def
  let k (j : ℤ) := Complex.exp ((t + (harmonicMomentum w R h j : ℂ))*Complex.I)
  have haul (j : ℤ) (hj : j < lo ∨ hi < j) : a j = 0 :=
    responseLiftCoefficients_outside w C s y φ R h u v t E r iPlus iMinus j hj
  have hf (l : Fin 2) : ‖responsePair iPlus r l‖ ≤ U := by
    unfold responsePair
    split
    · simpa only [norm_one] using hU
    · exact hr
  have hent (e : Fin 2) :
      ‖a (guardEnd h e).val‖ ≤ 4*M^h*L*U*|s|^(h+1) := by
    rw [show a = _ from rfl, responseLiftCoefficients_interior,
      norm_mul, phase_norm, one_mul]
    exact complexGuardLift_end_bound w C s y R h u v t E _ e M L U hsmall hQ hF hf
  have hlo : ‖a lo‖ ≤ 4*M^h*L*U*|s|^(h+1) := by
    simpa only [guardEnd, ite_true, lo] using hent (0 : Fin 2)
  have hhi : ‖a hi‖ ≤ 4*M^h*L*U*|s|^(h+1) := by
    simpa only [guardEnd, one_ne_zero, ite_false, hi] using hent (1 : Fin 2)
  have hsR : ‖laurentReverse u v y (k lo*conj (Reflection.phase w))‖ ≤ H := by
    simpa only [complexGuardBand, ite_eq_right (show lo-1 ≠ lo+1 by omega), ite_true, k]
      using hH (lo-1) lo
  have hsF : ‖laurentHop u v y (k hi*Reflection.phase w)‖ ≤ H := by
    simpa only [complexGuardBand, ite_true, k] using hH (hi+1) hi
  have hopper (z P : ℂ) (hz : ‖z‖ ≤ 4*M^h*L*U*|s|^(h+1)) (hP : ‖P‖ ≤ H)
      (θ : ℝ) :
      ‖-(z*((s : ℂ)*Reflection.phase θ*P))‖ ≤ 4*M^h*L*U*H*|s|^(h+2) := by
    simp only [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, phase_norm, mul_one]
    calc
      _ ≤ (4*M^h*L*U*|s|^(h+1)) * (|s| * H) :=
        mul_le_mul hz (mul_le_mul_of_nonneg_left hP (abs_nonneg _)) (by positivity)
          ((norm_nonneg _).trans hz)
      _ = _ := by rw [show h+2 = (h+1)+1 by omega, pow_succ]; ring
  have span : lo ≤ hi := by dsimp [lo, hi]; omega
  have el : Def (lo-1) =
      -(a lo*((s : ℂ)*Reflection.phase (-φ)*
        laurentReverse u v y (k lo*conj (Reflection.phase w)))) := by
    dsimp only [Def]
    rw [harmonicDefect_apply, haul (lo-1) (Or.inl (by omega)),
      haul (lo-1-1) (Or.inl (by omega)), sub_add_cancel]
    ring
  have eh : Def (hi+1) =
      -(a hi*((s : ℂ)*Reflection.phase φ*laurentHop u v y (k hi*Reflection.phase w))) := by
    dsimp only [Def]
    rw [harmonicDefect_apply, haul (hi+1) (Or.inr (by omega)),
      haul (hi+1+1) (Or.inr (by omega)), add_sub_cancel_right]
    ring
  rw [el, eh]
  exact ⟨hopper _ _ hlo hsR _, hopper _ _ hhi hsF _⟩

private theorem response_phase_add_period (p : ℝ) (n j : ℤ) :
    Reflection.phase ((p+(n : ℝ)*(2*Real.pi))*(j : ℝ)) = Reflection.phase (p*(j : ℝ)) := by
  have he : (p+(n : ℝ)*(2*Real.pi))*(j : ℝ) =
      p*(j : ℝ) + ((n*j : ℤ) : ℝ)*(2*Real.pi) := by push_cast; ring
  rw [he, Reflection.phase_add, Reflection.phase_int_twopi, mul_one]

/-- The correct carrier order for either sign of the filling parameter.
In particular the phase difference is the signed label, not its modulus. -/
theorem response_resonant_order (w : ℝ) (R m : ℤ) (h : ℕ)
    (hm : m = (h : ℤ) ∨ m = -(h : ℤ)) :
    let k := (R : ℝ)*Real.pi - (m : ℝ)*w
    ∃ iPlus iMinus : Fin 2,
      iPlus ≠ iMinus ∧ resonantHarmonic h iMinus - resonantHarmonic h iPlus = m ∧
      (∀ j : ℤ, Reflection.phase (harmonicMomentum w R h (resonantHarmonic h iPlus)*(j : ℝ)) =
        Reflection.phase ((j : ℝ)*k)) ∧
      (∀ j : ℤ, Reflection.phase (harmonicMomentum w R h (resonantHarmonic h iMinus)*(j : ℝ)) =
        Reflection.phase (-(j : ℝ)*k)) := by
  intro k
  have hp0 : harmonicMomentum w R h (resonantHarmonic h 0) =
      (R : ℝ)*Real.pi-(h : ℝ)*w := by simp [harmonicMomentum, resonantHarmonic, sub_eq_add_neg]
  have hp1 : harmonicMomentum w R h (resonantHarmonic h 1) =
      (R : ℝ)*Real.pi+(h : ℝ)*w := by
    simp only [harmonicMomentum, resonantHarmonic, one_ne_zero, ite_false, Int.cast_natCast]
    ring
  rcases hm with hm|hm
  · have hk : k = (R : ℝ)*Real.pi-(h : ℝ)*w := by simp [k, hm]
    refine ⟨0, 1, by decide, by simp [resonantHarmonic, hm], ?_, ?_⟩
    · intro j; rw [hp0, ← hk, mul_comm]
    · intro j
      rw [hp1, show (R : ℝ)*Real.pi+(h : ℝ)*w = -k+(R : ℝ)*(2*Real.pi) by rw [hk]; ring,
        response_phase_add_period]
      congr 1; ring
  · have hk : k = (R : ℝ)*Real.pi+(h : ℝ)*w := by simp [k, hm]
    refine ⟨1, 0, by decide, by simp [resonantHarmonic, hm], ?_, ?_⟩
    · intro j; rw [hp1, ← hk, mul_comm]
    · intro j
      rw [hp0, show (R : ℝ)*Real.pi-(h : ℝ)*w = -k+(R : ℝ)*(2*Real.pi) by rw [hk]; ring,
        response_phase_add_period]
      congr 1; ring

/-- The explicit complex Neumann lift solves the eliminated Laurent
equations, with the correct factor of s in both blocks and without
conjugating the complex-offset carrier. -/
theorem complexGuardLift_solves (w C s y : ℝ) (R : ℤ) (h : ℕ)
    (u v t E : ℂ) (f : Fin 2 → ℂ)
    (hsmall : ‖complexGuardQ w C s y R h u v t E‖ ≤ 1/2)
    (hn : ∀ i : HarmonicInterior h, complexGuardFreeInverse w C s R h u v t E i.val ≠ 0)
    (i : HarmonicInterior h) :
    let z := complexGuardLift w C s y R h u v t E f
    let B := complexGuardBand w y R h u v t
    (complexGuardFreeInverse w C s R h u v t E i.val)⁻¹ * z i =
      (∑ j : HarmonicInterior h, (s : ℂ)*B i.val j.val*z j) +
        ∑ l : Fin 2, (s : ℂ)*B i.val (resonantHarmonic h l)*f l := by
  intro z B
  let Q := complexGuardQ w C s y R h u v t E
  let F := complexGuardF w C s y R h u v t E
  have hunit : IsUnit (1-Q) := ⟨Units.oneSub Q (hsmall.trans_lt (by norm_num)), rfl⟩
  have hh : (1-Q) *ᵥ z = F *ᵥ f := by
    change (1-Q) *ᵥ ((Ring.inverse (1-Q)*F) *ᵥ f) = _
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Ring.mul_inverse_cancel _ hunit, Matrix.one_mul]
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_iff_eq_add] at hh
  have hrow := congrFun hh i
  let A := complexGuardFreeInverse w C s R h u v t E i.val
  change z i = (F *ᵥ f) i + (Q *ᵥ z) i at hrow
  have hQi : (Q *ᵥ z) i = A * (∑ j : HarmonicInterior h, (s : ℂ)*B i.val j.val*z j) := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Q, complexGuardQ, B, A]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hFi : (F *ᵥ f) i = A * (∑ l : Fin 2, (s : ℂ)*B i.val (resonantHarmonic h l)*f l) := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, F, complexGuardF, B, A]
    apply Finset.sum_congr rfl
    intro j _
    ring
  change A⁻¹ * z i = _
  rw [hrow, hQi, hFi, ← mul_add, ← mul_assoc, inv_mul_cancel₀ (hn i), one_mul, add_comm]

end ExtendedHarper
