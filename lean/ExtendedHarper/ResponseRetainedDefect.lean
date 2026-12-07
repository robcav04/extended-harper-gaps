import ExtendedHarper.ResponseLiftBounds

/-! The phase-rotated physical defect on retained modes equals
the unphased Laurent block equations. Only the resonant Schur remainder
needs an analytic estimate. -/

noncomputable section
namespace ExtendedHarper
open scoped BigOperators ComplexConjugate Matrix Matrix.Norms.Operator

def responseGauge (νPlus : ℤ) (φ : ℝ) (ν : ℤ) : ℂ :=
  Reflection.phase (((ν-νPlus : ℤ) : ℝ)*φ)

private theorem responseGauge_shift (νPlus j d : ℤ) (φ : ℝ) :
    responseGauge νPlus φ j * Reflection.phase ((d : ℝ)*φ) =
      responseGauge νPlus φ (j+d) := by
  unfold responseGauge
  rw [← Reflection.phase_add]
  congr 1
  push_cast
  ring

/-- Each defect column transports by the same diagonal phase as
the lifted coefficients. Both directions use their Laurent continuation. -/
theorem responseDefect_single_phase (w C s y φ : ℝ) (R : ℤ) (h : ℕ)
    (u v t E z : ℂ) (νPlus i j : ℤ) :
    let g := responseGauge νPlus φ
    let B := complexGuardBand w y R h u v t
    let D := fun l => (complexGuardFreeInverse w C s R h u v t E l)⁻¹
    harmonicDefect w C s y φ R h u v t E
      (Finsupp.single j (g j*z)) i =
      g i*((if i=j then D i*z else 0)-(s : ℂ)*B i j*z) := by
  intro g B D
  have hgPlus : g j * Reflection.phase φ = g (j+1) := by
    simpa only [Int.cast_one, one_mul, g] using responseGauge_shift νPlus j 1 φ
  have hgMinus : g j * Reflection.phase (-φ) = g (j-1) := by
    simpa only [Int.cast_neg, Int.cast_one, neg_mul, one_mul, sub_eq_add_neg, g]
      using responseGauge_shift νPlus j (-1) φ
  simp only [harmonicDefect, Finsupp.linearCombination_single,
    harmonicDefectColumn, Finsupp.smul_apply, Finsupp.sub_apply, Finsupp.single_apply, smul_eq_mul]
  by_cases h0 : i = j
  · subst i
    have hp : j+1 ≠ j := by omega
    have hm : j-1 ≠ j := by omega
    simp only [hp, hm, Ne.symm hp, Ne.symm hm, ite_false, ite_true, sub_zero, mul_zero,
      B, D, complexGuardBand, complexGuardFreeInverse, inv_inv]
    ring
  by_cases h1 : i = j+1
  · subst i
    have ho : j-1 ≠ j+1 := by omega
    simp only [h0, Ne.symm h0, ho, ite_false, ite_true, sub_zero,
      B, complexGuardBand]
    linear_combination (-(z*(s : ℂ)*laurentHop u v y
      (Complex.exp ((t+(harmonicMomentum w R h j : ℂ))*Complex.I)*Reflection.phase w))) * hgPlus
  by_cases h2 : i = j-1
  · subst i
    have ho : j+1 ≠ j-1 := by omega
    simp only [h0, Ne.symm h0, h1, ho, ite_false, ite_true, sub_zero,
      B, complexGuardBand]
    linear_combination (-(z*(s : ℂ)*laurentReverse u v y
      (Complex.exp ((t+(harmonicMomentum w R h j : ℂ))*Complex.I)*conj (Reflection.phase w)))) * hgMinus
  simp only [h0, Ne.symm h0, h1, Ne.symm h1, h2, Ne.symm h2, ite_false,
    B, complexGuardBand, mul_zero, zero_mul, sub_zero]

/-- Compatibility with summing finitely supported harmonics. -/
private theorem responseDefect_sum_phase {I : Type*} [Fintype I]
    (w C s y φ : ℝ) (R : ℤ) (h : ℕ) (u v t E : ℂ) (p : I → ℤ) (f : I → ℂ)
    (νPlus i : ℤ) :
    let g := responseGauge νPlus φ
    let B := complexGuardBand w y R h u v t
    let D := fun l => (complexGuardFreeInverse w C s R h u v t E l)⁻¹
    harmonicDefect w C s y φ R h u v t E
      (∑ l : I, Finsupp.single (p l) (g (p l)*f l)) i =
      g i*((∑ l : I, if i=p l then D i*f l else 0) -
        ∑ l : I, (s : ℂ)*B i (p l)*f l) := by
  intro g B D
  rw [map_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  change Finsupp.lapply (R := ℂ) (M := ℂ) i
    (∑ l : I, harmonicDefect w C s y φ R h u v t E
      (Finsupp.single (p l) (g (p l)*f l))) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun l _ =>
    responseDefect_single_phase w C s y φ R h u v t E (f l) νPlus i (p l)

private theorem response_coeff_as_pair_interior (w C s y φ : ℝ) (R : ℤ) (h : ℕ)
    (u v t E r : ℂ) (iPlus iMinus : Fin 2) (hd : iPlus ≠ iMinus) :
    let ν := resonantHarmonic h
    let g := responseGauge (ν iPlus) φ
    let f := responsePair iPlus r
    let z := complexGuardLift w C s y R h u v t E f
    responseLiftCoefficients w C s y φ R h u v t E r iPlus iMinus =
      (∑ l : Fin 2, Finsupp.single (ν l) (g (ν l)*f l)) +
      ∑ l : HarmonicInterior h, Finsupp.single l.val (g l.val*z l) := by
  intro ν g f z
  have hg : g (ν iPlus) = 1 := by simp [g, responseGauge, Reflection.phase]
  simp only [responseLiftCoefficients]
  change Finsupp.single (ν iPlus) 1 + Finsupp.single (ν iMinus) (g (ν iMinus)*r) +
    (∑ l : HarmonicInterior h, Finsupp.single l.val (g l.val*z l)) =
      (∑ l : Fin 2, Finsupp.single (ν l) (g (ν l)*f l)) +
      (∑ l : HarmonicInterior h, Finsupp.single l.val (g l.val*z l))
  congr 1
  rw [Fin.sum_univ_two]
  fin_cases iPlus <;> fin_cases iMinus
  · exact False.elim (hd rfl)
  · change _ = Finsupp.single (ν 0) (g (ν 0)*f 0) +
      Finsupp.single (ν 1) (g (ν 1)*f 1)
    simp [f, responsePair, show g (ν 0) = 1 from hg]
  · change _ = Finsupp.single (ν 0) (g (ν 0)*f 0) +
      Finsupp.single (ν 1) (g (ν 1)*f 1)
    simp [f, responsePair, show g (ν 1) = 1 from hg, add_comm]
  · exact False.elim (hd rfl)

private theorem response_interior_ne (h : ℕ) (j : HarmonicInterior h) (l : Fin 2) :
    j.val ≠ resonantHarmonic h l := by
  have hmem := (Finset.mem_filter.mp j.property).2
  fin_cases l
  · exact hmem.1
  · exact hmem.2

private theorem response_pair_inj {h : ℕ} (hh : 0 < h) :
    Function.Injective (resonantHarmonic h) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · rfl
  · change (0 : ℤ) = h at hij
    omega
  · change (h : ℤ) = 0 at hij
    omega
  · rfl

/-- The unphased Schur defect acting on the normalized pair. Its
negative is the conventional (B−E)f in the effective pair. -/
def responsePairDefect (w C s y : ℝ) (R : ℤ) (h : ℕ)
    (u v t E : ℂ) (f : Fin 2 → ℂ) (l : Fin 2) : ℂ :=
  let i := resonantHarmonic h l
  let B := complexGuardBand w y R h u v t
  let z := complexGuardLift w C s y R h u v t E f
  (complexGuardFreeInverse w C s R h u v t E i)⁻¹ * f l -
    (∑ k : Fin 2, (s : ℂ)*B i (resonantHarmonic h k)*f k) -
    ∑ j : HarmonicInterior h, (s : ℂ)*B i j.val*z j

theorem responseLift_retained_defect (w C s y φ : ℝ) (R : ℤ) (h : ℕ)
    (u v t E r : ℂ) (iPlus iMinus : Fin 2) (hd : iPlus ≠ iMinus) (hh : 0 < h)
    (hsmall : ‖complexGuardQ w C s y R h u v t E‖ ≤ 1/2)
    (hn : ∀ i : HarmonicInterior h, complexGuardFreeInverse w C s R h u v t E i.val ≠ 0) :
    let a := responseLiftCoefficients w C s y φ R h u v t E r iPlus iMinus
    let Df := harmonicDefect w C s y φ R h u v t E a
    (∀ i : HarmonicInterior h, Df i.val = 0) ∧
    (∀ l : Fin 2, Df (resonantHarmonic h l) =
      responseGauge (resonantHarmonic h iPlus) φ (resonantHarmonic h l) *
        responsePairDefect w C s y R h u v t E (responsePair iPlus r) l) := by
  intro a Df
  let ν := resonantHarmonic h
  let g := responseGauge (ν iPlus) φ
  let f := responsePair iPlus r
  let z := complexGuardLift w C s y R h u v t E f
  let B := complexGuardBand w y R h u v t
  let D (i : ℤ) := (complexGuardFreeInverse w C s R h u v t E i)⁻¹
  have he (i : ℤ) : Df i =
      g i*((∑ l : Fin 2, if i=ν l then D i*f l else 0) -
        ∑ l : Fin 2, (s : ℂ)*B i (ν l)*f l) +
      g i*((∑ l : HarmonicInterior h, if i=l.val then D i*z l else 0) -
        ∑ l : HarmonicInterior h, (s : ℂ)*B i l.val*z l) := by
    change harmonicDefect w C s y φ R h u v t E a i = _
    rw [show a = _ from response_coeff_as_pair_interior w C s y φ R h u v t E r iPlus iMinus hd,
      map_add, Finsupp.add_apply]
    congr 1
    · exact responseDefect_sum_phase w C s y φ R h u v t E ν f (ν iPlus) i
    · exact responseDefect_sum_phase w C s y φ R h u v t E Subtype.val z (ν iPlus) i
  constructor
  · intro i
    rw [he]
    have hp : (∑ l : Fin 2, if i.val=ν l then D i.val*f l else 0) = 0 :=
      Finset.sum_eq_zero fun l _ => ite_eq_right (response_interior_ne h i l)
    have hi : (∑ l : HarmonicInterior h, if i.val=l.val then D i.val*z l else 0) = D i.val*z i := by
      classical
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        exact ite_eq_right (fun hij => hji (Subtype.ext hij.symm))
      · simp
    rw [hp, hi]
    have hsolve := complexGuardLift_solves w C s y R h u v t E f hsmall hn i
    change D i.val*z i = _ at hsolve
    rw [hsolve]
    ring
  · intro l
    rw [he]
    have hi : (∑ j : HarmonicInterior h, if ν l=j.val then D (ν l)*z j else 0) = 0 :=
      Finset.sum_eq_zero fun j _ => ite_eq_right (Ne.symm (response_interior_ne h j l))
    have hp : (∑ j : Fin 2, if ν l=ν j then D (ν l)*f j else 0) = D (ν l)*f l := by
      rw [Finset.sum_eq_single l]
      · simp
      · intro j _ hji
        exact ite_eq_right (fun hij => hji (response_pair_inj hh hij.symm))
      · simp
    rw [hp, hi]
    change _ = g (ν l)*(D (ν l)*f l -
      (∑ j : Fin 2, (s : ℂ)*B (ν l) (ν j)*f j) -
      ∑ j : HarmonicInterior h, (s : ℂ)*B (ν l) j.val*z j)
    ring

/-- Phase-zero complex Laurent dispersion. These are the diagonal
entries of the finite truncated harmonic operator, before elimination. -/
def responseDispersion (w C s : ℝ) (R : ℤ) (h : ℕ)
    (u v t : ℂ) (j : ℤ) : ℂ :=
  let k := Complex.exp ((t + (harmonicMomentum w R h j : ℂ))*Complex.I)
  let c := reflectedConstant C s u v
  c*k + conj c*k⁻¹

/-- Exact complex effective pair (T_{SS}+T_{SI}(E-T_{II})^{-1}T_{IS})
in guarded order, with the inverse response represented by its finite
Neumann factorization. -/
def responseEffectivePair (w C s y : ℝ) (R : ℤ) (h : ℕ) (u v t E : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  let ν := resonantHarmonic h
  let B := complexGuardBand w y R h u v t
  let Tss : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j => (s : ℂ)*B (ν i) (ν j)
  let Tpp := Matrix.diagonal (responseDispersion w C s R h u v t ∘ ν) + Tss
  let Tpi : Matrix (Fin 2) (HarmonicInterior h) ℂ := Matrix.of fun i j => (s : ℂ)*B (ν i) j.val
  Tpp + Tpi * (Ring.inverse (1-complexGuardQ w C s y R h u v t E) *
    complexGuardF w C s y R h u v t E)

theorem responsePairDefect_eq_effective (w C s y : ℝ) (R : ℤ) (h : ℕ)
    (u v t E : ℂ) (f : Fin 2 → ℂ) (l : Fin 2) :
    responsePairDefect w C s y R h u v t E f l =
      E*f l - ((responseEffectivePair w C s y R h u v t E) *ᵥ f) l := by
  unfold responsePairDefect responseEffectivePair
  dsimp only
  rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec f]
  simp only [Matrix.add_mulVec, Matrix.mulVec_diagonal, Pi.add_apply, Function.comp_apply,
    complexGuardFreeInverse, inv_inv, responseDispersion, complexGuardLift]
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
  ring

/-- The residual of both lifted waves, uniformly in the site, from the displayed finite
analytic estimates. The two resonant defects are of order `h+1`, both halo defects of
order `h+2`, and all other coefficients cancel. -/
theorem responseLift_total_defect (α C D x y s φ : ℝ) (R : ℤ) (h : ℕ)
    (u v t E r : ℂ) (iPlus iMinus : Fin 2) (hd : iPlus ≠ iMinus) (hh : 0 < h)
    (M L U H K : ℝ)
    (hsmall : ‖complexGuardQ (Real.pi*α) C s y R h u v t E‖ ≤ 1/2)
    (hQ : ‖complexGuardQ (Real.pi*α) C s y R h u v t E‖ ≤ M*|s|)
    (hF : ‖complexGuardF (Real.pi*α) C s y R h u v t E‖ ≤ L*|s|)
    (hn : ∀ i : HarmonicInterior h,
      complexGuardFreeInverse (Real.pi*α) C s R h u v t E i.val ≠ 0)
    (hU : 1 ≤ U) (hr : ‖r‖ ≤ U)
    (hH : ∀ i j, ‖complexGuardBand (Real.pi*α) y R h u v t i j‖ ≤ H)
    (heff : ∀ l : Fin 2,
      ‖((responseEffectivePair (Real.pi*α) C s y R h u v t E) *ᵥ
        responsePair iPlus r) l - E*responsePair iPlus r l‖ ≤ K*|s|^(h+1))
    (j : ℤ) :
    let w := Real.pi*α
    let V := fun l => (eastwardSiteEnergy α (restoringHops C D x y s)
      (φ : AddCircle PhasePeriod) l : ℂ)
    let a := responseLiftCoefficients w C s y φ R h u v t E r iPlus iMinus
    ‖waveDefect (bondAt α C s φ u v) V E
      (fun l => harmonicWave w R h t l a) j / complexCarrier t j‖ ≤
      2*(4*M^h*L*U*H*|s|^(h+2)) + 2*K*|s|^(h+1) := by
  intro w V a
  let lo : ℤ := -(h : ℤ)-1
  let hi : ℤ := 2*(h : ℤ)+1
  let J := 4*M^h*L*U*H*|s|^(h+2)
  let P := K*|s|^(h+1)
  let Def := harmonicDefect w C s y φ R h u v t E a
  obtain ⟨hInterior, hPair⟩ := responseLift_retained_defect w C s y φ R h u v t E r
    iPlus iMinus hd hh hsmall hn
  obtain ⟨hlo, hhi⟩ := responseLift_halo_bound w C s y φ R h u v t E r
    iPlus iMinus M L U H hsmall hQ hF hU hr hH
  have hh₀ : 0 ≤ (h : ℤ) := by exact_mod_cast Nat.zero_le h
  have hin (i : ℤ) (hl : lo ≤ i) (hu : i ≤ hi) (h0 : i ≠ 0) (hH' : i ≠ (h : ℤ)) :
      Def i = 0 :=
    hInterior ⟨i, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hl, hu⟩, ⟨h0,hH'⟩⟩⟩
  have hpair (l : Fin 2) : ‖Def (resonantHarmonic h l)‖ ≤ P := by
    change ‖harmonicDefect w C s y φ R h u v t E a (resonantHarmonic h l)‖ ≤ _
    rw [hPair l, responsePairDefect_eq_effective, norm_mul]
    simp only [responseGauge, phase_norm, one_mul]
    rw [norm_sub_rev]
    exact heff l
  have h0 : ‖Def 0‖ ≤ P := hpair 0
  have h1 : ‖Def (h : ℤ)‖ ≤ P := hpair 1
  have hb := phaseLift_four_coefficient_bound α C D x y s φ R h u v t E a lo hi
    (by dsimp [lo]; omega) (by dsimp [hi]; omega) hh
    (responseLiftCoefficients_outside w C s y φ R h u v t E r iPlus iMinus) hin
    h0 h1 hlo hhi j
  convert hb using 1
  dsimp only [J, P]
  ring

end ExtendedHarper
