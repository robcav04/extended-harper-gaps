import ExtendedHarper.ResponseRetainedDefect
import ExtendedHarper.GuardCofactor

/-! The complex-offset effective pair is the analytic Laurent
continuation of the very same real guarded pair. -/

noncomputable section
namespace ExtendedHarper
open scoped Matrix Matrix.Norms.Operator BigOperators ComplexConjugate

def responseLaurentEntry (w C y s : ℝ) (R : ℤ) (h : ℕ) (u v t : ℂ)
    (i j : ℤ) : ℂ :=
  (if i = j then responseDispersion w C s R h u v t j else 0) +
    (s : ℂ)*complexGuardBand w y R h u v t i j

def complexSchurDetuning (w C y s : ℝ) (R : ℤ) (h : ℕ) (u v t E : ℂ) :
    Matrix (HarmonicInterior h) (HarmonicInterior h) ℂ :=
  Matrix.scalar _ E - Matrix.of (fun (i j : HarmonicInterior h) =>
    responseLaurentEntry w C y s R h u v t i.val j.val)

private theorem responseCarrier_real_eq_phase (α t : ℝ) (R : ℤ) (h : ℕ) (j : ℤ) :
    Complex.exp (((t : ℂ) + (harmonicMomentum (Real.pi*α) R h j : ℂ))*Complex.I) =
      Reflection.phase (pathMomentum α R h t j) := by
  unfold Reflection.phase pathMomentum
  push_cast
  congr 1
  ring

private theorem response_phase_inv_eq_conj (θ : ℝ) :
    (Reflection.phase θ)⁻¹ = conj (Reflection.phase θ) := by
  rw [Complex.inv_def, Complex.normSq_eq_norm_sq, phase_norm]
  simp

theorem responseDispersion_real (α C s t : ℝ) (R : ℤ) (h : ℕ)
    (u v : ℂ) (j : ℤ) :
    responseDispersion (Real.pi*α) C s R h u v (t : ℂ) j =
      pathDiagonal α C s t R h u v j := by
  simp only [responseDispersion, pathDiagonal,
    responseCarrier_real_eq_phase, response_phase_inv_eq_conj, map_mul]

theorem responseLaurentEntry_real (α C y s t : ℝ) (R : ℤ) (h : ℕ)
    (u v : ℂ) (i j : ℤ) :
    responseLaurentEntry (Real.pi*α) C y s R h u v (t : ℂ) i j =
      harmonicEntry α C y s t R h u v i j := by
  unfold responseLaurentEntry harmonicEntry complexGuardBand
  simp only [responseDispersion_real, responseCarrier_real_eq_phase]
  by_cases hd : i = j
  · subst i
    simp [show j ≠ j+1 by omega, show j ≠ j-1 by omega]
  by_cases hf : i = j+1
  · subst i
    have hn : j+1 ≠ j := by omega
    simp only [hn, ite_false, ite_true, zero_add, laurentHop,
      pathForward, Reflection.markFactor, ← Reflection.phase_add]
    ring
  by_cases hb : j = i+1
  · subst j
    have hn : i ≠ i+1 := by omega
    have hnear : i+1+1 ≠ i := by omega
    have harg : Reflection.phase (pathMomentum α R h t (i+1)) *
          conj (Reflection.phase (Real.pi*α)) =
        Reflection.phase (pathMomentum α R h t i+Real.pi*α) := by
      rw [← response_phase_inv_eq_conj, Reflection.phase_inv, ← Reflection.phase_add]
      congr 1
      unfold pathMomentum harmonicMomentum
      push_cast
      ring
    simp only [hn, hnear, Ne.symm hnear, ite_false, add_sub_cancel_right, ite_true, zero_add,
      harg, laurentReverse, pathForward, Reflection.markFactor]
    rw [response_phase_inv_eq_conj]
    simp [Complex.conj_ofReal, mul_comm, div_eq_mul_inv, response_phase_inv_eq_conj]
  · simp [hd, hf, Ne.symm hf, Ne.symm hb, show i ≠ j-1 by omega]

theorem complexSchurDetuning_real (α C y s t E : ℝ) (R : ℤ) (h : ℕ) (u v : ℂ) :
    complexSchurDetuning (Real.pi*α) C y s R h u v (t : ℂ) (E : ℂ) =
      guardDetuning α C y s t R h u v E := by
  ext i j
  simp [complexSchurDetuning, guardDetuning, responseLaurentEntry_real]

private theorem responseBand_diag (w y : ℝ) (R : ℤ) (h : ℕ) (u v t : ℂ) (j : ℤ) :
    complexGuardBand w y R h u v t j j = 0 := by
  simp [complexGuardBand, show j ≠ j+1 by omega, show j ≠ j-1 by omega]

def responseSchurOut (w y : ℝ) (R : ℤ) (h : ℕ) (u v t : ℂ) :
    Matrix (Fin 2) (HarmonicInterior h) ℂ :=
  Matrix.of fun i j => complexGuardBand w y R h u v t (resonantHarmonic h i) j.val

def responseSchurIn (w y : ℝ) (R : ℤ) (h : ℕ) (u v t : ℂ) :
    Matrix (HarmonicInterior h) (Fin 2) ℂ :=
  Matrix.of fun i j => complexGuardBand w y R h u v t i.val (resonantHarmonic h j)

def responseSchurPair (w C y s : ℝ) (R : ℤ) (h : ℕ) (u v t : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => responseLaurentEntry w C y s R h u v t
    (resonantHarmonic h i) (resonantHarmonic h j)

private theorem response_schur_pair_inj {h : ℕ} (hh : 0 < h) :
    Function.Injective (resonantHarmonic h) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · rfl
  · change (0 : ℤ) = h at hij
    omega
  · change (h : ℤ) = 0 at hij
    omega
  · rfl

/-- The inverse used in the response is exactly the genuine finite
Schur inverse. In particular both end insertions carry a factor s. -/
theorem responseEffectivePair_schur (w C y s : ℝ) (R : ℤ) (h : ℕ)
    (u v t E : ℂ) (hh : 0 < h)
    (hn : ∀ i : HarmonicInterior h, complexGuardFreeInverse w C s R h u v t E i.val ≠ 0)
    (hsmall : ‖complexGuardQ w C s y R h u v t E‖ < 1) :
    responseEffectivePair w C s y R h u v t E =
      responseSchurPair w C y s R h u v t +
        (s : ℂ)^2 • (responseSchurOut w y R h u v t *
          (complexSchurDetuning w C y s R h u v t E)⁻¹ *
          responseSchurIn w y R h u v t) := by
  let δ := fun i : HarmonicInterior h => E-responseDispersion w C s R h u v t i.val
  let D := Matrix.diagonal δ
  let P : Matrix (HarmonicInterior h) (HarmonicInterior h) ℂ :=
    Matrix.of fun i j => (s : ℂ)*complexGuardBand w y R h u v t i.val j.val
  let I := (s : ℂ) • responseSchurIn w y R h u v t
  have hδ (i : HarmonicInterior h) : δ i ≠ 0 := by
    have hh := hn i
    change (δ i)⁻¹ ≠ 0 at hh
    exact fun he => hh (inv_eq_zero.mpr he)
  have hDu : IsUnit D := Matrix.isUnit_diagonal.mpr
    (Pi.isUnit_iff.mpr fun i => isUnit_iff_ne_zero.mpr (hδ i))
  have hDin : Ring.inverse D = Matrix.diagonal (fun i => (δ i)⁻¹) := by
    let U := Matrix.diagonal (fun i => (δ i)⁻¹)
    have hDU : D * U = 1 := by
      dsimp only [D, U]
      rw [Matrix.diagonal_mul_diagonal]
      exact Matrix.diagonal_eq_diagonal_iff.mpr (fun i => mul_inv_cancel₀ (hδ i))
    change Ring.inverse D = U
    calc
      _ = Ring.inverse D * (D*U) := by rw [hDU, mul_one]
      _ = U := by rw [← mul_assoc, Ring.inverse_mul_cancel _ hDu, one_mul]
  have hQ : complexGuardQ w C s y R h u v t E = Ring.inverse D * P := by
    ext i j
    rw [hDin, Matrix.diagonal_mul]
    simp [P, δ, complexGuardQ, complexGuardFreeInverse,
      responseDispersion, mul_assoc]
  have hF : complexGuardF w C s y R h u v t E = Ring.inverse D * I := by
    ext i j
    rw [hDin, Matrix.diagonal_mul]
    simp [I, δ, complexGuardF, complexGuardFreeInverse, responseDispersion,
      responseSchurIn, mul_assoc]
  have hdet : complexSchurDetuning w C y s R h u v t E = D-P := by
    ext i j
    by_cases he : i = j
    · subst j
      simp [D, P, δ, complexSchurDetuning, responseLaurentEntry,
        Matrix.scalar_apply, responseBand_diag]
    · have hne : i.val ≠ j.val := fun hx => he (Subtype.ext hx)
      simp [D, P, δ, complexSchurDetuning, responseLaurentEntry,
        Matrix.scalar_apply, he]
  have hbase : Matrix.diagonal (responseDispersion w C s R h u v t ∘ resonantHarmonic h) +
      (Matrix.of fun (i j : Fin 2) =>
        (s : ℂ)*complexGuardBand w y R h u v t (resonantHarmonic h i) (resonantHarmonic h j)) =
      responseSchurPair w C y s R h u v t := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [responseSchurPair, responseLaurentEntry]
    · have hnij : resonantHarmonic h i ≠ resonantHarmonic h j :=
        fun he => hij (response_schur_pair_inj hh he)
      simp [responseSchurPair, responseLaurentEntry, hij, hnij]
  have hfact := guard_neumann_factor D P I hDu (by rwa [← hQ])
  unfold responseEffectivePair
  dsimp only
  rw [hbase, hQ, hF, ← hfact, ← hdet, Matrix.nonsing_inv_eq_ringInverse]
  rw [show (Matrix.of fun (i : Fin 2) (j : HarmonicInterior h) =>
    (s : ℂ)*complexGuardBand w y R h u v t (resonantHarmonic h i) j.val) =
    (s : ℂ) • responseSchurOut w y R h u v t from rfl]
  simp only [I, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_two, Matrix.mul_assoc]

/-- Agreement with the already formalized real-offset guarded Schur
matrix. The finite pair here is the same matrix, not merely isospectral. -/
theorem responseEffectivePair_real (α C y s t E : ℝ) (R : ℤ) (h : ℕ) (u v : ℂ)
    (hh : 0 < h)
    (hn : ∀ i : HarmonicInterior h,
      complexGuardFreeInverse (Real.pi*α) C s R h u v (t : ℂ) (E : ℂ) i.val ≠ 0)
    (hsmall : ‖complexGuardQ (Real.pi*α) C s y R h u v (t : ℂ) (E : ℂ)‖ < 1) :
    responseEffectivePair (Real.pi*α) C s y R h u v (t : ℂ) (E : ℂ) =
      effectivePair α C y s t R h u v E := by
  rw [responseEffectivePair_schur _ _ _ _ _ _ _ _ _ _ hh hn hsmall,
    complexSchurDetuning_real]
  have ho : guardOut α C y s t R h u v =
      (s : ℂ) • responseSchurOut (Real.pi*α) y R h u v (t : ℂ) := by
    ext i j
    rw [guardOut, ← responseLaurentEntry_real]
    have hn : resonantHarmonic h i ≠ j.val := by
      have hj := (Finset.mem_filter.mp j.property).2
      fin_cases i
      · exact hj.1.symm
      · exact hj.2.symm
    simp [responseLaurentEntry, responseSchurOut, hn]
  have hi : guardIn α C y s t R h u v =
      (s : ℂ) • responseSchurIn (Real.pi*α) y R h u v (t : ℂ) := by
    ext i j
    rw [guardIn, ← responseLaurentEntry_real]
    have hn : i.val ≠ resonantHarmonic h j := by
      have hi := (Finset.mem_filter.mp i.property).2
      fin_cases j
      · exact hi.1
      · exact hi.2
    simp [responseLaurentEntry, responseSchurIn, hn]
  simp only [effectivePair, responseSchurPair, responseLaurentEntry_real,
    ho, hi, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_two]

/-- A diagonal excursion needs two bonds exactly; the non-constant
free bond retains its Laurent dispersion. -/
theorem responseEffectivePair_diagonal_factor (w C y s : ℝ) (R : ℤ) (h : ℕ)
    (u v t E : ℂ) (hh : 0 < h)
    (hn : ∀ i : HarmonicInterior h, complexGuardFreeInverse w C s R h u v t E i.val ≠ 0)
    (hsmall : ‖complexGuardQ w C s y R h u v t E‖ < 1) (i : Fin 2) :
    responseEffectivePair w C s y R h u v t E i i =
      responseDispersion w C s R h u v t (resonantHarmonic h i) +
      (s : ℂ)^2 * (responseSchurOut w y R h u v t *
        (complexSchurDetuning w C y s R h u v t E)⁻¹ *
        responseSchurIn w y R h u v t) i i := by
  rw [responseEffectivePair_schur _ _ _ _ _ _ _ _ _ _ hh hn hsmall]
  simp [responseSchurPair, responseLaurentEntry, responseBand_diag]

section Analytic
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

private theorem response_carrier_analytic {t : X → ℂ} {p : X}
    (ht : AnalyticAt ℂ t p) (k : ℝ) :
    AnalyticAt ℂ (fun q => Complex.exp ((t q + (k : ℂ))*Complex.I)) p :=
  (ht.add analyticAt_const |>.mul analyticAt_const).cexp'

theorem responseBand_analytic {t : X → ℂ} {p : X}
    (ht : AnalyticAt ℂ t p) (w y : ℝ) (R : ℤ) (h : ℕ) (u v : ℂ) (i j : ℤ) :
    AnalyticAt ℂ (fun q => complexGuardBand w y R h u v (t q) i j) p := by
  have hk := response_carrier_analytic ht (harmonicMomentum w R h j)
  have hz : conj (Reflection.phase w) ≠ 0 :=
    map_ne_zero (starRingEnd ℂ) |>.mpr (Reflection.phase_ne_zero _)
  unfold complexGuardBand
  dsimp only
  split_ifs
  · unfold laurentHop
    have h := hk.mul (analyticAt_const (v := Reflection.phase w))
    exact (analyticAt_const.add (analyticAt_const.mul h)).add
      (analyticAt_const.mul (h.inv (mul_ne_zero (Complex.exp_ne_zero _) (Reflection.phase_ne_zero _))))
  · unfold laurentReverse
    have h := hk.mul (analyticAt_const (v := conj (Reflection.phase w)))
    exact (analyticAt_const.add (analyticAt_const.mul (h.inv (mul_ne_zero (Complex.exp_ne_zero _) hz)))).add
      (analyticAt_const.mul h)
  · exact analyticAt_const

end Analytic

def complexGuardQ₀ (w C s y : ℝ) (R : ℤ) (h : ℕ) (u v t E : ℂ) :
    Matrix (HarmonicInterior h) (HarmonicInterior h) ℂ :=
  Matrix.of fun i j => complexGuardFreeInverse w C s R h u v t E i.val *
    complexGuardBand w y R h u v t i.val j.val

def complexGuardF₀ (w C s y : ℝ) (R : ℤ) (h : ℕ) (u v t E : ℂ) :
    Matrix (HarmonicInterior h) (Fin 2) ℂ :=
  Matrix.of fun i j => complexGuardFreeInverse w C s R h u v t E i.val *
    complexGuardBand w y R h u v t i.val (resonantHarmonic h j)

private theorem responseBand_far' (w y : ℝ) (R : ℤ) (h : ℕ) (u v t : ℂ)
    (i j : ℤ) (hf : j+1 < i ∨ i+1 < j) :
    complexGuardBand w y R h u v t i j = 0 := by
  simp [complexGuardBand, show i ≠ j+1 by omega, show i ≠ j-1 by omega]

/-- Exact normalized joining coefficient at complex offset,
written by the finite Neumann remainder after the first admissible
walk length. The quotient therefore extends across s=0. -/
def responseJoiningFactor (w C y s : ℝ) (R : ℤ) (n : ℕ) (u v t E : ℂ) (i j : Fin 2) : ℂ :=
  let h := n+2
  (responseSchurOut w y R h u v t *
    ((complexGuardQ₀ w C s y R h u v t E)^n *
      (Ring.inverse (1-complexGuardQ w C s y R h u v t E) *
        complexGuardF₀ w C s y R h u v t E))) i j

theorem responseEffectivePair_joining_factor (w C y s : ℝ) (R : ℤ) (n : ℕ)
    (u v t E : ℂ) (hsmall : ‖complexGuardQ w C s y R (n+2) u v t E‖ < 1)
    (i j : Fin 2) (hij : i ≠ j) :
    responseEffectivePair w C s y R (n+2) u v t E i j =
      (s : ℂ)^(n+2) * responseJoiningFactor w C y s R n u v t E i j := by
  let h := n+2
  let O := responseSchurOut w y R h u v t
  let Q := complexGuardQ w C s y R h u v t E
  let F := complexGuardF w C s y R h u v t E
  let Q₀ := complexGuardQ₀ w C s y R h u v t E
  let F₀ := complexGuardF₀ w C s y R h u v t E
  have hQ : Q = (s : ℂ) • Q₀ := by
    ext i j
    simp [Q, Q₀, complexGuardQ, complexGuardQ₀]
    ring
  have hF : F = (s : ℂ) • F₀ := by
    ext i j
    simp [F, F₀, complexGuardF, complexGuardF₀]
    ring
  have hQzero (i j : HarmonicInterior h)
      (hf : j.val+1 < i.val ∨ i.val+1 < j.val) : Q i j = 0 := by
    simp [Q, complexGuardQ, responseBand_far' w y R h u v t _ _ hf]
  have hFzero (i : HarmonicInterior h) (j : Fin 2)
      (hf : resonantHarmonic h j+1 < i.val ∨ i.val+1 < resonantHarmonic h j) : F i j = 0 := by
    simp [F, complexGuardF, responseBand_far' w y R h u v t _ _ hf]
  have hpath (k : ℕ) (hk : k < n) : (O * (Q^k * F)) i j = 0 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro l _
    by_cases hf : l.val+1 < resonantHarmonic h i ∨ resonantHarmonic h i+1 < l.val
    · simp [O, responseSchurOut,
        responseBand_far' w y R h u v t (resonantHarmonic h i) l.val hf]
    · have hd : resonantHarmonic h j+(k : ℤ)+1 < l.val ∨
          l.val+(k : ℤ)+1 < resonantHarmonic h j := by
        fin_cases i <;> fin_cases j
        · exact False.elim (hij rfl)
        · simp [resonantHarmonic, h] at hf ⊢
          omega
        · simp [resonantHarmonic, h] at hf ⊢
          omega
        · exact False.elim (hij rfl)
      rw [guard_power_insertion_zero Subtype.val (resonantHarmonic h)
        Q F hQzero hFzero k l j hd, mul_zero]
  have hseries : (O * (Ring.inverse (1-Q)*F)) i j =
      (O * (Q^n * (Ring.inverse (1-Q)*F))) i j := by
    conv_lhs => rw [NormedRing.inverse_one_sub_nth_order' n hsmall]
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.sum_mul, Matrix.mul_sum, Matrix.add_apply,
      Matrix.sum_apply, Matrix.mul_assoc]
    have hzero : ∑ k ∈ Finset.range n, (O * (Q^k*F)) i j = 0 :=
      Finset.sum_eq_zero fun k hk => hpath k (Finset.mem_range.mp hk)
    rw [hzero, zero_add]
  have hfar : resonantHarmonic h j+1 < resonantHarmonic h i ∨
      resonantHarmonic h i+1 < resonantHarmonic h j := by
    fin_cases i <;> fin_cases j
    · exact False.elim (hij rfl)
    · simp [resonantHarmonic, h]
      omega
    · simp [resonantHarmonic, h]
      omega
    · exact False.elim (hij rfl)
  have hoff : responseEffectivePair w C s y R h u v t E i j =
      (s : ℂ) * (O * (Ring.inverse (1-Q)*F)) i j := by
    unfold responseEffectivePair
    simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ hij, Matrix.of_apply, zero_add]
    rw [responseBand_far' w y R h u v t _ _ hfar, mul_zero, zero_add]
    change ((s : ℂ) • O * (Ring.inverse (1-Q)*F)) i j = _
    rw [Matrix.smul_mul]
    rfl
  have hp : Q^n = (s : ℂ)^n • Q₀^n := by rw [hQ, smul_pow]
  rw [hoff, hseries, hp]
  have hf : Ring.inverse (1-Q)*F = (s : ℂ) • (Ring.inverse (1-Q)*F₀) := by
    rw [hF, Matrix.mul_smul]
  rw [hf, Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_smul]
  simp only [Matrix.smul_apply, smul_eq_mul, responseJoiningFactor, Q, Q₀, F₀, O, h]
  rw [pow_add (s : ℂ) n 2]
  ring

section JoiningAnalytic
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

end JoiningAnalytic

private theorem response_inverse_preserves_cut {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (hu : IsUnit A) (left : I → Prop) [DecidablePred left]
    (hc : ∀ i j, ¬ (left i ↔ left j) → A i j = 0) :
    ∀ i j, ¬ (left i ↔ left j) → A⁻¹ i j = 0 := by
  let d (i : I) : ℂ := if left i then 1 else 0
  let D := Matrix.diagonal d
  have hD : A*D = D*A := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases he : left i ↔ left j
    · rw [show d i = d j by exact if_congr he rfl rfl]
      apply mul_comm
    · rw [hc i j he, zero_mul, mul_zero]
  have hu' := (Matrix.isUnit_iff_isUnit_det A).mp hu
  have hh : D*A⁻¹ = A⁻¹*D := calc
    _ = (A⁻¹*A)*(D*A⁻¹) := by rw [Matrix.nonsing_inv_mul _ hu', one_mul]
    _ = A⁻¹*((A*D)*A⁻¹) := by simp only [Matrix.mul_assoc]
    _ = A⁻¹*(D*(A*A⁻¹)) := by rw [hD, Matrix.mul_assoc]
    _ = _ := by rw [Matrix.mul_nonsing_inv _ hu', Matrix.mul_one]
  intro i j hij
  have he := congrArg (fun M : Matrix I I ℂ => M i j) hh
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at he
  by_cases hi : left i <;> by_cases hj : left j
  · exact False.elim (hij ⟨fun _ => hj, fun _ => hi⟩)
  · simpa [d, hi, hj] using he
  · simpa [d, hi, hj] using he.symm
  · exact False.elim (hij ⟨fun h => (hi h).elim, fun h => (hj h).elim⟩)

/-- When the resonance indices are adjacent, the outer pieces cannot
contribute to either joining entry. The direct Laurent crossing is
the exact normalized coefficient. -/
theorem responseEffectivePair_adjacent_factor (w C y s : ℝ) (R : ℤ)
    (u v t E : ℂ)
    (hn : ∀ i : HarmonicInterior 1, complexGuardFreeInverse w C s R 1 u v t E i.val ≠ 0)
    (hsmall : ‖complexGuardQ w C s y R 1 u v t E‖ < 1)
    (hu : IsUnit (complexSchurDetuning w C y s R 1 u v t E))
    (i j : Fin 2) (hij : i ≠ j) :
    responseEffectivePair w C s y R 1 u v t E i j =
      (s : ℂ)*complexGuardBand w y R 1 u v t (resonantHarmonic 1 i) (resonantHarmonic 1 j) := by
  let A := complexSchurDetuning w C y s R 1 u v t E
  let left (a : HarmonicInterior 1) := a.val < 0
  let _ : DecidablePred left := fun a => inferInstanceAs (Decidable (a.val < 0))
  have hskip (a : HarmonicInterior 1) : a.val ≠ 0 ∧ a.val ≠ 1 :=
    (Finset.mem_filter.mp a.property).2
  have hzero (a b : HarmonicInterior 1) (hab : ¬ (left a ↔ left b)) : A a b = 0 := by
    have hne : a ≠ b := fun he => by subst b; exact hab Iff.rfl
    have hn' : a.val ≠ b.val := fun he => hne (Subtype.ext he)
    have hf : b.val+1 < a.val ∨ a.val+1 < b.val := by
      have ha := hskip a
      have hb := hskip b
      dsimp only [left] at hab
      omega
    simp only [A, complexSchurDetuning, Matrix.sub_apply, Matrix.scalar_apply,
      Matrix.diagonal_apply_ne _ hne, Matrix.of_apply, responseLaurentEntry,
      ite_eq_right hn', responseBand_far' w y R 1 u v t _ _ hf, mul_zero, add_zero, sub_zero]
  have hInv := response_inverse_preserves_cut A hu left hzero
  let O := responseSchurOut w y R 1 u v t
  let I := responseSchurIn w y R 1 u v t
  have hz : (O*A⁻¹*I) i j = 0 := by
    simp only [Matrix.mul_apply, Finset.sum_mul]
    apply Finset.sum_eq_zero
    intro b _
    apply Finset.sum_eq_zero
    intro a _
    by_cases hab : left a ↔ left b
    · have haa := hskip a
      have hbb := hskip b
      dsimp only [left] at hab
      rcases lt_or_ge a.val 0 with ha|ha
      · have hb := hab.mp ha
        fin_cases i <;> fin_cases j
        · exact False.elim (hij rfl)
        · have hi : b.val+1 < resonantHarmonic 1 (1 : Fin 2) := by
            simp [resonantHarmonic]
            omega
          change O 0 a * A⁻¹ a b * I b 1 = 0
          simp [I, responseSchurIn, responseBand_far' w y R 1 u v t _ _ (Or.inr hi)]
        · have ho : a.val+1 < resonantHarmonic 1 (1 : Fin 2) := by
            simp [resonantHarmonic]
            omega
          change O 1 a * A⁻¹ a b * I b 0 = 0
          simp [O, responseSchurOut, responseBand_far' w y R 1 u v t _ _ (Or.inl ho)]
        · exact False.elim (hij rfl)
      · have hb : 0 ≤ b.val := le_of_not_gt (fun h => not_lt_of_ge ha (hab.mpr h))
        fin_cases i <;> fin_cases j
        · exact False.elim (hij rfl)
        · have ho : resonantHarmonic 1 (0 : Fin 2)+1 < a.val := by
            simp [resonantHarmonic]
            omega
          change O 0 a * A⁻¹ a b * I b 1 = 0
          simp [O, responseSchurOut, responseBand_far' w y R 1 u v t _ _ (Or.inr ho)]
        · have hi : resonantHarmonic 1 (0 : Fin 2)+1 < b.val := by
            simp [resonantHarmonic]
            omega
          change O 1 a * A⁻¹ a b * I b 0 = 0
          simp [I, responseSchurIn, responseBand_far' w y R 1 u v t _ _ (Or.inl hi)]
        · exact False.elim (hij rfl)
    · rw [hInv a b hab, mul_zero, zero_mul]
  have hνne : resonantHarmonic 1 i ≠ resonantHarmonic 1 j :=
    fun he => hij (response_schur_pair_inj (by norm_num) he)
  rw [responseEffectivePair_schur _ _ _ _ _ _ _ _ _ _ (by norm_num) hn hsmall]
  simp only [Matrix.add_apply, Matrix.smul_apply, responseSchurPair,
    Matrix.of_apply, responseLaurentEntry, ite_eq_right hνne, zero_add]
  change _ + (s : ℂ)^2 • ((O*A⁻¹*I) i j) = _
  rw [hz, smul_zero, add_zero]

/-- The explicit Neumann hypotheses already imply invertibility of the
complex guard detuning, not merely formal existence of a
candidate inverse. -/
theorem complexSchurDetuning_unit_of_small (w C y s : ℝ) (R : ℤ) (h : ℕ)
    (u v t E : ℂ)
    (hn : ∀ i : HarmonicInterior h, complexGuardFreeInverse w C s R h u v t E i.val ≠ 0)
    (hsmall : ‖complexGuardQ w C s y R h u v t E‖ < 1) :
    IsUnit (complexSchurDetuning w C y s R h u v t E) := by
  let δ := fun i : HarmonicInterior h => E-responseDispersion w C s R h u v t i.val
  let D := Matrix.diagonal δ
  let Q := complexGuardQ w C s y R h u v t E
  have hδ (i : HarmonicInterior h) : δ i ≠ 0 := by
    have hi := hn i
    change (δ i)⁻¹ ≠ 0 at hi
    exact fun he => hi (inv_eq_zero.mpr he)
  have hd : IsUnit D := Matrix.isUnit_diagonal.mpr
    (Pi.isUnit_iff.mpr fun i => isUnit_iff_ne_zero.mpr (hδ i))
  have hq : IsUnit (1-Q) := ⟨Units.oneSub Q hsmall, rfl⟩
  have he : complexSchurDetuning w C y s R h u v t E = D*(1-Q) := by
    rw [Matrix.mul_sub, Matrix.mul_one]
    ext i j
    change _ = D i j - (D*Q) i j
    rw [show (D*Q) i j = δ i * Q i j by rw [show D = Matrix.diagonal δ from rfl,
      Matrix.diagonal_mul]]
    have hb : δ i * Q i j = (s : ℂ)*complexGuardBand w y R h u v t i.val j.val := by
      change δ i * ((δ i)⁻¹ * (s : ℂ) * complexGuardBand w y R h u v t i.val j.val) = _
      rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (hδ i), one_mul]
    rw [hb]
    by_cases he : i = j
    · subst j
      simp [D, δ, complexSchurDetuning, responseLaurentEntry, Matrix.scalar_apply,
        responseBand_diag]
    · simp [D, δ, complexSchurDetuning, responseLaurentEntry, Matrix.scalar_apply, he]
  rw [he]
  exact hd.mul hq

end ExtendedHarper
