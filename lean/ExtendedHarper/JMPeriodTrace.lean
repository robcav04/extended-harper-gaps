import ExtendedHarper.UndividedLyapunov

/-! The rational period trace and its Fourier support, the opening step in
Avila's rational approximation argument (arXiv:0905.3902, §2, (9)–(10)). -/

noncomputable section

namespace ExtendedHarper

open MeasureTheory

local instance : Fact (0 < PhasePeriod) := phasePeriod_pos

/-- Moving the initial transfer matrix to the other end of a full period preserves
its trace, including when the transfer matrix is singular. -/
theorem jacobiCocycleProduct_trace_periodic (A : JacobiCocycle)
    (ω : AddCircle PhasePeriod) (q : ℕ) (hω : q • ω = 0) :
    Function.Periodic (fun φ => Matrix.trace (jacobiCocycleProduct A ω q φ)) ω := by
  cases q with
  | zero => simp [Function.Periodic, jacobiCocycleProduct]
  | succ n =>
    intro φ
    change Matrix.trace (jacobiCocycleProduct A ω (n+1) (φ+ω)) =
      Matrix.trace (jacobiCocycleProduct A ω (n+1) φ)
    have hφ : (φ+ω)+n • ω = φ := by
      calc
        _ = φ+(n+1) • ω := by rw [succ_nsmul]; ac_rfl
        _ = φ := by rw [hω, add_zero]
    calc
      _ = Matrix.trace (A φ * jacobiCocycleProduct A ω n (φ+ω)) := by
        rw [jacobiCocycleProduct, hφ]
      _ = Matrix.trace (jacobiCocycleProduct A ω n (φ+ω) * A φ) :=
        Matrix.trace_mul_comm _ _
      _ = _ := by
        rw [Nat.add_comm n 1, jacobiCocycleProduct_add]
        simp [jacobiCocycleProduct]

/-- Bézout's identity makes the primitive step an integral iterate of the
rational rotation whenever its numerator and denominator are coprime. -/
private theorem reducedRotation_zsmul (p : ℤ) (q : ℕ) (hq : 0 < q)
    (hpq : Int.gcd (q : ℤ) p = 1) :
    Int.gcdB (q : ℤ) p • longitudinalRotation (rationalFlux p q) 1 =
      (↑(PhasePeriod / (q : ℝ)) : AddCircle PhasePeriod) := by
  have hBez := Int.gcd_eq_gcd_ab (q : ℤ) p
  rw [hpq, Int.natCast_one] at hBez
  let a := Int.gcdA (q : ℤ) p
  let b := Int.gcdB (q : ℤ) p
  change 1 = (q : ℤ) * a + p * b at hBez
  have hBez' : (1 : ℝ) = (q : ℝ) * (a : ℝ) + (p : ℝ) * (b : ℝ) := by exact_mod_cast hBez
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hreal : b • (2*Real.pi*((p : ℝ)/(q : ℝ))*(1 : ℤ) : ℝ) =
      PhasePeriod / (q : ℝ) + (-a) • PhasePeriod := by
    rw [zsmul_eq_mul, zsmul_eq_mul]
    push_cast
    unfold PhasePeriod
    field_simp
    linear_combination -hBez'
  change b • longitudinalRotation (rationalFlux p q) 1 = _
  unfold longitudinalRotation rationalFlux
  rw [← QuotientAddGroup.mk_zsmul, hreal, QuotientAddGroup.mk_add,
    QuotientAddGroup.mk_zsmul, AddCircle.coe_period, zsmul_zero, add_zero]

/-- The trace of a full reduced rational period is invariant under the shift by `2π/q`
on the phase circle of length `2π`. -/
theorem jacobiCocycleProduct_rational_trace_periodic (A : JacobiCocycle)
    (p : ℤ) (q : ℕ) (hq : 0 < q) (hpq : Int.gcd (q : ℤ) p = 1) :
    Function.Periodic
      (fun φ => Matrix.trace (jacobiCocycleProduct A
        (longitudinalRotation (rationalFlux p q) 1) q φ))
      (↑(PhasePeriod / (q : ℝ)) : AddCircle PhasePeriod) := by
  have h := (jacobiCocycleProduct_trace_periodic A _ q (rationalRotation_period p q hq)).zsmul
    (Int.gcdB (q : ℤ) p)
  rwa [reducedRotation_zsmul p q hq hpq] at h

private theorem dvd_of_primitiveStep_zsmul_eq_zero {q : ℕ} (hq : 0 < q) {k : ℤ}
    (hk : k • (↑(PhasePeriod / (q : ℝ)) : AddCircle PhasePeriod) = 0) : (q : ℤ) ∣ k := by
  rw [← QuotientAddGroup.mk_zsmul, AddCircle.coe_eq_zero_iff] at hk
  obtain ⟨j, hj⟩ := hk
  simp only [zsmul_eq_mul] at hj
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have he : (k : ℝ) = (q : ℝ) * (j : ℝ) := by
    field_simp at hj
    simpa only [mul_comm] using hj.symm
  exact ⟨j, by exact_mod_cast he⟩

/-- Haar translation shows that a function invariant under a shift by (2π/q) has no
Fourier coefficients away from multiples of (q). -/
theorem fourierCoeff_eq_zero_of_primitive_period {f : AddCircle PhasePeriod → ℂ}
    {q : ℕ} (hq : 0 < q)
    (hf : Function.Periodic f (↑(PhasePeriod / (q : ℝ)) : AddCircle PhasePeriod))
    {k : ℤ} (hk : ¬ (q : ℤ) ∣ k) : fourierCoeff f k = 0 := by
  let s : AddCircle PhasePeriod := ↑(PhasePeriod / (q : ℝ))
  let μ := @AddCircle.haarAddCircle PhasePeriod phasePeriod_pos
  have hχ : fourier (-k) s ≠ 1 := by
    intro h
    have hz : (-k) • s = 0 := by
      apply AddCircle.injective_toCircle phasePeriod_pos.out.ne'
      apply Subtype.ext
      simpa only [← fourier_apply, fourier_zero'] using h
    exact hk (dvd_neg.mp (dvd_of_primitiveStep_zsmul_eq_zero hq hz))
  have htranslate :
      (∫ φ : AddCircle PhasePeriod, fourier (-k) (φ+s) * f (φ+s) ∂μ) =
        ∫ φ : AddCircle PhasePeriod, fourier (-k) φ * f φ ∂μ :=
    integral_add_right_eq_self (μ := μ) (fun φ => fourier (-k) φ * f φ) s
  have hfactor (φ : AddCircle PhasePeriod) :
      fourier (-k) (φ+s) * f (φ+s) = fourier (-k) s * (fourier (-k) φ * f φ) := by
    rw [fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul,
      ← fourier_apply, ← fourier_apply, hf φ]
    ring
  simp_rw [hfactor] at htranslate
  rw [integral_const_mul] at htranslate
  change (∫ φ : AddCircle PhasePeriod, fourier (-k) φ * f φ ∂μ) = 0
  exact (mul_eq_zero.mp
    (show (fourier (-k) s - 1) * (∫ φ : AddCircle PhasePeriod, fourier (-k) φ * f φ ∂μ) = 0 by
      rw [sub_mul, one_mul, htranslate, sub_self])).resolve_left (sub_ne_zero.mpr hχ)

end ExtendedHarper
