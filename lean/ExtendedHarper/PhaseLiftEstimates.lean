import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import ExtendedHarper.ComplexLift
import ExtendedHarper.ExponentialTails
import ExtendedHarper.FinitePath

/-! The truncation-to-row identity for the tridiagonal harmonics. The complex offset is
common to every carrier; all other oscillations have unit modulus. -/

noncomputable section
namespace ExtendedHarper
open scoped BigOperators ComplexConjugate

private theorem carrier_add (t r : ℂ) (j : ℤ) :
    complexCarrier (t+r) j = complexCarrier t j * complexCarrier r j := by
  unfold complexCarrier
  rw [← Complex.exp_add]
  congr 1
  ring

private theorem carrier_next (t : ℂ) (j : ℤ) :
    complexCarrier t (j+1) = complexCarrier t j * Complex.exp (t*Complex.I) := by
  unfold complexCarrier
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem carrier_prev (t : ℂ) (j : ℤ) :
    complexCarrier t (j-1) = complexCarrier t j * (Complex.exp (t*Complex.I))⁻¹ := by
  unfold complexCarrier
  rw [← Complex.exp_neg, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem carrier_real (p : ℝ) (j : ℤ) :
    complexCarrier (p : ℂ) j = Reflection.phase (p * (j : ℝ)) := by
  unfold complexCarrier Reflection.phase
  congr 1
  push_cast
  ring

private theorem conjPhase (a : ℝ) : conj (Reflection.phase a) = Reflection.phase (-a) := by
  unfold Reflection.phase
  rw [← Complex.exp_conj]
  push_cast
  simp

private def harmonicWaveMode (w : ℝ) (R : ℤ) (h : ℕ) (t : ℂ) (ν j : ℤ) : ℂ :=
  complexCarrier (t + (harmonicMomentum w R h ν : ℂ)) j

private theorem mode_norm_real (w : ℝ) (R : ℤ) (h : ℕ) (ν j : ℤ) :
    ‖harmonicWaveMode w R h 0 ν j‖ = 1 := by
  rw [harmonicWaveMode, zero_add, carrier_real]
  exact Complex.norm_exp_ofReal_mul_I _

private theorem mode_add_offset (w : ℝ) (R : ℤ) (h : ℕ) (t : ℂ) (ν j : ℤ) :
    harmonicWaveMode w R h t ν j = complexCarrier t j * harmonicWaveMode w R h 0 ν j := by
  simp only [harmonicWaveMode, zero_add, carrier_add]

private theorem mode_shift_up (w : ℝ) (R : ℤ) (h : ℕ) (t : ℂ) (ν j : ℤ) :
    harmonicWaveMode w R h t (ν+1) j =
      harmonicWaveMode w R h t ν j * Reflection.phase (2*(j : ℝ)*w) := by
  have he : harmonicMomentum w R h (ν+1) = harmonicMomentum w R h ν + 2*w := by
    unfold harmonicMomentum
    push_cast
    ring
  unfold harmonicWaveMode
  rw [he, Complex.ofReal_add, ← add_assoc, carrier_add, carrier_real]
  congr 2
  ring

private theorem mode_shift_down (w : ℝ) (R : ℤ) (h : ℕ) (t : ℂ) (ν j : ℤ) :
    harmonicWaveMode w R h t (ν-1) j =
      harmonicWaveMode w R h t ν j * Reflection.phase (-(2*(j : ℝ)*w)) := by
  have he : harmonicMomentum w R h (ν-1) = harmonicMomentum w R h ν + -(2*w) := by
    unfold harmonicMomentum
    push_cast
    ring
  unfold harmonicWaveMode
  rw [he, Complex.ofReal_add, ← add_assoc, carrier_add, carrier_real]
  congr 2
  ring

/-- Evaluation of finitely many harmonic coefficients in physical
space. It does not assert that an individual mode belongs to ℓ². -/
def harmonicWave (w : ℝ) (R : ℤ) (h : ℕ) (t : ℂ) (j : ℤ) :
    (ℤ →₀ ℂ) →ₗ[ℂ] ℂ := Finsupp.linearCombination ℂ (fun ν => harmonicWaveMode w R h t ν j)

/-- Column of the Laurent tridiagonal energy defect. The sign is for
E − J. Only the same harmonic and its two neighbours occur. -/
def harmonicDefectColumn (w C s y φ : ℝ) (R : ℤ) (h : ℕ)
    (u v t E : ℂ) (ν : ℤ) : ℤ →₀ ℂ :=
  let k := Complex.exp ((t + (harmonicMomentum w R h ν : ℂ))*Complex.I)
  let q := Reflection.phase w
  let c := reflectedConstant C s u v
  Finsupp.single ν (E - (c*k + conj c*k⁻¹)) -
    Finsupp.single (ν+1) ((s : ℂ) * Reflection.phase φ * laurentHop u v y (k*q)) -
    Finsupp.single (ν-1) ((s : ℂ) * Reflection.phase (-φ) * laurentReverse u v y (k*conj q))

/-- The coefficient defect of a finite lifted harmonic vector. -/
def harmonicDefect (w C s y φ : ℝ) (R : ℤ) (h : ℕ)
    (u v t E : ℂ) : (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ) :=
  Finsupp.linearCombination ℂ (harmonicDefectColumn w C s y φ R h u v t E)

private theorem mode_defect (α C D x y s φ : ℝ) (R : ℤ) (h : ℕ)
    (u v t E : ℂ) (ν j : ℤ) :
    let w := Real.pi*α
    let V := fun j => (eastwardSiteEnergy α (restoringHops C D x y s) (φ : AddCircle PhasePeriod) j : ℂ)
    waveDefect (bondAt α C s φ u v) V E (harmonicWaveMode w R h t ν) j =
      harmonicWave w R h t j (harmonicDefectColumn w C s y φ R h u v t E ν) := by
  let w := Real.pi*α
  let p := t + (harmonicMomentum w R h ν : ℂ)
  let k := Complex.exp (p*Complex.I)
  let q := Reflection.phase w
  let τ := φ + 2*(j : ℝ)*w
  let ζ := Reflection.phase τ
  let c := reflectedConstant C s u v
  have hq : ‖q‖ = 1 := Complex.norm_exp_ofReal_mul_I w
  have hl : bondAt α C s φ u v (j-1) = reflectedBond C s u v (ζ*conj q) := by
    unfold bondAt
    rw [show conj q = Reflection.phase (-w) from conjPhase w, ← Reflection.phase_add]
    congr 2
    dsimp [τ,w]
    push_cast
    ring
  have hr : bondAt α C s φ u v j = reflectedBond C s u v (ζ*q) := by
    unfold bondAt
    rw [← Reflection.phase_add]
    congr 2
    dsimp [τ,w]
    ring
  have hv : (eastwardSiteEnergy α (restoringHops C D x y s) (φ : AddCircle PhasePeriod) j : ℂ) =
      (s : ℂ)*(y : ℂ)*(ζ + conj ζ) := by
    rw [eastwardSiteEnergy_at_angle, Complex.add_conj]
    change ((2 * (s*y) * Real.cos (φ + 2*(j : ℝ)*Real.pi*α) : ℝ) : ℂ) = _
    rw [show ζ.re = Real.cos τ from Complex.exp_ofReal_mul_I_re τ]
    rw [show φ + 2*(j : ℝ)*Real.pi*α = τ by dsimp [τ,w]; ring]
    push_cast
    ring
  have hh := complex_carrier_stencil C s y u v k q ζ hq
  have hp : harmonicWaveMode w R h t ν (j+1) = harmonicWaveMode w R h t ν j * k :=
    carrier_next p j
  have hm : harmonicWaveMode w R h t ν (j-1) = harmonicWaveMode w R h t ν j * k⁻¹ :=
    carrier_prev p j
  have hz : ζ = Reflection.phase φ * Reflection.phase (2*(j : ℝ)*w) :=
    Reflection.phase_add _ _
  have hz' : conj ζ = Reflection.phase (-φ) * Reflection.phase (-(2*(j : ℝ)*w)) := by
    rw [hz, map_mul, conjPhase, conjPhase]
  dsimp only
  unfold waveDefect
  dsimp only
  rw [hl, hr, hv, hp, hm]
  simp only [harmonicWave, harmonicDefectColumn, map_sub, Finsupp.linearCombination_single, smul_eq_mul]
  rw [mode_shift_up, mode_shift_down]
  let Z := harmonicWaveMode w R h t ν j
  let A := conj (reflectedBond C s u v (ζ*conj q))
  let B := reflectedBond C s u v (ζ*q)
  let G := laurentHop u v y (k*q)
  let K := laurentReverse u v y (k*conj q)
  let P := Reflection.phase (2*(j : ℝ)*w)
  let Q := Reflection.phase (-(2*(j : ℝ)*w))
  change E*Z - (A*(Z*k⁻¹) + (s : ℂ)*(y : ℂ)*(ζ+conj ζ)*Z + B*(Z*k)) =
    (E - (c*k + conj c*k⁻¹))*Z - ((s : ℂ)*Reflection.phase φ*G)*(Z*P) -
      ((s : ℂ)*Reflection.phase (-φ)*K)*(Z*Q)
  change A*k⁻¹ + (s : ℂ)*(y : ℂ)*(ζ+conj ζ) + B*k =
    c*k + conj c*k⁻¹ + (s : ℂ)*(ζ*G + conj ζ*K) at hh
  change ζ = Reflection.phase φ * P at hz
  change conj ζ = Reflection.phase (-φ) * Q at hz'
  calc
    _ = E*Z - Z*(A*k⁻¹ + (s : ℂ)*(y : ℂ)*(ζ+conj ζ) + B*k) := by ring
    _ = _ := by rw [hh, hz', hz]; ring

/-- Exact physical defect of any finitely supported lifted harmonic
vector, on every row phase and at any complex offset and energy. -/
theorem harmonicWave_defect (α C D x y s φ : ℝ) (R : ℤ) (h : ℕ)
    (u v t E : ℂ) (a : ℤ →₀ ℂ) (j : ℤ) :
    let w := Real.pi*α
    let V := fun j => (eastwardSiteEnergy α (restoringHops C D x y s) (φ : AddCircle PhasePeriod) j : ℂ)
    waveDefect (bondAt α C s φ u v) V E
      (fun j => harmonicWave w R h t j a) j =
      harmonicWave w R h t j (harmonicDefect w C s y φ R h u v t E a) := by
  let w := Real.pi*α
  let β := bondAt α C s φ u v
  let V := fun j => (eastwardSiteEnergy α (restoringHops C D x y s) (φ : AddCircle PhasePeriod) j : ℂ)
  let A : (ℤ →₀ ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun f => waveDefect β V E (fun r => harmonicWave w R h t r f) j
      map_add' := by
        intro f g
        simp only [waveDefect, map_add]
        ring
      map_smul' := by
        intro z f
        simp only [waveDefect, map_smul, smul_eq_mul, RingHom.id_apply]
        ring }
  let B := (harmonicWave w R h t j).comp (harmonicDefect w C s y φ R h u v t E)
  have hAB : A = B := by
    apply Finsupp.lhom_ext
    intro ν z
    change waveDefect β V E (fun r => harmonicWave w R h t r (Finsupp.single ν z)) j =
      harmonicWave w R h t j (harmonicDefect w C s y φ R h u v t E (Finsupp.single ν z))
    simp only [harmonicDefect, harmonicWave, Finsupp.linearCombination_single,
      map_smul, smul_eq_mul]
    have he := mode_defect α C D x y s φ R h u v t E ν j
    change waveDefect β V E (harmonicWaveMode w R h t ν) j =
      harmonicWave w R h t j (harmonicDefectColumn w C s y φ R h u v t E ν) at he
    change waveDefect β V E (fun r => z * harmonicWaveMode w R h t ν r) j =
      z * harmonicWave w R h t j (harmonicDefectColumn w C s y φ R h u v t E ν)
    rw [← he]
    unfold waveDefect
    ring
  exact DFunLike.congr_fun hAB a

/-- Demodulation leaves only real angular carrier modes, so the ℓ¹
sum of the finitely many coefficients is a uniform pointwise bound. -/
theorem harmonicWave_demodulated_bound (w : ℝ) (R : ℤ) (h : ℕ)
    (t : ℂ) (a : ℤ →₀ ℂ) (j : ℤ) :
    ‖harmonicWave w R h t j a / complexCarrier t j‖ ≤
      ∑ ν ∈ a.support, ‖a ν‖ := by
  have hc : complexCarrier t j ≠ 0 := Complex.exp_ne_zero _
  have he : harmonicWave w R h t j a =
      complexCarrier t j * harmonicWave w R h 0 j a := by
    simp only [harmonicWave, Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ν _
    rw [mode_add_offset]
    ring
  rw [he, mul_comm (complexCarrier t j), mul_div_cancel_right₀ _ hc]
  simp only [harmonicWave, Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul]
  exact (norm_sum_le _ _).trans_eq (by
    apply Finset.sum_congr rfl
    intro ν _
    rw [norm_mul, mode_norm_real, mul_one])

/-- The normalised row residual is bounded by the finite coefficient defect, uniformly
in the site. -/
theorem row_demodulated_residual_bound (α C D x y s φ : ℝ) (R : ℤ) (h : ℕ)
    (u v t E : ℂ) (a : ℤ →₀ ℂ) (j : ℤ) :
    let w := Real.pi*α
    let V := fun j => (eastwardSiteEnergy α (restoringHops C D x y s) (φ : AddCircle PhasePeriod) j : ℂ)
    let d := harmonicDefect w C s y φ R h u v t E a
    ‖waveDefect (bondAt α C s φ u v) V E
      (fun j => harmonicWave w R h t j a) j / complexCarrier t j‖ ≤
      ∑ ν ∈ d.support, ‖d ν‖ := by
  dsimp only
  rw [harmonicWave_defect]
  exact harmonicWave_demodulated_bound _ _ _ _ _ _

private theorem three_diagonal_apply (D F B : ℤ → ℂ) (a : ℤ →₀ ℂ) (j : ℤ) :
    (Finsupp.linearCombination ℂ (fun ν =>
      Finsupp.single ν (D ν) - Finsupp.single (ν+1) (F ν) - Finsupp.single (ν-1) (B ν)) a) j =
      a j * D j - a (j-1) * F (j-1) - a (j+1) * B (j+1) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [map_add, Finsupp.add_apply, hf, hg]
    simp only [Finsupp.add_apply]
    ring
  | single ν z =>
    rw [Finsupp.linearCombination_single]
    simp only [Finsupp.smul_apply, Finsupp.sub_apply, Finsupp.single_apply, smul_eq_mul]
    have h₁ : ν+1 = j ↔ ν = j-1 := by omega
    have h₂ : ν-1 = j ↔ ν = j+1 := by omega
    simp only [h₁, h₂]
    split_ifs <;> subst_vars <;> first | omega | ring

/-- Exact three-term coefficient defect, including at the two
indices just outside the retained guard. -/
theorem harmonicDefect_apply (w C s y φ : ℝ) (R : ℤ) (h : ℕ)
    (u v t E : ℂ) (a : ℤ →₀ ℂ) (j : ℤ) :
    let k := fun ν : ℤ => Complex.exp ((t + (harmonicMomentum w R h ν : ℂ))*Complex.I)
    let q := Reflection.phase w
    let c := reflectedConstant C s u v
    harmonicDefect w C s y φ R h u v t E a j =
      a j * (E - (c*k j + conj c*(k j)⁻¹)) -
      a (j-1) * ((s : ℂ) * Reflection.phase φ * laurentHop u v y (k (j-1)*q)) -
      a (j+1) * ((s : ℂ) * Reflection.phase (-φ) * laurentReverse u v y (k (j+1)*conj q)) :=
  three_diagonal_apply _ _ _ a j

/-- The interior equations of the finite lift eliminate every
retained coefficient except the two resonant ones. One truncated
hop can create only one extra coefficient at either endpoint. -/
theorem harmonicDefect_only_pair_and_halo
    (w C s y φ : ℝ) (R : ℤ) (h : ℕ) (u v t E : ℂ)
    (a : ℤ →₀ ℂ) (lo hi : ℤ)
    (ha : ∀ j, j < lo ∨ hi < j → a j = 0)
    (hiSolve : ∀ j, lo ≤ j → j ≤ hi → j ≠ 0 → j ≠ (h : ℤ) →
      harmonicDefect w C s y φ R h u v t E a j = 0) :
    (harmonicDefect w C s y φ R h u v t E a).support ⊆
      {lo-1, hi+1, 0, (h : ℤ)} := by
  intro j hj
  by_contra hnot
  have h₁ : j ≠ lo-1 := by
    intro he
    apply hnot
    simp [he]
  have h₂ : j ≠ hi+1 := by
    intro he
    apply hnot
    simp [he]
  have h₃ : j ≠ 0 := by
    intro he
    apply hnot
    simp [he]
  have h₄ : j ≠ (h : ℤ) := by
    intro he
    apply hnot
    simp [he]
  apply (Finsupp.mem_support_iff.mp hj)
  by_cases hj' : lo ≤ j ∧ j ≤ hi
  · exact hiSolve j hj'.1 hj'.2 h₃ h₄
  · have h0 := ha j (by omega)
    have hm := ha (j-1) (by omega)
    have hp := ha (j+1) (by omega)
    rw [harmonicDefect_apply, h0, hm, hp]
    simp

/-- Once the two pair coefficients and two halo coefficients have
been estimated, summing their norms gives a site-uniform bound on the
row residual divided by the complex carrier. -/
theorem phaseLift_four_coefficient_bound
    (α C D x y s φ : ℝ) (R : ℤ) (h : ℕ) (u v t E : ℂ)
    (a : ℤ →₀ ℂ) (lo hi : ℤ) (hlo : lo ≤ 0) (hhi : (h : ℤ) ≤ hi) (hh : 0 < h)
    (ha : ∀ j, j < lo ∨ hi < j → a j = 0)
    (hiSolve : ∀ j, lo ≤ j → j ≤ hi → j ≠ 0 → j ≠ (h : ℤ) →
      harmonicDefect (Real.pi*α) C s y φ R h u v t E a j = 0)
    {P L U : ℝ}
    (h0 : ‖harmonicDefect (Real.pi*α) C s y φ R h u v t E a 0‖ ≤ P)
    (hH : ‖harmonicDefect (Real.pi*α) C s y φ R h u v t E a (h : ℤ)‖ ≤ P)
    (hl : ‖harmonicDefect (Real.pi*α) C s y φ R h u v t E a (lo-1)‖ ≤ L)
    (hu : ‖harmonicDefect (Real.pi*α) C s y φ R h u v t E a (hi+1)‖ ≤ U) (j : ℤ) :
    let w := Real.pi*α
    let V := fun j => (eastwardSiteEnergy α (restoringHops C D x y s) (φ : AddCircle PhasePeriod) j : ℂ)
    ‖waveDefect (bondAt α C s φ u v) V E
      (fun j => harmonicWave w R h t j a) j / complexCarrier t j‖ ≤
      L + U + 2*P := by
  dsimp only
  let d := harmonicDefect (Real.pi*α) C s y φ R h u v t E a
  have hdiff := row_demodulated_residual_bound α C D x y s φ R h u v t E a j
  apply hdiff.trans
  have hS := harmonicDefect_only_pair_and_halo (Real.pi*α) C s y φ R h u v t E a lo hi ha hiSolve
  change d.support ⊆ {lo-1, hi+1, 0, (h : ℤ)} at hS
  calc
    _ ≤ ∑ ν ∈ ({lo-1, hi+1, 0, (h : ℤ)} : Finset ℤ), ‖d ν‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => norm_nonneg _)
    _ = ‖d (lo-1)‖ + (‖d (hi+1)‖ + (‖d 0‖ + ‖d (h : ℤ)‖)) := by
      have hn₁ : lo-1 ∉ ({hi+1, 0, (h : ℤ)} : Finset ℤ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      have hn₂ : hi+1 ∉ ({0, (h : ℤ)} : Finset ℤ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      have hn₃ : (0 : ℤ) ∉ ({(h : ℤ)} : Finset ℤ) := by
        simp only [Finset.mem_singleton]
        omega
      rw [Finset.sum_insert hn₁, Finset.sum_insert hn₂, Finset.sum_insert hn₃, Finset.sum_singleton]
    _ ≤ _ := by dsimp only [d]; linarith

end ExtendedHarper
