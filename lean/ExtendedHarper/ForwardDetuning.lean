import ExtendedHarper.ReflectionPairs
import ExtendedHarper.HarmonicSchur

/-! The forward-path sum before clearing the intermediate detunings.
A skipped site retains exactly one detuning in the numerator. -/

noncomputable section

namespace ExtendedHarper.Reflection

open Finset
open scoped BigOperators

variable {K : Type*} [Field K]

/-- The detuning at each landing is divided out, except when the
landing is the prescribed terminal harmonic. -/
def forwardWalkWeight (single double detuning : ℕ → K) : ℕ → ℕ → K
  | _, 0 => 1
  | r, 1 => single r
  | r, n+2 =>
      single r / detuning (r+1) * forwardWalkWeight single double detuning (r+1) (n+1) +
      double r / (if n = 0 then 1 else detuning (r+2)) *
        forwardWalkWeight single double detuning (r+2) n

def intermediateProduct (detuning : ℕ → K) (r n : ℕ) : K :=
  ∏ j ∈ range (n-1), detuning (r+1+j)

private theorem intermediateProduct_succ_succ (δ : ℕ → K) (r n : ℕ) :
    intermediateProduct δ r (n+2) = δ (r+1) * intermediateProduct δ (r+1) (n+1) := by
  simp only [intermediateProduct, show n+2-1 = n+1 by omega, show n+1-1 = n by omega]
  rw [prod_range_succ', mul_comm]
  congr 1
  apply prod_congr rfl
  intro j _
  congr 1
  omega

private theorem intermediateProduct_skip (δ : ℕ → K) (r n : ℕ) :
    intermediateProduct δ r (n+2) =
      δ (r+1) * (if n = 0 then 1 else δ (r+2)) * intermediateProduct δ (r+2) n := by
  cases n with
  | zero => simp [intermediateProduct]
  | succ n =>
    rw [intermediateProduct_succ_succ δ r (n+1), intermediateProduct_succ_succ δ (r+1) n]
    simp [Nat.add_assoc, mul_assoc]

/-- Clearing the common denominator of the forward paths gives the exact
single/double tilings of the manuscript's determinant: a double hop
skips site r+1 and hence acquires its unused detuning in the numerator. -/
theorem clear_forward_detunings (single double δ : ℕ → K) (r n : ℕ)
    (hne : ∀ j, r < j → j < r+n → δ j ≠ 0) :
    forwardWalkWeight single double δ r n * intermediateProduct δ r n =
      tilingWeight single (fun j => double j * δ (j+1)) r n := by
  induction n using Nat.twoStepInduction generalizing r with
  | zero => simp [forwardWalkWeight,intermediateProduct,tilingWeight]
  | one => simp [forwardWalkWeight,intermediateProduct,tilingWeight]
  | more n ih₂ ih₁ =>
    have hh : δ (r+1) ≠ 0 := hne _ (by omega) (by omega)
    have hb : (if n = 0 then 1 else δ (r+2)) ≠ 0 := by
      split_ifs with hn
      · exact one_ne_zero
      · exact hne _ (by omega) (by omega)
    have hs := ih₁ (r+1) (fun j hj hju => hne j (by omega) (by omega))
    have hd := ih₂ (r+2) (fun j hj hju => hne j (by omega) (by omega))
    rw [forwardWalkWeight, add_mul, tilingWeight]
    congr 1
    · rw [intermediateProduct_succ_succ, ← hs]
      field_simp
    · rw [intermediateProduct_skip, ← hd]
      field_simp

theorem forwardWalkWeight_eq_tiling_div (single double δ : ℕ → K) (r n : ℕ)
    (hne : ∀ j, r < j → j < r+n → δ j ≠ 0) :
    forwardWalkWeight single double δ r n =
      tilingWeight single (fun j => double j * δ (j+1)) r n / intermediateProduct δ r n := by
  apply (eq_div_iff (show intermediateProduct δ r n ≠ 0 from ?_)).mpr
  · exact clear_forward_detunings single double δ r n hne
  · apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    have hi := mem_range.mp hj
    exact hne _ (by omega) (by omega)

#print axioms clear_forward_detunings

/-- The determinant computes the normalized forward-walk amplitude
itself, with each visited intermediate harmonic divided out before
summing. -/
theorem physical_forwardWalk_ne_zero_iff (α : ℝ) (hα : Irrational α) (R : ℤ)
    (h : ℕ) (hh : 0 < h) (C D x y : ℝ) (hc : (C : ℂ) ≠ 0) :
    let w := Real.pi*α
    let q := phase (2*w)
    let k := phase (R*Real.pi-h*w)
    let η := phase w
    let δ := fun j : ℕ => freeEnergy q k (C : ℂ) 0-freeEnergy q k (C : ℂ) j
    forwardWalkWeight (fun j => (y : ℂ)+(x : ℂ)*(η*k*q^j))
      (fun j => (D : ℂ)*(k*q^(j+1))) δ 0 h ≠ 0 ↔
      ∀ j < h, restoredMark x y (C*D) (midpointAngle w R h j) ≠ 0 := by
  dsimp only
  set w := Real.pi*α
  set q := phase (2*w)
  set k := phase (R*Real.pi-h*w)
  set η := phase w
  let δ := fun j : ℕ => freeEnergy q k (C : ℂ) 0-freeEnergy q k (C : ℂ) j
  have hne (j : ℕ) (hj : 0 < j) (hjh : j < 0+h) : δ j ≠ 0 := by
    apply detuning_ne_zero q k (C : ℂ) h j (phase_ne_zero _) (phase_ne_zero _) hc
      (resonant_phase w R h) _ hj (by omega)
    intro n hn
    change phase (2*(Real.pi*α))^n ≠ 1
    rw [← mul_assoc]
    exact phase_pow_ne_one_of_irrational α hα n hn
  obtain ⟨u,v,hs,huv⟩ := exists_reflection_roots x (C*D)
  rw [forwardWalkWeight_eq_tiling_div _ _ δ 0 h hne]
  simpa only [intermediateProduct, zero_add, add_comm 1] using
    manuscript_reflection_ne_zero_iff α hα R h hh C D x y hc u v huv hs

#print axioms physical_forwardWalk_ne_zero_iff

private theorem physicalPhase_eq_harmonicPhase (w : ℝ) (R : ℤ) (h j : ℕ) :
    phase (R*Real.pi-h*w)*(phase (2*w))^j =
      phase (harmonicMomentum w R h (j : ℤ)) := by
  rw [phase_pow, ← phase_add]
  unfold harmonicMomentum
  push_cast
  congr 1
  ring

theorem freeEnergy_eq_rowFreeEnergy (w : ℝ) (R : ℤ) (h j : ℕ) (C : ℝ) :
    freeEnergy (phase (2*w)) (phase (R*Real.pi-h*w)) (C : ℂ) j =
      (rowFreeEnergy w R h C (j : ℤ) : ℂ) := by
  unfold freeEnergy rowFreeEnergy
  simp only [mul_assoc]
  -- Work with phase and its reciprocal without choosing a branch of its argument.
  have hp := physicalPhase_eq_harmonicPhase w R h j
  have hi : (phase (R*Real.pi-h*w))⁻¹ * ((phase (2*w))⁻¹)^j =
      (phase (harmonicMomentum w R h (j : ℤ)))⁻¹ := by
    rw [← hp, mul_inv_rev, inv_pow]
    ring
  rw [hp, hi, ← mul_add, phase_add_inverse]
  push_cast
  ring

theorem single_eq_harmonicSingle (w : ℝ) (R : ℤ) (h j : ℕ) (x y : ℝ) :
    (y : ℂ) + (x : ℂ)*(phase w * phase (R*Real.pi-h*w) * (phase (2*w))^j) =
      harmonicSingle w R h x y 1 (j : ℤ) := by
  rw [mul_assoc, physicalPhase_eq_harmonicPhase, ← phase_add]
  unfold harmonicSingle
  simp only [Complex.ofReal_one, one_mul]
  rw [add_comm w]

theorem double_eq_harmonicDouble (w : ℝ) (R : ℤ) (h j : ℕ) (D : ℝ) :
    (D : ℂ)*(phase (R*Real.pi-h*w) * (phase (2*w))^(j+1)) =
      harmonicDouble w R h D 1 (j : ℤ) := by
  rw [physicalPhase_eq_harmonicPhase]
  unfold harmonicDouble
  simp only [one_pow, one_mul, Nat.cast_add, Nat.cast_one, harmonicMomentum_add,
    Int.cast_one, mul_one]

/-- With the literal harmonic coefficients and literal free energies
from the reflected row, the forward path amplitude vanishes exactly
at one of the manuscript's marks. -/
theorem row_forwardWalk_ne_zero_iff (α : ℝ) (hα : Irrational α) (R : ℤ)
    (h : ℕ) (hh : 0 < h) (C D x y : ℝ) (hc : (C : ℂ) ≠ 0) :
    let w := Real.pi*α
    forwardWalkWeight (fun j => harmonicSingle w R h x y 1 (j : ℤ))
      (fun j => harmonicDouble w R h D 1 (j : ℤ))
      (fun j => (rowFreeEnergy w R h C 0 : ℂ) - (rowFreeEnergy w R h C (j : ℤ) : ℂ))
      0 h ≠ 0 ↔ ∀ j < h, restoredMark x y (C*D) (midpointAngle w R h j) ≠ 0 := by
  have H := physical_forwardWalk_ne_zero_iff α hα R h hh C D x y hc
  dsimp only at H ⊢
  simp_rw [single_eq_harmonicSingle, double_eq_harmonicDouble, freeEnergy_eq_rowFreeEnergy] at H
  exact H

#print axioms row_forwardWalk_ne_zero_iff

/-- On the reflected row, the signed sum of the forward walks at the
resonant energy has exactly the printed paired numerator. -/
theorem row_forwardWalk_formula (α : ℝ) (hα : Irrational α) (R : ℤ)
    (h : ℕ) (hh : 0 < h) (C D x y : ℝ) (hc : (C : ℂ) ≠ 0) :
    let w := Real.pi*α
    let δ := fun j : ℕ => (rowFreeEnergy w R h C 0 : ℂ)-(rowFreeEnergy w R h C (j : ℤ) : ℂ)
    forwardWalkWeight (fun j => harmonicSingle w R h x y 1 (j : ℤ))
      (fun j => harmonicDouble w R h D 1 (j : ℤ)) δ 0 h =
      (((y : ℂ)+(-1 : ℂ)^R*(x : ℂ))^(h%2) *
        ∏ j ∈ range (h/2), (restoredMark x y (C*D) (midpointAngle w R h j) : ℂ)) /
          ∏ j ∈ range (h-1), δ (j+1) := by
  dsimp only
  let w := Real.pi*α
  let δ := fun j : ℕ => (rowFreeEnergy w R h C 0 : ℂ)-(rowFreeEnergy w R h C (j : ℤ) : ℂ)
  have hCr : C ≠ 0 := fun he => hc (by rw [he, Complex.ofReal_zero])
  have hn j (hj : 0<j) (hjh : j < 0+h) : δ j ≠ 0 := by
    have he : rowFreeEnergy w R h C 0 ≠ rowFreeEnergy w R h C (j : ℤ) := by
      intro henergy
      have hz := (rowFreeEnergy_eq_at_resonance_iff α hα R h C hCr (j:ℤ)).mp henergy.symm
      omega
    unfold δ
    exact_mod_cast sub_ne_zero.mpr he
  obtain ⟨u,v,hs,hp⟩ := exists_reflection_roots x (C*D)
  have H := manuscript_paired_reflection_formula α hα R h hh C D x y hc u v hp hs
  dsimp only at H
  simp_rw [single_eq_harmonicSingle, double_eq_harmonicDouble, freeEnergy_eq_rowFreeEnergy] at H
  rw [forwardWalkWeight_eq_tiling_div _ _ δ 0 h hn]
  simpa only [intermediateProduct, zero_add, add_comm 1, Nat.cast_zero, δ] using H

#print axioms row_forwardWalk_formula

/-- The same tilings can be split at the final step. This form is
convenient when the matrix-power walks are read backward from their terminal
harmonic. -/
theorem tilingWeight_split_last (single double : ℕ → K) (r n : ℕ) :
    tilingWeight single double r (n+2) =
      tilingWeight single double r (n+1) * single (r+n+1) +
        tilingWeight single double r n * double (r+n) := by
  induction n using Nat.twoStepInduction generalizing r with
  | zero => simp [tilingWeight]
  | one =>
    simp only [tilingWeight]
    ring
  | more n ih₀ ih₁ =>
    rw [tilingWeight]
    rw [ih₁ (r+1), ih₀ (r+2)]
    have hr₁ : tilingWeight single double r (n+2+1) =
        single r * tilingWeight single double (r+1) (n+1+1) +
          double r * tilingWeight single double (r+2) (n+1) := by
      rw [show n+2+1 = (n+1)+2 by omega, tilingWeight]
    have hr₀ : tilingWeight single double r (n+2) =
        single r * tilingWeight single double (r+1) (n+1) +
          double r * tilingWeight single double (r+2) n := by rw [tilingWeight]
    rw [hr₁,hr₀]
    simp only [Nat.add_left_comm, Nat.add_comm]
    ring

#print axioms tilingWeight_split_last

private theorem intermediateProduct_split_last (δ : ℕ → K) (r n : ℕ) :
    intermediateProduct δ r (n+2) = intermediateProduct δ r (n+1) * δ (r+n+1) := by
  simp only [intermediateProduct, show n+2-1 = n+1 by omega, show n+1-1 = n by omega]
  rw [prod_range_succ]
  congr 2
  omega

private theorem intermediateProduct_split_last_two (δ : ℕ → K) (r n : ℕ) :
    intermediateProduct δ r (n+2) =
      intermediateProduct δ r n * (if n = 0 then 1 else δ (r+n)) * δ (r+n+1) := by
  rw [intermediateProduct_split_last]
  cases n with
  | zero => simp [intermediateProduct]
  | succ n =>
    rw [intermediateProduct_split_last δ r n]
    simp [Nat.add_assoc]

/-- Splitting the directed path sum at the final hop gives the same
possible single and double arrivals, with the detuning paid at their
penultimate site and not at either resonant endpoint. -/
theorem forwardWalkWeight_split_last (single double δ : ℕ → K) (r n : ℕ)
    (hne : ∀ j, r < j → j < r+(n+2) → δ j ≠ 0) :
    forwardWalkWeight single double δ r (n+2) =
      (forwardWalkWeight single double δ r (n+1) / δ (r+n+1)) * single (r+n+1) +
      (forwardWalkWeight single double δ r n / (if n = 0 then 1 else δ (r+n))) *
        double (r+n) := by
  have hne₁ : ∀ j, r < j → j < r+(n+1) → δ j ≠ 0 :=
    fun j hj hJ => hne j hj (by omega)
  have hne₀ : ∀ j, r < j → j < r+n → δ j ≠ 0 :=
    fun j hj hJ => hne j hj (by omega)
  have hlast : δ (r+n+1) ≠ 0 := hne _ (by omega) (by omega)
  have hpen : (if n = 0 then 1 else δ (r+n)) ≠ 0 := by
    split_ifs with hn
    · exact one_ne_zero
    · exact hne _ (by omega) (by omega)
  have hprod : intermediateProduct δ r (n+2) ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro j hj
    have hJ := mem_range.mp hj
    exact hne _ (by omega) (by omega)
  apply mul_right_cancel₀ hprod
  rw [clear_forward_detunings single double δ r (n+2) hne, add_mul,
    tilingWeight_split_last]
  rw [← clear_forward_detunings single double δ r (n+1) hne₁,
    ← clear_forward_detunings single double δ r n hne₀]
  congr 1
  · rw [intermediateProduct_split_last]
    field_simp
  · rw [intermediateProduct_split_last_two]
    field_simp

#print axioms forwardWalkWeight_split_last

end ExtendedHarper.Reflection
