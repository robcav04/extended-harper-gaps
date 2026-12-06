import ExtendedHarper.OrbitFejer
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-! Bounded Laurent degree, encoded by clearing negative powers with a
unit-modulus monomial. This presentation is convenient for counting roots. -/

noncomputable section
namespace ExtendedHarper
open MeasureTheory
open Polynomial
local notation "𝕋" => AddCircle PhasePeriod
local notation "w" => (fun θ : 𝕋 => fourier 1 θ)
set_option maxHeartbeats 1000000

def PhasePolynomial (d : ℕ) (F : 𝕋 → ℂ) : Prop :=
  ∃ p : ℂ[X], p.natDegree ≤ 2*d ∧ ∀ θ, p.eval (w θ) = (w θ)^d*F θ

theorem PhasePolynomial.congr {d : ℕ} {F G : 𝕋 → ℂ} (h : PhasePolynomial d F)
    (he : F = G) : PhasePolynomial d G := he ▸ h

theorem phaseCharacter_ne_zero (θ : 𝕋) : w θ ≠ 0 := by
  apply norm_ne_zero_iff.mp
  change ‖fourier 1 θ‖ ≠ 0
  rw [fourier_one, Circle.norm_coe]
  norm_num

theorem phaseCharacter_injective : Function.Injective w := by
  intro x y h
  apply AddCircle.injective_toCircle phasePeriod_pos.out.ne'
  apply Subtype.ext
  simpa only [fourier_one] using h

theorem PhasePolynomial.constant (c : ℂ) : PhasePolynomial 0 (fun _ => c) := by
  exact ⟨Polynomial.C c,by simp,fun θ => by simp⟩

theorem PhasePolynomial.character : PhasePolynomial 1 w := by
  exact ⟨X^2,by simp,fun θ => by simp [pow_two]⟩

theorem PhasePolynomial.inv_character : PhasePolynomial 1 (fun θ : 𝕋 => (w θ)⁻¹) := by
  exact ⟨1,by simp,fun θ => by simp⟩

theorem PhasePolynomial.mono {a b : ℕ} {F : 𝕋 → ℂ} (h : PhasePolynomial a F) (hab : a ≤ b) :
    PhasePolynomial b F := by
  obtain ⟨p,hp,he⟩ := h
  refine ⟨X^(b-a)*p, (natDegree_mul_le ..).trans ?_,fun θ => ?_⟩
  · rw [natDegree_X_pow]
    omega
  · rw [eval_mul,eval_pow,eval_X,he,← mul_assoc,← pow_add,Nat.sub_add_cancel hab]

theorem PhasePolynomial.add {d : ℕ} {F G : 𝕋 → ℂ} (hF : PhasePolynomial d F)
    (hG : PhasePolynomial d G) : PhasePolynomial d (fun θ => F θ+G θ) := by
  obtain ⟨p,hp,he⟩ := hF
  obtain ⟨q,hq,hf⟩ := hG
  exact ⟨p+q,natDegree_add_le_of_degree_le hp hq,fun θ => by rw [eval_add,he,hf,mul_add]⟩

theorem PhasePolynomial.sub {d : ℕ} {F G : 𝕋 → ℂ} (hF : PhasePolynomial d F)
    (hG : PhasePolynomial d G) : PhasePolynomial d (fun θ => F θ-G θ) := by
  obtain ⟨p,hp,he⟩ := hF
  obtain ⟨q,hq,hf⟩ := hG
  exact ⟨p-q,(natDegree_sub_le ..).trans (max_le hp hq),fun θ => by rw [eval_sub,he,hf,mul_sub]⟩

theorem PhasePolynomial.mul {a b : ℕ} {F G : 𝕋 → ℂ} (hF : PhasePolynomial a F)
    (hG : PhasePolynomial b G) : PhasePolynomial (a+b) (fun θ => F θ*G θ) := by
  obtain ⟨p,hp,he⟩ := hF
  obtain ⟨q,hq,hf⟩ := hG
  refine ⟨p*q,(natDegree_mul_le ..).trans (by omega),fun θ => ?_⟩
  rw [eval_mul,he,hf,pow_add]
  ring

theorem PhasePolynomial.const_mul {d : ℕ} {F : 𝕋 → ℂ} (h : PhasePolynomial d F) (a : ℂ) :
    PhasePolynomial d (fun θ => a*F θ) := by
  simpa only [zero_add] using (PhasePolynomial.constant a).mul h

theorem PhasePolynomial.sum {ι : Type*} (s : Finset ι) {d : ℕ} (F : ι → 𝕋 → ℂ)
    (hF : ∀ i ∈ s, PhasePolynomial d (F i)) :
    PhasePolynomial d (fun θ => ∑ i ∈ s, F i θ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (PhasePolynomial.constant 0).mono (Nat.zero_le d)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hF _ (Finset.mem_insert_self ..)).add (ih (fun i hi => hF i (Finset.mem_insert_of_mem hi)))

private theorem pow_mul_inv_pow_eq {z : ℂ} (hz : z ≠ 0) {m n : ℕ} (hmn : n ≤ m) :
    z^m*(z⁻¹)^n = z^(m-n) := by
  conv_lhs => rw [← Nat.sub_add_cancel hmn, pow_add]
  -- Cancel the last power against its inverse.
  rw [mul_assoc, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hz), mul_one]

theorem PhasePolynomial.conj {d : ℕ} {F : 𝕋 → ℂ} (h : PhasePolynomial d F) :
    PhasePolynomial d (fun θ => (starRingEnd ℂ) (F θ)) := by
  obtain ⟨p,hp,he⟩ := h
  let q := ∑ n ∈ p.support, monomial (2*d-n) ((starRingEnd ℂ) (p.coeff n))
  refine ⟨q, natDegree_sum_le_of_forall_le _ _ (fun n _ => (natDegree_monomial_le _).trans
    (Nat.sub_le ..)), fun θ => ?_⟩
  let z : ℂ := w θ
  have hz : z ≠ 0 := phaseCharacter_ne_zero _
  have hiz : (starRingEnd ℂ) z = z⁻¹ := by
    apply (Complex.inv_eq_conj ?_).symm
    change ‖fourier 1 θ‖ = 1
    rw [fourier_one,Circle.norm_coe]
  change q.eval z = z^d*(starRingEnd ℂ) (F θ)
  have hs := he θ
  change p.eval z = z^d*F θ at hs
  have hsum : q.eval z = z^(2*d)*(starRingEnd ℂ) (p.eval z) := by
    rw [eval_eq_sum (p := p),Polynomial.sum,map_sum,Finset.mul_sum]
    simp only [q,eval_finsetSum,eval_monomial,map_mul,map_pow,hiz]
    apply Finset.sum_congr rfl
    intro n hn
    have hnn : n ≤ 2*d := (le_natDegree_of_mem_supp n hn).trans hp
    rw [← pow_mul_inv_pow_eq hz hnn]
    ring
  rw [hsum,hs,map_mul,map_pow,hiz,← mul_assoc,pow_mul_inv_pow_eq hz (by omega : d ≤ 2*d),
    show 2*d-d=d by omega]

theorem PhasePolynomial.translate {d : ℕ} {F : 𝕋 → ℂ} (h : PhasePolynomial d F)
    (ψ : 𝕋) : PhasePolynomial d (fun θ => F (θ+ψ)) := by
  obtain ⟨p,hp,he⟩ := h
  let q := Polynomial.C (w ψ)*X
  have hq : q.natDegree ≤ 1 := (natDegree_C_mul_le ..).trans natDegree_X.le
  refine ⟨Polynomial.C (((w ψ)^d)⁻¹) * p.comp q,
    (natDegree_C_mul_le ..).trans (natDegree_comp_le.trans (by
      simpa only [mul_one] using mul_le_mul' hp hq)), fun θ => ?_⟩
  have hw : w (θ+ψ) = w θ*w ψ := by
    simp only [fourier_one,AddCircle.toCircle_add,Circle.coe_mul]
  have hqeval : q.eval (w θ) = w (θ+ψ) := by rw [show q = Polynomial.C (w ψ)*X from rfl,eval_mul,eval_C,eval_X,hw,mul_comm]
  rw [eval_mul,eval_C,eval_comp,hqeval,he,hw,mul_pow]
  field_simp [phaseCharacter_ne_zero ψ]

theorem PhasePolynomial.zero_bound {d : ℕ} {F : 𝕋 → ℂ} (h : PhasePolynomial d F) :
    (∀ θ, F θ = 0) ∨ ∃ Z : Finset 𝕋, Z.card ≤ 2*d ∧ ∀ θ, F θ = 0 → θ ∈ Z := by
  classical
  obtain ⟨p,hp,he⟩ := h
  by_cases hz : p = 0
  · left
    intro θ
    have hθ := he θ
    rw [hz,eval_zero,eq_comm,mul_eq_zero] at hθ
    exact hθ.resolve_left (pow_ne_zero _ (phaseCharacter_ne_zero θ))
  · right
    let Z := ((p.roots.toFinset.finite_toSet).preimage phaseCharacter_injective.injOn).toFinset
    refine ⟨Z,?_ ,?_⟩
    · have hsub : Z.image w ⊆ p.roots.toFinset := by
        intro i hi
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
        simpa [Z] using hj
      calc
        Z.card = (Z.image w).card := (Finset.card_image_of_injective _ phaseCharacter_injective).symm
        _ ≤ p.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ p.roots.card := Multiset.toFinset_card_le _
        _ ≤ 2*d := p.card_roots'.trans hp
    · intro θ hθ
      suffices w θ ∈ p.roots.toFinset by simpa [Z]
      rw [Multiset.mem_toFinset,mem_roots hz,IsRoot,he,hθ,mul_zero]

#print axioms PhasePolynomial.zero_bound
end ExtendedHarper
