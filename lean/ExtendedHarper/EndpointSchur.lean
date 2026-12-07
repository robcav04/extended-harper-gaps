import ExtendedHarper.Tridiagonal

/-! The end-to-end Schur entry on the nonempty intermediate segment of the tridiagonal
harmonic matrix (Lemma 3.1, Step 2). When the endpoints are adjacent the entry is the
direct bond. -/

noncomputable section
namespace ExtendedHarper

open scoped BigOperators Matrix

variable {K : Type*} [Field K]

theorem tridiagonal_schur_entry {n : ℕ}
    (A : Matrix (Fin (n+1)) (Fin (n+1)) K) (s l r : K) (b : Fin n → K)
    (hz : ∀ i j : Fin (n+1), j.val+1 < i.val → A i j = 0)
    (hb : ∀ i : Fin n, A i.succ i.castSucc = -s * b i) :
    Pi.single (Fin.last n) (s*r) ⬝ᵥ (A⁻¹ *ᵥ Pi.single (0 : Fin (n+1)) (s*l)) =
      (s^(n+2) * (l * ∏ i : Fin n, b i) * r) / A.det := by
  rw [single_dotProduct, Matrix.mulVec_single]
  change s*r * (A⁻¹ (Fin.last n) 0 * (s*l)) = _
  rw [tridiagonal_endpoint_inverse A s b hz hb]
  simp only [div_eq_mul_inv, pow_succ]
  ring

end ExtendedHarper
