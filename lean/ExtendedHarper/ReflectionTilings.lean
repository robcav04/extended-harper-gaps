import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.Polynomial.Roots
import ExtendedHarper.IrrationalReflection

/-! The determinant of a tridiagonal matrix as a sum over tilings by single and adjacent
double tiles: classify the contributing Leibniz permutations by their first tile. Used
for the finite Dirichlet determinants of the scalar Thouless formula (Theorem 4.1, Step
1). -/

noncomputable section

namespace ExtendedHarper.Reflection

open Matrix Finset

variable {K : Type*} [CommRing K]

/-- A tridiagonal matrix on n consecutive intervals starting at r. The
two off-diagonal arrays are indexed by the start of the two-tile. -/
def tilingMatrix (d u l : ℕ → K) (r n : ℕ) : Matrix (Fin n) (Fin n) K :=
  .of fun i j =>
    if i.val = j.val then d (r + i.val)
    else if j.val = i.val + 1 then u (r + i.val)
    else if i.val = j.val + 1 then l (r + j.val)
    else 0

/-- Sum over single/double tiles. The double tile has determinant sign minus. -/
def tilingWeight (d D : ℕ → K) : ℕ → ℕ → K
  | _, 0 => 1
  | r, 1 => d r
  | r, n+2 => d r * tilingWeight d D (r+1) (n+1) + D r * tilingWeight d D (r+2) n

private theorem tilingMatrix_off_band (d u l : ℕ → K) (r n : ℕ) (i j : Fin n)
    (h₀ : i.val ≠ j.val) (h₁ : j.val ≠ i.val+1) (h₂ : i.val ≠ j.val+1) :
    tilingMatrix d u l r n i j = 0 := by
  simp [tilingMatrix, h₀, h₁, h₂]

private theorem tilingMatrix_tail (d u l : ℕ → K) (r n : ℕ) :
    (tilingMatrix d u l r (n+1)).submatrix Fin.succ Fin.succ =
    tilingMatrix d u l (r+1) n := by
  ext i j
  simp [tilingMatrix, Matrix.submatrix_apply, Fin.val_succ, Nat.add_assoc,
    Nat.add_comm 1 i.val, Nat.add_comm 1 j.val]

/-- Classify the admissible Leibniz terms at the first site. A contributing permutation
fixes zero, or swaps zero and one; in the latter case assigning zero to any later column
makes the term vanish. The rest of the permutation acts on the tail, so iteration gives
only single and adjacent double tiles. -/
private theorem tilingMatrix_expand_leibniz (d u l : ℕ → K) (r n : ℕ) :
    (tilingMatrix d u l r (n+2)).det =
      d r * (tilingMatrix d u l (r+1) (n+1)).det -
        u r * l r * (tilingMatrix d u l (r+2) n).det := by
  classical
  let M := tilingMatrix d u l r (n+2)
  let w (σ : Equiv.Perm (Fin (n+2))) : K :=
    ((Equiv.Perm.sign σ : ℤ) : K) * ∏ i, M (σ i) i
  let A (i : Fin (n+2)) := ∑ τ : Equiv.Perm (Fin (n+1)),
    w (Equiv.Perm.decomposeFin.symm (i,τ))
  have hsum : M.det = ∑ i, A i := by
    rw [Matrix.det_apply']
    change (∑ σ, w σ) = _
    rw [← Equiv.sum_comp Equiv.Perm.decomposeFin.symm w, Fintype.sum_prod_type]
  have hzero (i : Fin n) : A i.succ.succ = 0 := by
    apply Finset.sum_eq_zero
    intro τ _
    let σ := Equiv.Perm.decomposeFin.symm (i.succ.succ,τ)
    have hz : M (σ 0) 0 = 0 := by
      dsimp [σ,M]
      rw [Equiv.Perm.decomposeFin_symm_apply_zero]
      apply tilingMatrix_off_band <;> simp only [Fin.val_succ,Fin.val_zero] <;> omega
    change ((Equiv.Perm.sign σ : ℤ) : K) * (∏ k, M (σ k) k) = 0
    rw [Fin.prod_univ_succ,hz,zero_mul,mul_zero]
  have h₀ : A 0 = d r * (tilingMatrix d u l (r+1) (n+1)).det := by
    rw [Matrix.det_apply', Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro τ _
    simp only [w, Equiv.Perm.decomposeFin.symm_sign, ite_true, one_mul, Fin.prod_univ_succ,
      Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_succ,
      Equiv.swap_self, Equiv.refl_apply]
    rw [show M 0 0 = d r by simp [M,tilingMatrix]]
    have htail (i j : Fin (n+1)) :
        M i.succ j.succ = tilingMatrix d u l (r+1) (n+1) i j :=
      congrFun (congrFun (tilingMatrix_tail d u l r (n+1)) i) j
    simp_rw [htail]
    ring
  let p := (0 : Fin (n+1)).succ
  have h₁ : A p = -(u r * l r) * (tilingMatrix d u l (r+2) n).det := by
    unfold A
    rw [← Equiv.sum_comp (Equiv.Perm.decomposeFin (n := n)).symm, Fintype.sum_prod_type,
      Fin.sum_univ_succ]
    have hz (j : Fin n) : (∑ τ : Equiv.Perm (Fin n),
        w (Equiv.Perm.decomposeFin.symm (p,Equiv.Perm.decomposeFin.symm (j.succ,τ)))) = 0 := by
      apply Finset.sum_eq_zero
      intro τ _
      let e := Equiv.Perm.decomposeFin.symm (j.succ,τ)
      let σ := Equiv.Perm.decomposeFin.symm (p,e)
      let i := e.symm 0
      have hi : i ≠ 0 := by
        intro h
        have h' := e.apply_symm_apply 0
        change e i = 0 at h'
        rw [h] at h'
        exact (Fin.succ_ne_zero j) ((Equiv.Perm.decomposeFin_symm_apply_zero j.succ τ).symm.trans h')
      have hs : σ i.succ = 0 := by
        rw [show σ = _ from rfl, Equiv.Perm.decomposeFin_symm_apply_succ,
          show e i = 0 from e.apply_symm_apply _, show (0 : Fin (n+1)).succ = p from rfl,
          Equiv.swap_apply_right]
      have hzero : M (σ i.succ) i.succ = 0 := by
        rw [hs]
        apply tilingMatrix_off_band <;> simp only [Fin.val_succ, Fin.val_zero] <;>
          have hh : i.val ≠ 0 := fun h => hi (Fin.ext h) <;> omega
      change ((Equiv.Perm.sign σ : ℤ) : K) * (∏ k, M (σ k) k) = 0
      rw [Finset.prod_eq_zero (f := fun k => M (σ k) k) (Finset.mem_univ i.succ) hzero, mul_zero]
    simp_rw [hz, Finset.sum_const_zero, add_zero]
    rw [Matrix.det_apply', Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro τ _
    let e := Equiv.Perm.decomposeFin.symm (0,τ)
    let σ := Equiv.Perm.decomposeFin.symm (p,e)
    change ((Equiv.Perm.sign σ : ℤ) : K) * (∏ i, M (σ i) i) = _
    have hsign : ((Equiv.Perm.sign σ : ℤ) : K) = -((Equiv.Perm.sign τ : ℤ) : K) := by
      simp [σ,e,Equiv.Perm.decomposeFin.symm_sign,p]
    have hs₀ : σ 0 = p := Equiv.Perm.decomposeFin_symm_apply_zero p e
    have hs₁ : σ p = 0 := by
      change σ (0 : Fin (n+1)).succ = 0
      rw [show σ = _ from rfl, Equiv.Perm.decomposeFin_symm_apply_succ,
        show e 0 = 0 from Equiv.Perm.decomposeFin_symm_apply_zero 0 τ]
      exact Equiv.swap_apply_right 0 p
    have hs₂ (i : Fin n) : σ i.succ.succ = (τ i).succ.succ := by
      rw [show σ = _ from rfl, Equiv.Perm.decomposeFin_symm_apply_succ,
        show e i.succ = (τ i).succ by simp [e,Equiv.Perm.decomposeFin_symm_apply_succ]]
      apply Equiv.swap_apply_of_ne_of_ne
      · exact Fin.succ_ne_zero _
      · exact fun h => (Fin.succ_ne_zero (τ i)) (Fin.succ_inj.mp h)
    rw [hsign, Fin.prod_univ_succ, Fin.prod_univ_succ, hs₀, hs₁]
    simp_rw [hs₂]
    rw [show M p 0 = l r by simp [M,p,tilingMatrix], show M 0 p = u r by simp [M,p,tilingMatrix]]
    have htail (i j : Fin n) :
        M i.succ.succ j.succ.succ = tilingMatrix d u l (r+2) n i j := by
      simp [M,tilingMatrix,Fin.val_succ,Nat.add_assoc,Nat.add_comm 2 i.val,Nat.add_comm 2 j.val]
    simp_rw [htail]
    ring
  change M.det = _
  rw [hsum, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp_rw [hzero, Finset.sum_const_zero, add_zero]
  rw [h₀,h₁]
  ring

/-- Lines 260–265: the signed tridiagonal determinant equals the tiling sum. -/
theorem tilingMatrix_det (d u l : ℕ → K) (r n : ℕ) :
    (tilingMatrix d u l r n).det =
      tilingWeight d (fun j => - (u j * l j)) r n := by
  induction n using Nat.twoStepInduction generalizing r with
  | zero => simp [tilingWeight]
  | one => simp [tilingMatrix, tilingWeight]
  | more n ih₀ ih₁ =>
      rw [tilingMatrix_expand_leibniz, tilingWeight, ih₀, ih₁]
      ring

end ExtendedHarper.Reflection
