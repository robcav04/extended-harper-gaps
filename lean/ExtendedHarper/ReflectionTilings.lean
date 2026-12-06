import ExtendedHarper.ReflectionDeterminant

/-! Manuscript §3.2, lines 251–265: classify the contributing Leibniz
permutations of the signed tridiagonal determinant by their first tile. -/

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

/-- Classify the admissible Leibniz terms at the first site. A contributing
permutation fixes zero, or swaps zero and one; in the latter case assigning
zero to any later column makes the term vanish. The remaining permutation
is on the tail, so iteration gives only singleton and adjacent double tiles. -/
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

#print axioms tilingMatrix_det


/-- Identify the clamped-index form of B with its three literal diagonals.
The endpoint coefficients vanish before any exterior index is used. -/
theorem intervalMatrix_eq_tilingMatrix {L : Type*} [Field L] {h : ℕ}
    (Z : ℕ → L) (a b u v y : L)
    (hL : Z 0 = a) (hR : ∀ j < h, ¬ j+1 < h → Z j = b) :
    intervalMatrix (fun i : Fin h => Z i.val) a b u v y =
      tilingMatrix (fun j => y+(u+v)*Z j) (fun j => v*(b-Z j))
        (fun j => u*(a-Z (j+1))) 0 h := by
  ext i j
  have hprev (hi : i.val ≠ 0) : (j = intervalPrev i) ↔ i.val = j.val+1 := by
    rw [← Fin.val_inj]
    dsimp [intervalPrev]
    omega
  have hnext (hi : i.val+1 < h) : (j = intervalNext i) ↔ j.val = i.val+1 := by
    rw [← Fin.val_inj]
    simp [intervalNext, hi]
  have hleft : (if j = intervalPrev i then u*(a-Z i.val) else 0) =
      (if i.val = j.val+1 then u*(a-Z (j.val+1)) else 0) := by
    by_cases hi : i.val = 0
    · simp [hi, hL]
    · by_cases hj : i.val = j.val+1
      · have hp := (hprev hi).2 hj
        simp only [ite_eq_left hp, ite_eq_left hj]
        rw [hj]
      · have hp : j ≠ intervalPrev i := fun h => hj ((hprev hi).1 h)
        simp only [ite_eq_right hp, ite_eq_right hj]
  have hright : (if j = intervalNext i then v*(b-Z i.val) else 0) =
      (if j.val = i.val+1 then v*(b-Z i.val) else 0) := by
    by_cases hi : i.val+1 < h
    · by_cases hj : j.val = i.val+1
      · simp only [ite_eq_left ((hnext hi).2 hj), ite_eq_left hj]
      · have hp : j ≠ intervalNext i := fun h => hj ((hnext hi).1 h)
        simp only [ite_eq_right hp, ite_eq_right hj]
    · have hn : j.val ≠ i.val+1 := by omega
      simp [hR i.val i.isLt hi, hn]
  simp only [intervalMatrix, Matrix.of_apply, hleft, hright, tilingMatrix, zero_add]
  by_cases hd : i.val = j.val
  · have hij : j = i := (Fin.ext hd).symm
    have hu : j.val ≠ i.val+1 := by omega
    have hl : i.val ≠ j.val+1 := by omega
    simp only [ite_eq_left hd, ite_eq_left hij, ite_eq_right hu, ite_eq_right hl, add_zero]
  · have hij : j ≠ i := fun hh => hd (congrArg Fin.val hh.symm)
    simp only [ite_eq_right hd, ite_eq_right hij, zero_add]
    by_cases hu : j.val = i.val+1
    · have hl : i.val ≠ j.val+1 := by omega
      simp only [ite_eq_left hu, ite_eq_right hl, zero_add]
    · by_cases hl : i.val = j.val+1
      · simp only [ite_eq_right hu, ite_eq_left hl, add_zero]
      · simp only [ite_eq_right hu, ite_eq_right hl, add_zero]

/-- Lines 251–272 together: dividing the weighted tiling sum by the nonzero
detunings gives the signed forward reflection. This lemma checks its numerator. -/
theorem manuscript_signed_tiling_product {L : Type*} [Field L] {h : ℕ} (a q u v y : L)
    (ha : a ≠ 0) (hq : q ≠ 0) (hroot : ∀ n : ℕ, 0 < n → q^n ≠ 1)
    (hres : a^2*q^(h-1) = 1) :
    let Z := fun j : ℕ => a*q^j
    tilingWeight (fun j => y+(u+v)*Z j)
      (fun j => -u*v*(a-Z (j+1))*(a⁻¹-Z j)) 0 h =
      ∏ j : Fin h, (y+u*Z j.val+v/(Z j.val)) := by
  dsimp only
  let Z := fun j : ℕ => a*q^j
  have hL : Z 0 = a := by simp [Z]
  have hR (j : ℕ) (hj : j < h) (hj' : ¬ j+1 < h) : Z j = a⁻¹ := by
    have he : j = h-1 := by omega
    dsimp [Z]
    rw [he, ← one_div]
    apply (eq_div_iff ha).2
    calc
      a*q^(h-1)*a = a^2*q^(h-1) := by ring
      _ = 1 := hres
  have hm := intervalMatrix_eq_tilingMatrix Z a a⁻¹ u v y hL hR
  have hd := congrArg Matrix.det hm
  rw [tilingMatrix_det] at hd
  rw [intervalMatrix_geometric_det a q u v y ha hq hroot hres] at hd
  have hs : (fun j : ℕ => -(v*(a⁻¹-Z j)*(u*(a-Z (j+1))))) =
      (fun j : ℕ => -u*v*(a-Z (j+1))*(a⁻¹-Z j)) := by
    funext j
    ring
  rw [hs] at hd
  exact hd.symm

#print axioms manuscript_signed_tiling_product


/-- The actual double hop times its unused detuning, with the sign of the
neighbor transposition, as in manuscript lines 251–258. -/
theorem doubleHop_detuning_eq_tile (q k η c d u v : ℂ) (j : ℕ)
    (hq : q ≠ 0) (hk : k ≠ 0) (hη : η ≠ 0) (hc : c ≠ 0)
    (hqη : q = η^2) (huv : u*v = c*d) :
    let a := η*k
    let Z := fun i : ℕ => a*q^i
    d*(k*q^(j+1))*(freeEnergy q k c 0-freeEnergy q k c (j+1)) =
      -u*v*(a-Z (j+1))*(a⁻¹-Z j) := by
  dsimp only
  have he := energy_factor q k c (j+1) hq hk hc
  apply_fun (fun s : ℂ => s*c) at he
  rw [div_mul_cancel₀ _ hc] at he
  have ht : (η*k - η*k*q^(j+1))*((η*k)⁻¹-η*k*q^j) =
      (q^(j+1)-1)*(k^2*q^(j+1)-1) := by
    have hs : (η*k)^2*q^j = k^2*q^(j+1) := by
      rw [pow_succ, hqη]
      ring
    calc
      _ = (1-q^(j+1))*(1-(η*k)^2*q^j) := by field_simp
      _ = _ := by rw [hs]; ring
  calc
    _ = -d * (((q^(j+1)-1)*(k^2*q^(j+1)-1))*c) := by rw [he]; ring
    _ = -u*v*(η*k - η*k*q^(j+1))*((η*k)⁻¹-η*k*q^j) := by
      calc
        _ = -(c*d)*((q^(j+1)-1)*(k^2*q^(j+1)-1)) := by ring
        _ = -(u*v)*((q^(j+1)-1)*(k^2*q^(j+1)-1)) := by rw [huv]
        _ = _ := by rw [← ht]; ring

#print axioms doubleHop_detuning_eq_tile


/-- The first equality of the manuscript's signed reflection formula. The
left-hand side is the actual forward tiling expansion with denominators
cleared, divided by the product of interior detunings. -/
theorem manuscript_forward_tiling_formula (α : ℝ) (hα : Irrational α) (R : ℤ)
    (h : ℕ) (hh : 0 < h) (c d u v y : ℂ) (hc : c ≠ 0) (huv : u*v = c*d) :
    let w := Real.pi * α
    let q := phase (2*w)
    let k := phase (R*Real.pi-h*w)
    let η := phase w
    let Z := fun j : ℕ => η*k*q^j
    let δ := fun j : ℕ => freeEnergy q k c 0 - freeEnergy q k c j
    let den := ∏ j ∈ Finset.range (h-1), δ (j+1)
    tilingWeight (fun j => y+(u+v)*Z j)
      (fun j => d*(k*q^(j+1))*δ (j+1)) 0 h / den =
      (∏ j : Fin h, physicalFactor q k η u v y j.val) / den := by
  dsimp only
  set w := Real.pi * α
  set q := phase (2*w)
  set k := phase (R*Real.pi-h*w)
  set η := phase w
  let a := η*k
  have hq : q ≠ 0 := phase_ne_zero _
  have hk : k ≠ 0 := phase_ne_zero _
  have hη : η ≠ 0 := phase_ne_zero _
  have hqη : q = η^2 := by change phase (2*w) = (phase w)^2; rw [phase_pow]; norm_num
  have hroot (n : ℕ) (hn : 0 < n) : q^n ≠ 1 := by
    change phase (2*(Real.pi*α)) ^ n ≠ 1
    rw [← mul_assoc]
    exact phase_pow_ne_one_of_irrational α hα n hn
  have har : a^2*q^(h-1) = 1 := by
    rw [show a^2 = η^2*k^2 by exact mul_pow η k 2, ← hqη]
    have hqh : q * q^(h-1) = q^h := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ h)]
    rw [mul_comm q (k^2), mul_assoc, hqh]
    exact resonant_phase w R h
  have hdouble : (fun j : ℕ => d*(k*q^(j+1))*(freeEnergy q k c 0-freeEnergy q k c (j+1))) =
      (fun j : ℕ => -u*v*(a-a*q^(j+1))*(a⁻¹-a*q^j)) :=
    funext (fun j => doubleHop_detuning_eq_tile q k η c d u v j hq hk hη hc hqη huv)
  rw [hdouble, manuscript_signed_tiling_product a q u v y (mul_ne_zero hη hk) hq hroot har]
  congr 1
  exact Finset.prod_congr rfl (fun j _ => by simp [physicalFactor, a, mul_assoc])

#print axioms manuscript_forward_tiling_formula

end ExtendedHarper.Reflection
