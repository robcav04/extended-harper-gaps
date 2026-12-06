import ExtendedHarper.JacobiCocycleEstimates
import Mathlib.Analysis.Matrix.PosDef

/-! A two-dimensional singular-direction split for the complex avalanche
principle. In determinant modulus one the error is exactly the reciprocal
of the operator norm. -/

noncomputable section
namespace ExtendedHarper
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder
open Matrix

local notation "M₂" => Matrix (Fin 2) (Fin 2) ℂ
set_option maxHeartbeats 1500000

private theorem norm_unitary_conj (U : unitary M₂) (B : M₂) :
    ‖Unitary.conjStarAlgAut ℂ M₂ U B‖ = ‖B‖ := by
  simp only [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
    CStarRing.norm_coe_unitary_mul,CStarRing.norm_mul_coe_unitary]

private theorem diagSingle_norm (i : Fin 2) (c : ℂ) :
    ‖(diagonal (Pi.single i c) : M₂)‖ = ‖c‖ := by
  rw [l2_opNorm_diagonal,Pi.norm_single]

private theorem diagSingle_star (i : Fin 2) :
    star (diagonal (Pi.single i (1 : ℂ)) : M₂) = diagonal (Pi.single i (1 : ℂ)) := by
  ext a b
  by_cases h : a = b
  · subst b
    by_cases ha : a = i <;> simp [Matrix.star_apply,ha]
  · have h' := Ne.symm h
    simp [Matrix.star_apply,diagonal_apply_ne,h,h']

private theorem gram_diagSingle (d : Fin 2 → ℂ) (i : Fin 2) :
    diagonal (Pi.single i (1 : ℂ)) * diagonal d * diagonal (Pi.single i (1 : ℂ)) =
      (diagonal (Pi.single i (d i)) : M₂) := by
  rw [diagonal_mul_diagonal,diagonal_mul_diagonal]
  congr 1
  funext a
  by_cases h : a = i
  · subst a
    simp
  · simp [Pi.single_eq_of_ne h]

private theorem split_norm_sq (A : M₂) (U : unitary M₂) (d : Fin 2 → ℂ)
    (h : star (U : M₂) * (star A * A) * (U : M₂) = diagonal d) (i : Fin 2) :
    ‖A * (U : M₂) * diagonal (Pi.single i (1 : ℂ)) * star (U : M₂)‖^2 = ‖d i‖ := by
  rw [← Unitary.coe_star,CStarRing.norm_mul_coe_unitary, pow_two,← CStarRing.norm_star_mul_self]
  simp only [star_mul,diagSingle_star]
  have he : (diagonal (Pi.single i (1 : ℂ)) * (star (U : M₂) * star A)) *
      (A * (U : M₂) * diagonal (Pi.single i (1 : ℂ))) =
      diagonal (Pi.single i (1 : ℂ)) * (star (U : M₂) * (star A * A) * (U : M₂)) *
        diagonal (Pi.single i (1 : ℂ)) := by noncomm_ring
  rw [he,h,gram_diagSingle,diagSingle_norm]

theorem matrix_two_singular_split (A : M₂) (hd : ‖A.det‖ = 1) :
    ∃ (u v : Fin 2 → ℂ) (E : M₂), A = vecMulVec u v + E ∧
      ‖vecMulVec u v‖ = ‖A‖ ∧ ‖E‖ = ‖A‖⁻¹ := by
  classical
  let G := star A * A
  have hG : G.PosSemidef := posSemidef_conjTranspose_mul_self A
  let H : G.IsHermitian := hG.1
  let U := H.eigenvectorUnitary
  let d (j : Fin 2) : ℂ := (H.eigenvalues j : ℂ)
  have he (j : Fin 2) : ‖d j‖ = H.eigenvalues j :=
    Complex.norm_of_nonneg (hG.eigenvalues_nonneg j)
  have hdiag : star (U : M₂) * G * (U : M₂) = diagonal d := by
    simpa only [U,d,Function.comp_def, RCLike.ofReal_eq_complex_ofReal, Unitary.conjStarAlgAut_apply,Unitary.coe_star,star_star] using
      H.conjStarAlgAut_star_eigenvectorUnitary
  have hprod : H.eigenvalues 0 * H.eigenvalues 1 = 1 := by
    have hdet := H.det_eq_prod_eigenvalues
    rw [Fin.prod_univ_two] at hdet
    change (star A * A).det = d 0 * d 1 at hdet
    have hn := congrArg norm hdet
    rw [Matrix.det_mul,Matrix.star_eq_conjTranspose,Matrix.det_conjTranspose,norm_mul,norm_mul, norm_star,hd,one_mul,he,he] at hn
    exact hn.symm
  obtain ⟨i,j,hij,hmax,hijprod⟩ : ∃ i j : Fin 2, i ≠ j ∧
      H.eigenvalues j ≤ H.eigenvalues i ∧ H.eigenvalues i * H.eigenvalues j = 1 := by
    rcases le_total (H.eigenvalues 0) (H.eigenvalues 1) with hh | hh
    · exact ⟨1,0,by decide,hh,by rwa [mul_comm]⟩
    · exact ⟨0,1,by decide,hh,hprod⟩
  have huniv (k : Fin 2) : k = i ∨ k = j := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
  have hdA : ‖A‖^2 = H.eigenvalues i := by
    rw [pow_two,← CStarRing.norm_star_mul_self]
    change ‖G‖ = _
    calc
      ‖G‖ = ‖d‖ := by
        have hs : G = Unitary.conjStarAlgAut ℂ M₂ U (diagonal d) := H.spectral_theorem
        rw [congrArg norm hs, norm_unitary_conj, l2_opNorm_diagonal]
      _ = H.eigenvalues i := ?_
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg (hG.eigenvalues_nonneg i)).mpr
      intro k
      rw [he]
      rcases huniv k with rfl | rfl
      · rfl
      · exact hmax
    · exact (he i) ▸ norm_le_pi_norm d i
  let Q (k : Fin 2) : M₂ := diagonal (Pi.single k 1)
  let T (k : Fin 2) := A * (U : M₂) * Q k * star (U : M₂)
  have hT (k : Fin 2) : ‖T k‖^2 = H.eigenvalues k :=
    (split_norm_sq A U d hdiag k).trans (he k)
  have hQ : Q i + Q j = 1 := by
    unfold Q
    ext k l
    by_cases hkl : k = l
    · subst l
      rcases huniv k with rfl | rfl <;> simp [hij,Ne.symm hij]
    · simp [diagonal_apply_ne _ hkl,one_apply_ne hkl]
  let x : Fin 2 → ℂ := Pi.single i 1
  have hv : Q i = vecMulVec x x := by
    ext k l
    by_cases hk : k = i <;> by_cases hl : l = i
    · subst k; subst l
      simp [Q,x,vecMulVec_apply]
    · subst k
      simp [Q,x,vecMulVec_apply,diagonal_apply_ne,Ne.symm hl,hl]
    · subst l
      simp [Q,x,vecMulVec_apply,diagonal_apply_ne,hk]
    · by_cases hkl : k = l
      · subst l
        simp [Q,x,vecMulVec_apply,hk]
      · simp [Q,x,vecMulVec_apply,diagonal_apply_ne,hkl,hk,hl]
  have hTi : T i = vecMulVec ((A * (U : M₂)) *ᵥ x) (x ᵥ* star (U : M₂)) := by
    dsimp only [T]
    rw [hv,mul_vecMulVec,vecMulVec_mul]
  refine ⟨(A * (U : M₂)) *ᵥ x, x ᵥ* star (U : M₂),T j,?_,?_,?_⟩
  · rw [← hTi]
    dsimp only [T]
    rw [← add_mul,← mul_add,hQ,mul_one,mul_assoc,← Unitary.coe_star,Unitary.coe_mul_star_self,mul_one]
  · rw [← hTi]
    exact le_antisymm (le_of_sq_le_sq ((hT i).trans hdA.symm).le (norm_nonneg _))
      (le_of_sq_le_sq (hdA.trans (hT i).symm).le (norm_nonneg _))
  · have hA0 : 0 < ‖A‖ := norm_pos_iff.mpr (fun hz => by simp [hz] at hd)
    have hp : (‖T j‖ * ‖A‖)^2 = 1 := by rw [mul_pow,hT,hdA,mul_comm,hijprod]
    have hn : ‖T j‖ * ‖A‖ = 1 :=
      le_antisymm (le_of_sq_le_sq (hp.trans (one_pow 2).symm).le zero_le_one)
        (le_of_sq_le_sq ((one_pow 2).trans hp.symm).le (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
    rw [← one_div]
    exact (eq_div_iff hA0.ne').mpr hn

theorem matrix_two_vecMulVec_norm (u v : Fin 2 → ℂ) :
    ‖(vecMulVec u v : M₂)‖ =
      ‖(WithLp.toLp 2 u : EuclideanSpace ℂ (Fin 2))‖ *
        ‖(WithLp.toLp 2 (star v) : EuclideanSpace ℂ (Fin 2))‖ := by
  let x : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 u
  let y : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 (star v)
  have h := InnerProductSpace.symm_toEuclideanLin_rankOne x y
  change Matrix.toEuclideanLin.symm (InnerProductSpace.rankOne ℂ x y) =
    vecMulVec u (star (star v)) at h
  rw [star_star] at h
  have he : Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (vecMulVec u v) = InnerProductSpace.rankOne ℂ x y := by
    apply ContinuousLinearMap.coe_injective
    rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, ← h, LinearEquiv.apply_symm_apply]
  rw [Matrix.cstar_norm_def,he,InnerProductSpace.norm_rankOne]

#print axioms matrix_two_singular_split
#print axioms matrix_two_vecMulVec_norm

theorem matrix_two_vecMulVec_mul_norm (u v w x : Fin 2 → ℂ) :
    ‖(vecMulVec u v : M₂) * vecMulVec w x‖ =
      ‖v ⬝ᵥ w‖ * ‖(vecMulVec u x : M₂)‖ := by
  rw [vecMulVec_mul_vecMulVec]
  have hh : vecMulVec u ((v ⬝ᵥ w) • x) = (v ⬝ᵥ w) • vecMulVec u x := by
    ext i j
    simp only [vecMulVec_apply,Pi.smul_apply,Matrix.smul_apply,smul_eq_mul]
    ring
  rw [hh,norm_smul]

theorem avalanche_adjacent_error (A B R S E F : M₂) {η : ℝ} (hη : 0 ≤ η) (hη' : η ≤ 1)
    (hA : A = R + E) (hB : B = S + F) (hR : ‖R‖ = ‖A‖) (hS : ‖S‖ = ‖B‖)
    (hE : ‖E‖ ≤ η * ‖A‖) (hF : ‖F‖ ≤ η * ‖B‖) :
    |‖A * B‖ - ‖R * S‖| ≤ 3 * η * (‖A‖ * ‖B‖) := by
  refine (abs_norm_sub_norm_le _ _).trans ?_
  have he : A*B - R*S = R*F + E*S + E*F := by
    rw [hA,hB]
    noncomm_ring
  rw [he]
  calc
    _ ≤ ‖R * F‖ + ‖E * S‖ + ‖E * F‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ ‖R‖*‖F‖ + ‖E‖*‖S‖ + ‖E‖*‖F‖ :=
      add_le_add (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)) (norm_mul_le _ _)
    _ ≤ ‖A‖*(η*‖B‖) + (η*‖A‖)*‖B‖ + (η*‖A‖)*(η*‖B‖) := by
      rw [hR,hS]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hF (norm_nonneg _))
        (mul_le_mul_of_nonneg_right hE (norm_nonneg _)))
        (mul_le_mul hE hF (norm_nonneg _) (mul_nonneg hη (norm_nonneg _)))
    _ ≤ _ := by
      have hsq : η*η ≤ η := (mul_le_mul_of_nonneg_left hη' hη).trans_eq (mul_one _)
      calc
        _ = (2*η+η*η)*(‖A‖*‖B‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (norm_nonneg _) (norm_nonneg _))

#print axioms avalanche_adjacent_error

/-- The leading rank-one product telescopes exactly: the adjacent
overlaps are the only possible losses. The outer factors need not
be rank one. -/
theorem avalanche_rankOne_middle (A B : M₂) (u v : Fin 2 → ℂ) :
    ‖A * vecMulVec u v * B‖ * ‖(vecMulVec u v : M₂)‖ =
      ‖A * vecMulVec u v‖ * ‖vecMulVec u v * B‖ := by
  simp only [mul_vecMulVec,vecMulVec_mul,matrix_two_vecMulVec_norm]
  ring

def avalancheProduct (A : ℕ → M₂) : ℕ → M₂
  | 0 => 1
  | n+1 => A n * avalancheProduct A n

theorem avalanche_rankOne_chain_norm (u v : ℕ → Fin 2 → ℂ)
    (h : ∀ k, ‖(vecMulVec (u k) (v k) : M₂)‖ = 1) (n : ℕ) :
    ‖avalancheProduct (fun k => vecMulVec (u k) (v k)) (n+1)‖ =
      ∏ k ∈ Finset.range n, ‖(vecMulVec (u (k+1)) (v (k+1)) : M₂) * vecMulVec (u k) (v k)‖ := by
  induction n with
  | zero => simp [avalancheProduct,h]
  | succ n ih =>
    let R (k : ℕ) : M₂ := vecMulVec (u k) (v k)
    have ht := avalanche_rankOne_middle (R (n+1)) (avalancheProduct R n) (u n) (v n)
    rw [h,mul_one] at ht
    change ‖R (n+1) * R n * avalancheProduct R n‖ =
      ‖R (n+1) * R n‖ * ‖avalancheProduct R (n+1)‖ at ht
    change ‖R (n+1) * avalancheProduct R (n+1)‖ =
      ∏ k ∈ Finset.range (n+1), ‖R (k+1) * R k‖
    rw [show avalancheProduct R (n+1) = R n * avalancheProduct R n by rfl, ← mul_assoc,ht,Finset.prod_range_succ]
    rw [mul_comm ‖R (n+1) * R n‖]
    exact congrArg (fun a => a * ‖R (n+1) * R n‖) ih

#print axioms avalanche_rankOne_chain_norm

/-- In any term of the expansion, retain every principal overlap whose
two neighbouring positions were not replaced by errors. -/
theorem avalanche_masked_product_norm (u v : ℕ → Fin 2 → ℂ) (E : ℕ → M₂)
    (h : ∀ k, ‖(vecMulVec (u k) (v k) : M₂)‖ = 1) (mask : ℕ → Bool) (n : ℕ) :
    ‖avalancheProduct (fun k => if mask k then E k else vecMulVec (u k) (v k)) (n+1)‖ ≤
      (∏ k ∈ Finset.range (n+1), if mask k then ‖E k‖ else 1) *
      ∏ k ∈ Finset.range n, if mask k || mask (k+1) then 1 else
        ‖(vecMulVec (u (k+1)) (v (k+1)) : M₂) * vecMulVec (u k) (v k)‖ := by
  let R (k : ℕ) : M₂ := vecMulVec (u k) (v k)
  let A (k : ℕ) := if mask k then E k else R k
  let w (k : ℕ) := if mask k then ‖E k‖ else 1
  let b (k : ℕ) := if mask k || mask (k+1) then 1 else ‖R (k+1) * R k‖
  have hR (k : ℕ) : ‖R k‖ = 1 := h k
  have hA (k : ℕ) : ‖A k‖ = w k := by
    by_cases hk : mask k = true <;> simp [A,w,hk,hR]
  have hw (k : ℕ) : 0 ≤ w k := by rw [← hA]; positivity
  have hb (k : ℕ) : 0 ≤ b k := by unfold b; split <;> positivity
  change ‖avalancheProduct A (n+1)‖ ≤
    (∏ k ∈ Finset.range (n+1), w k) * ∏ k ∈ Finset.range n, b k
  induction n with
  | zero => simp [avalancheProduct,hA]
  | succ n ih =>
    have hl : ‖avalancheProduct A (n+1+1)‖ ≤
        w (n+1) * b n * ‖avalancheProduct A (n+1)‖ := by
      by_cases hn' : mask (n+1) = true
      · change ‖A (n+1)*avalancheProduct A (n+1)‖ ≤ _
        rw [show b n = 1 by simp [b,hn'],mul_one,← hA]
        exact norm_mul_le _ _
      by_cases hn : mask n = true
      · change ‖A (n+1)*avalancheProduct A (n+1)‖ ≤ _
        rw [show b n = 1 by simp [b,hn],mul_one,← hA]
        exact norm_mul_le _ _
      · have h1 : A (n+1) = R (n+1) := by simp [A,hn']
        have h0 : A n = R n := by simp [A,hn]
        have hh := avalanche_rankOne_middle (R (n+1)) (avalancheProduct A n) (u n) (v n)
        change ‖R (n+1) * R n * avalancheProduct A n‖ * ‖R n‖ =
          ‖R (n+1) * R n‖ * ‖R n * avalancheProduct A n‖ at hh
        rw [hR,mul_one] at hh
        change ‖A (n+1) * (A n * avalancheProduct A n)‖ ≤
          w (n+1) * b n * ‖A n * avalancheProduct A n‖
        rw [h1,h0,← mul_assoc,hh]
        simp [w,b,hn,hn']
    refine hl.trans ((mul_le_mul_of_nonneg_left ih (mul_nonneg (hw _) (hb _))).trans_eq ?_)
    rw [Finset.prod_range_succ w (n+1),Finset.prod_range_succ b n]
    ring

#print axioms avalanche_masked_product_norm

theorem avalancheProduct_congr {A B : ℕ → M₂} {n : ℕ} (h : ∀ k < n, A k = B k) :
    avalancheProduct A n = avalancheProduct B n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [avalancheProduct,avalancheProduct,h n (Nat.lt_succ_self n)]
    rw [ih (fun k hk => h k (hk.trans (Nat.lt_succ_self n)))]

theorem avalancheProduct_sum_powerset (R E : ℕ → M₂) (n : ℕ) :
    avalancheProduct (fun k => R k + E k) n =
      ∑ S ∈ (Finset.range n).powerset,
        avalancheProduct (fun k => if k ∈ S then E k else R k) n := by
  classical
  induction n with
  | zero => simp [avalancheProduct]
  | succ n ih =>
    let Q (S : Finset ℕ) (k : ℕ) := if k ∈ S then E k else R k
    let p := (Finset.range n).powerset
    have hn (S : Finset ℕ) (hs : S ∈ p) : n ∉ S :=
      Finset.notMem_of_mem_powerset_of_notMem hs (by simp)
    have hdis : Disjoint p (p.image (insert n)) := by
      apply Finset.disjoint_left.mpr
      intro S hs ht
      obtain ⟨T,_,rfl⟩ := Finset.mem_image.mp ht
      exact hn _ hs (Finset.mem_insert_self _ _)
    have hinj : Set.InjOn (insert n) (↑p : Set (Finset ℕ)) := by
      intro S hS T hT hST
      have hh S (hs : S ∈ p) : (insert n S).erase n = S := by
        simp [hn S hs]
      simpa [hh S hS,hh T hT] using congrArg (fun V : Finset ℕ => V.erase n) hST
    rw [avalancheProduct,ih,Finset.range_add_one,Finset.powerset_insert,Finset.sum_union hdis,
      Finset.sum_image hinj,add_mul,Finset.mul_sum,Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro S hs
      simp [avalancheProduct,hn S hs]
    · apply Finset.sum_congr rfl
      intro S _
      change E n * avalancheProduct (Q S) n =
        Q (insert n S) n * avalancheProduct (Q (insert n S)) n
      rw [show Q (insert n S) n = E n by simp [Q]]
      congr 1
      apply avalancheProduct_congr
      intro k hk
      simp [Q,ne_of_lt hk]

#print axioms avalancheProduct_sum_powerset

private theorem avalanche_masked_overlap_bound (a : ℕ → ℝ) (S : Finset ℕ) (n : ℕ)
    {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) (ha : ∀ k < n, γ ≤ a k) :
    (∏ k ∈ Finset.range n, if k ∈ S ∨ k+1 ∈ S then 1 else a k) ≤
      (∏ k ∈ Finset.range n, a k) *
        (∏ k ∈ Finset.range (n+1), if k ∈ S then γ⁻¹^2 else 1) := by
  let r (k : ℕ) : ℝ := if k ∈ S then γ⁻¹ else 1
  have hr (k : ℕ) : 1 ≤ r k := by
    by_cases h : k ∈ S
    · simp only [r,h,ite_true]
      rw [← one_div]
      exact (le_div_iff₀ hγ).mpr (by simpa using hγ1)
    · simp [r,h]
  have hr0 (k : ℕ) := zero_le_one.trans (hr k)
  have hrow (k : ℕ) (hk : k < n) :
      (if k ∈ S ∨ k+1 ∈ S then 1 else a k) ≤ a k * (r k * r (k+1)) := by
    have hbase : 1 ≤ a k*γ⁻¹ :=
      (le_mul_inv_iff₀ hγ).mpr (by simpa using ha k hk)
    have hnn : 0 ≤ a k := hγ.le.trans (ha k hk)
    by_cases hk' : k ∈ S
    · rw [ite_eq_left (Or.inl hk'),show r k = γ⁻¹ by simp [r,hk'],← mul_assoc]
      exact hbase.trans (le_mul_of_one_le_right (mul_nonneg hnn (inv_nonneg.mpr hγ.le)) (hr (k+1)))
    · by_cases hk'' : k+1 ∈ S
      · simpa [r,hk',hk''] using hbase
      · simp [r,hk',hk'']
  have hprod (m : ℕ) : 0 ≤ (∏ k ∈ Finset.range m, r k) :=
    Finset.prod_nonneg (fun k _ => hr0 k)
  have hprod' : 1 ≤ ∏ k ∈ Finset.range n, r (k+1) :=
    Finset.one_le_prod₀ (fun k _ => hr (k+1))
  have hleft : (∏ k ∈ Finset.range n, r k) ≤ ∏ k ∈ Finset.range (n+1), r k := by
    rw [Finset.prod_range_succ]
    exact le_mul_of_one_le_right (hprod _) (hr _)
  have hright : (∏ k ∈ Finset.range n, r (k+1)) ≤ ∏ k ∈ Finset.range (n+1), r k := by
    rw [Finset.prod_range_succ']
    exact le_mul_of_one_le_right (zero_le_one.trans hprod') (hr _)
  calc
    _ ≤ ∏ k ∈ Finset.range n, a k * (r k * r (k+1)) := by
      apply Finset.prod_le_prod₀
      · intro k hk
        split
        · norm_num
        · exact hγ.le.trans (ha k (Finset.mem_range.mp hk))
      · exact fun k hk => hrow k (Finset.mem_range.mp hk)
    _ = (∏ k ∈ Finset.range n, a k) *
        ((∏ k ∈ Finset.range n, r k) * ∏ k ∈ Finset.range n, r (k+1)) := by
      simp only [Finset.prod_mul_distrib]
    _ ≤ (∏ k ∈ Finset.range n, a k) * (∏ k ∈ Finset.range (n+1), r k)^2 := by
      apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg
        (fun k hk => hγ.le.trans (ha k (Finset.mem_range.mp hk))))
      rw [pow_two]
      exact mul_le_mul hleft hright (zero_le_one.trans hprod') (hprod _)
    _ = _ := by
      rw [← Finset.prod_pow]
      congr 1
      apply Finset.prod_congr rfl
      intro k _
      by_cases hk : k ∈ S <;> simp [r,hk]


private theorem avalanche_masked_term_bound (u v : ℕ → Fin 2 → ℂ) (E : ℕ → M₂)
    (hR : ∀ k, ‖(vecMulVec (u k) (v k) : M₂)‖ = 1) (n : ℕ)
    {γ η : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hE : ∀ k < n+1, ‖E k‖ ≤ η)
    (ha : ∀ k < n, γ ≤ ‖(vecMulVec (u (k+1)) (v (k+1)) : M₂) * vecMulVec (u k) (v k)‖)
    (S : Finset ℕ) (hs : S ⊆ Finset.range (n+1)) :
    ‖avalancheProduct (fun k => if k ∈ S then E k else vecMulVec (u k) (v k)) (n+1)‖ ≤
      ‖avalancheProduct (fun k => vecMulVec (u k) (v k)) (n+1)‖ * (η * γ⁻¹^2)^S.card := by
  let R (k : ℕ) : M₂ := vecMulVec (u k) (v k)
  let a (k : ℕ) := ‖R (k+1) * R k‖
  let w (k : ℕ) := if k ∈ S then ‖E k‖ else 1
  let r (k : ℕ) := if k ∈ S then γ⁻¹^2 else 1
  let b (k : ℕ) := if k ∈ S ∨ k+1 ∈ S then 1 else a k
  have hmask : ‖avalancheProduct (fun k => if k ∈ S then E k else R k) (n+1)‖ ≤
      (∏ k ∈ Finset.range (n+1), w k) * ∏ k ∈ Finset.range n, b k := by
    simpa only [R,w,b,a,decide_eq_true_eq,Bool.or_eq_true] using
      (avalanche_masked_product_norm u v E hR (fun k => decide (k ∈ S)) n)
  rw [avalanche_rankOne_chain_norm u v hR]
  change _ ≤ (∏ k ∈ Finset.range n, a k) * (η * γ⁻¹ ^ 2)^S.card
  have hprod : 0 ≤ (∏ k ∈ Finset.range n, a k) := Finset.prod_nonneg (fun _ _ => norm_nonneg _)
  have hw : 0 ≤ (∏ k ∈ Finset.range (n+1), w k) :=
    Finset.prod_nonneg (fun _ _ => by unfold w; split <;> positivity)
  refine hmask.trans ((mul_le_mul_of_nonneg_left
    (avalanche_masked_overlap_bound a S n hγ hγ1 ha) hw).trans ?_)
  calc
    _ = (∏ k ∈ Finset.range n, a k) * (∏ k ∈ Finset.range (n+1), w k * r k) := by
      rw [Finset.prod_mul_distrib]
      ring
    _ ≤ (∏ k ∈ Finset.range n, a k) * (∏ k ∈ Finset.range (n+1), if k ∈ S then η * γ⁻¹^2 else 1) := by
      apply mul_le_mul_of_nonneg_left _ hprod
      apply Finset.prod_le_prod₀
      · intro k hk
        by_cases hm : k ∈ S
        · simpa only [w,r,hm,ite_true] using mul_nonneg (norm_nonneg (E k)) (sq_nonneg γ⁻¹)
        · simp [w,r,hm]
      · intro k hk
        by_cases hm : k ∈ S
        · simp only [w,r,hm,ite_true]
          exact mul_le_mul_of_nonneg_right (hE k (Finset.mem_range.mp hk)) (sq_nonneg _)
        · simp [w,r,hm]
    _ = _ := by
      congr 1
      rw [← Finset.prod_subset hs (fun k _ h => ite_eq_right h)]
      exact (Finset.prod_congr rfl (fun k hk => ite_eq_left hk)).trans (Finset.prod_const _)


/-- Relative norm control by the binomial sum over nonempty error masks. -/
theorem avalanche_product_error (u v : ℕ → Fin 2 → ℂ) (E : ℕ → M₂)
    (hR : ∀ k, ‖(vecMulVec (u k) (v k) : M₂)‖ = 1) (n : ℕ)
    {γ η : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hE : ∀ k < n+1, ‖E k‖ ≤ η)
    (ha : ∀ k < n, γ ≤ ‖(vecMulVec (u (k+1)) (v (k+1)) : M₂) * vecMulVec (u k) (v k)‖) :
    ‖avalancheProduct (fun k => vecMulVec (u k) (v k) + E k) (n+1) -
      avalancheProduct (fun k => vecMulVec (u k) (v k)) (n+1)‖ ≤
      ‖avalancheProduct (fun k => vecMulVec (u k) (v k)) (n+1)‖ *
        ((1+η * γ⁻¹^2)^(n+1)-1) := by
  classical
  let R (k : ℕ) : M₂ := vecMulVec (u k) (v k)
  let V := Finset.range (n+1)
  let Q (S : Finset ℕ) := avalancheProduct (fun k => if k ∈ S then E k else R k) (n+1)
  let t := η * γ⁻¹^2
  have hQ : Q ∅ = avalancheProduct R (n+1) := by simp [Q]
  have hmem : (∅ : Finset ℕ) ∈ V.powerset := by simp
  have hpartition (f : Finset ℕ → ℝ) :
      (∑ S ∈ V.powerset.erase ∅, f S) = (∑ S ∈ V.powerset, f S) - f ∅ :=
    eq_sub_iff_add_eq.mpr (Finset.sum_erase_add _ _ hmem)
  have hbin : (∑ S ∈ V.powerset, t^S.card) = (1+t)^(n+1) := by
    have h := Finset.prod_add (fun _ : ℕ => t) (fun _ => (1 : ℝ)) V
    simpa [V,Finset.prod_const,add_comm t 1] using h.symm
  have hexp : avalancheProduct (fun k => R k + E k) (n+1) -
      avalancheProduct R (n+1) = ∑ S ∈ V.powerset.erase ∅, Q S := by
    rw [avalancheProduct_sum_powerset,← hQ]
    exact (eq_sub_iff_add_eq.mpr (Finset.sum_erase_add _ _ hmem)).symm
  change _ ≤ ‖avalancheProduct R (n+1)‖ * ((1+t)^(n+1)-1)
  rw [hexp]
  calc
    _ ≤ ∑ S ∈ V.powerset.erase ∅, ‖Q S‖ := norm_sum_le _ _
    _ ≤ ∑ S ∈ V.powerset.erase ∅, ‖avalancheProduct R (n+1)‖ * t^S.card := by
      apply Finset.sum_le_sum
      intro S hs
      exact avalanche_masked_term_bound u v E hR n hγ hγ1 hE ha S
        (Finset.mem_powerset.mp (Finset.mem_of_mem_erase hs))
    _ = _ := by rw [← Finset.mul_sum,hpartition,hbin,Finset.card_empty,pow_zero]

#print axioms avalanche_product_error

private theorem avalanche_log_diff_le {x y m : ℝ} (hm : 0 < m) (hx : m ≤ x) (hy : m ≤ y) :
    |Real.log x - Real.log y| ≤ |x-y| / m := by
  have hxp := hm.trans_le hx
  have hyp := hm.trans_le hy
  have hle {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hb' : m ≤ b) (hab : b ≤ a) :
      Real.log a - Real.log b ≤ (a-b)/m := by
    have h := Real.log_le_sub_one_of_pos (div_pos ha hb)
    rw [Real.log_div ha.ne' hb.ne', div_sub_one hb.ne'] at h
    exact h.trans (div_le_div_of_nonneg_left (sub_nonneg.mpr hab) hm hb')
  rcases le_total y x with hxy | hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hyp hxy)),
      abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact hle hxp hyp hy hxy
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log hxp hxy)),
      abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub,neg_sub]
    exact hle hyp hxp hx hxy

/-- The short-chain complex avalanche estimate for norm-one blocks.
The two error terms compare the whole chain and the adjacent pairs
to their principal rank-one parts, respectively. -/
theorem avalanche_normalized_log_estimate (A : ℕ → M₂) (u v : ℕ → Fin 2 → ℂ) (E : ℕ → M₂)
    (hA : ∀ k, A k = vecMulVec (u k) (v k) + E k)
    (hNA : ∀ k, ‖A k‖ = 1) (hR : ∀ k, ‖(vecMulVec (u k) (v k) : M₂)‖ = 1)
    (n : ℕ) {η θ : ℝ} (hη : 0 ≤ η) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hηθ : 3*η ≤ θ/2)
    (hE : ∀ k < n+1, ‖E k‖ ≤ η) (hpair : ∀ k < n, θ ≤ ‖A (k+1) * A k‖)
    (hbin : (1+η * (θ/2)⁻¹^2)^(n+1)-1 ≤ 1/2) :
    |Real.log ‖avalancheProduct A (n+1)‖ -
        ∑ k ∈ Finset.range n, Real.log ‖A (k+1) * A k‖| ≤
      2*((1+η * (θ/2)⁻¹^2)^(n+1)-1) + (n : ℝ) * (6*η/θ) := by
  let R (k : ℕ) : M₂ := vecMulVec (u k) (v k)
  let D := (1+η * (θ/2)⁻¹^2)^(n+1)-1
  have he (k : ℕ) (hk : k < n) : |‖A (k+1)*A k‖ - ‖R (k+1)*R k‖| ≤ 3*η := by
    have hη1 : η ≤ 1 := by linarith
    have hh j (hj : j < n+1) : ‖E j‖ ≤ η*‖A j‖ := by simpa [hNA] using hE j hj
    simpa [hNA] using avalanche_adjacent_error (A (k+1)) (A k) (R (k+1)) (R k) (E (k+1)) (E k)
      hη hη1 (hA _) (hA _) ((hR _).trans (hNA _).symm) ((hR _).trans (hNA _).symm)
      (hh _ (Nat.succ_lt_succ hk)) (hh _ (hk.trans (Nat.lt_succ_self n)))
  have hpr (k : ℕ) (hk : k < n) : θ/2 ≤ ‖R (k+1)*R k‖ := by
    have hh := (abs_le.mp (he k hk)).2
    linarith [hpair k hk]
  have hp0 : 0 < ‖avalancheProduct R (n+1)‖ := by
    rw [show R = (fun k => vecMulVec (u k) (v k)) by rfl,avalanche_rankOne_chain_norm u v hR]
    exact Finset.prod_pos (fun k hk => (half_pos hθ).trans_le (hpr k (Finset.mem_range.mp hk)))
  have hh : |‖avalancheProduct A (n+1)‖ - ‖avalancheProduct R (n+1)‖| ≤
      ‖avalancheProduct R (n+1)‖*D := by
    refine (abs_norm_sub_norm_le _ _).trans ?_
    have hcon : A = fun k => R k + E k := funext hA
    rw [hcon]
    exact avalanche_product_error u v E hR n (half_pos hθ) (by linarith) hE hpr
  have haa : ‖avalancheProduct R (n+1)‖/2 ≤ ‖avalancheProduct A (n+1)‖ := by
    have h₁ := (abs_le.mp hh).1
    have h₂ := mul_le_mul_of_nonneg_left hbin hp0.le
    change ‖avalancheProduct R (n+1)‖ * D ≤ _ at h₂
    linarith
  have hlog : |Real.log ‖avalancheProduct A (n+1)‖ -
      Real.log ‖avalancheProduct R (n+1)‖| ≤ 2*D := by
    refine (avalanche_log_diff_le (half_pos hp0) haa (by linarith)).trans ?_
    apply (div_le_div_of_nonneg_right hh (half_pos hp0).le).trans_eq
    field_simp [hp0.ne']
  have hlogPair (k : ℕ) (hk : k < n) :
      |Real.log ‖R (k+1)*R k‖ - Real.log ‖A (k+1)*A k‖| ≤ 6*η/θ := by
    rw [abs_sub_comm]
    refine (avalanche_log_diff_le (half_pos hθ) (by linarith [hpair k hk]) (hpr k hk)).trans ?_
    exact (div_le_div_of_nonneg_right (he k hk) (half_pos hθ).le).trans_eq (by ring)
  have hlogR : Real.log ‖avalancheProduct R (n+1)‖ =
      ∑ k ∈ Finset.range n, Real.log ‖R (k+1)*R k‖ := by
    rw [show R = (fun k => vecMulVec (u k) (v k)) by rfl,avalanche_rankOne_chain_norm u v hR]
    exact Real.log_prod (fun k hk => ((half_pos hθ).trans_le (hpr k (Finset.mem_range.mp hk))).ne')
  have hsum : |(∑ k ∈ Finset.range n, Real.log ‖R (k+1)*R k‖) -
      ∑ k ∈ Finset.range n, Real.log ‖A (k+1)*A k‖| ≤ (n : ℝ)*(6*η/θ) := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    exact (Finset.sum_le_sum (fun k hk => hlogPair k (Finset.mem_range.mp hk))).trans_eq (by simp [nsmul_eq_mul])
  change _ ≤ 2*D + _
  calc
    _ = |(Real.log ‖avalancheProduct A (n+1)‖ - Real.log ‖avalancheProduct R (n+1)‖) +
      (Real.log ‖avalancheProduct R (n+1)‖ - ∑ k ∈ Finset.range n, Real.log ‖A (k+1)*A k‖)| := by
      congr 1
      ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add hlog (hlogR ▸ hsum))

#print axioms avalanche_normalized_log_estimate
end ExtendedHarper
