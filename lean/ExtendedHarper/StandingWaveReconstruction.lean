import ExtendedHarper.StandingWaveBounds

/-! Reconstructing the finitely supported harmonic coefficients of the
manuscript's two standing waves, with zero extension outside the guard. -/

noncomputable section

namespace ExtendedHarper

open Filter Topology
open Polynomial
open scoped BigOperators Polynomial Matrix Matrix.Norms.Operator

def guardedInteriorAmplitude (w : ℝ) (R : ℤ) (h : ℕ) (C D x y E s : ℝ)
    (a : Fin 2 → ℂ) : HarmonicInterior h → ℂ :=
  (interiorDetuning w R h C D x y E s)⁻¹ *ᵥ (resonantToInterior w R h C D x y s *ᵥ a)

/-- The two harmonic equations actually used for reconstruction, with
the same interior amplitudes and the manuscript's even/odd parity. -/
theorem guardedStandingWave_equations (w : ℝ) (R : ℤ) (h : ℕ) (C D x y E s : ℝ)
    (a : Fin 2 → ℂ)
    (hI : IsUnit (interiorDetuning w R h C D x y E s))
    (he : effectiveResonantBlock w R h C D x y E s *ᵥ a = (E : ℂ) • a) :
    let b := guardedInteriorAmplitude w R h C D x y E s a
    interiorHarmonicMatrix w R h C D x y s *ᵥ b +
        resonantToInterior w R h C D x y s *ᵥ a = (E : ℂ) • b ∧
      resonantBlock w R h C D x y s *ᵥ a +
        interiorToResonant w R h C D x y s *ᵥ b = (E : ℂ) • a := by
  let b := guardedInteriorAmplitude w R h C D x y E s a
  have hb : interiorDetuning w R h C D x y E s *ᵥ b =
      resonantToInterior w R h C D x y s *ᵥ a :=
    (interior_equation_iff w R h C D x y E s a b hI).mpr rfl
  constructor
  · rw [interiorDetuning,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec] at hb
    exact (add_comm _ _).trans (eq_sub_iff_add_eq.mp hb.symm)
  · exact (eliminate_interior w R h C D x y E s a b hI hb).trans he

def responseWalkPolynomial (w : ℝ) (R : ℤ) (h : ℕ) (C D x y E : ℝ) (n : ℕ) :
    Matrix (HarmonicInterior h) (Fin 2) ℂ[X] :=
  (gradedHarmonicMatrix Subtype.val (interiorWalkCoefficient w R h C D x y E))^n *
    schurRightPolynomial w R h C D x y E

private theorem responseWalkPolynomial_eval (w : ℝ) (R : ℤ) (h : ℕ)
    (C D x y E s : ℝ) (n : ℕ) (hU : IsUnit (interiorDetuning w R h C D x y E 0)) :
    let U := (interiorDetuning w R h C D x y E 0)⁻¹
    let Q := U * (interiorHarmonicMatrix w R h C D x y s -
      interiorHarmonicMatrix w R h C D x y 0)
    (responseWalkPolynomial w R h C D x y E n).map (evalRingHom (s : ℂ)) =
      Q^n * U * resonantToInterior w R h C D x y s := by
  dsimp only
  have hq : (gradedHarmonicMatrix Subtype.val (interiorWalkCoefficient w R h C D x y E)).map
      (evalRingHom (s : ℂ)) = (interiorDetuning w R h C D x y E 0)⁻¹ *
        (interiorHarmonicMatrix w R h C D x y s - interiorHarmonicMatrix w R h C D x y 0) := by
    ext i j
    exact graded_interiorWalk_eval w R h C D x y E s i j hU
  rw [responseWalkPolynomial,Matrix.map_mul,Matrix.map_pow,schurRightPolynomial_eval,hq,
    Matrix.mul_assoc]

theorem responseWalkPolynomial_coeff (w : ℝ) (R : ℤ) (h : ℕ) (C D x y E : ℝ)
    (n : ℕ) (i : HarmonicInterior h) (j : Fin 2) (k : ℕ) :
    (responseWalkPolynomial w R h C D x y E n i j).coeff k =
      ∑ b : HarmonicInterior h, ∑ p : Fin n → HarmonicInterior h,
        if harmonicWalkOrder Subtype.val i n p + (b.val-resonantHarmonic h j).natAbs = k then
          harmonicWalkCoeff (interiorWalkCoefficient w R h C D x y E) i b n p *
            ((interiorDetuning w R h C D x y E 0)⁻¹ * resonantToInterior w R h C D x y 1) b j
        else 0 := by
  simp only [responseWalkPolynomial,Matrix.mul_apply]
  simp_rw [power_eq_harmonicWalk_sum,graded_harmonicWalk_coeff,Finset.sum_mul,finsetSum_coeff,
    schurRightPolynomial,monomial_mul_monomial,coeff_monomial]
  rfl

theorem displacement_le_harmonicWalkOrder {I : Type*} [DecidableEq I] {K : Type*}
    [Semiring K] (coord : I → ℤ) (F : Matrix I I K) (i j : I)
    (n : ℕ) (p : Fin n → I) (hn : harmonicWalkCoeff F i j n p ≠ 0) :
    (coord i-coord j).natAbs ≤ harmonicWalkOrder coord i n p := by
  induction n generalizing i with
  | zero =>
    have hij : i = j := by
      by_contra hx
      simp [harmonicWalkCoeff,hx] at hn
    simp [hij,harmonicWalkOrder]
  | succ n ih =>
    have hn' : harmonicWalkCoeff F (p 0) j n (Fin.tail p) ≠ 0 := by
      intro hz
      exact hn (by simp [harmonicWalkCoeff,hz])
    rw [harmonicWalkOrder, show coord i-coord j = (coord i-coord (p 0))+
      (coord (p 0)-coord j) by ring]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left (ih _ _ hn') _)

/-- Every retained term reaching a harmonic has order at least
the distance from its resonant source. This is the grading used for
the error of zero extension, not just the crossing coefficient. -/
theorem responseWalkPolynomial_below_distance (w : ℝ) (R : ℤ) (h : ℕ)
    (C D x y E : ℝ) (n : ℕ) (i : HarmonicInterior h) (j : Fin 2) (k : ℕ)
    (hk : k < (i.val-resonantHarmonic h j).natAbs) :
    (responseWalkPolynomial w R h C D x y E n i j).coeff k = 0 := by
  rw [responseWalkPolynomial_coeff]
  apply Finset.sum_eq_zero
  intro b _
  apply Finset.sum_eq_zero
  intro p _
  split_ifs with hp
  · by_cases hz : harmonicWalkCoeff (interiorWalkCoefficient w R h C D x y E) i b n p = 0
    · simp [hz]
    · have hn := displacement_le_harmonicWalkOrder Subtype.val _ i b n p hz
      have hd : (i.val-resonantHarmonic h j).natAbs ≤ (i.val-b.val).natAbs +
          (b.val-resonantHarmonic h j).natAbs := by
        rw [show i.val-resonantHarmonic h j = (i.val-b.val) + (b.val-resonantHarmonic h j) by ring]
        exact Int.natAbs_add_le _ _
      omega
  · rfl

#print axioms guardedStandingWave_equations
#print axioms responseWalkPolynomial_below_distance

def finiteResponsePolynomial (w : ℝ) (R : ℤ) (h : ℕ) (C D x y E : ℝ) (N : ℕ) :
    Matrix (HarmonicInterior h) (Fin 2) ℂ[X] :=
  ∑ n ∈ Finset.range N, responseWalkPolynomial w R h C D x y E n

/-- The exact response matrix is the finite graded walk polynomial plus
the same controlled inverse tail, now with only one endpoint factor. -/
theorem finiteResponsePolynomial_eval_add_tail (α : ℝ) (hα : Irrational α) (R : ℤ)
    (h : ℕ) (C D x y : ℝ) (hC : C ≠ 0) (N : ℕ) :
    let w := Real.pi*α
    let E₀ := rowFreeEnergy w R h C 0
    ∀ᶠ p : ℝ × ℝ in 𝓝 (E₀,(0 : ℝ)),
      let U := (interiorDetuning w R h C D x y p.1 0)⁻¹
      let Q := U * (interiorHarmonicMatrix w R h C D x y p.2 - interiorHarmonicMatrix w R h C D x y 0)
      let B := resonantToInterior w R h C D x y p.2
      (interiorDetuning w R h C D x y p.1 p.2)⁻¹ * B =
        (finiteResponsePolynomial w R h C D x y p.1 N).map (evalRingHom (p.2 : ℂ)) +
          Q^N * (interiorDetuning w R h C D x y p.1 p.2)⁻¹ * B := by
  dsimp only
  filter_upwards [interior_detuning_neumann α hα R h C D x y hC,
    interior_detuning_truncate α hα R h C D x y hC N] with p hn ht
  simp only [← Matrix.nonsing_inv_eq_ringInverse] at ht
  conv_lhs => rw [ht]
  have hsum :
      (finiteResponsePolynomial (Real.pi*α) R h C D x y p.1 N).map (evalRingHom (p.2 : ℂ)) =
        ∑ n ∈ Finset.range N, (responseWalkPolynomial (Real.pi*α) R h C D x y p.1 n).map
          (evalRingHom (p.2 : ℂ)) := by
    ext i j
    simp only [finiteResponsePolynomial,Matrix.sum_apply,Matrix.map_apply]
    exact map_sum (evalRingHom (p.2 : ℂ))
      (fun n => responseWalkPolynomial (Real.pi*α) R h C D x y p.1 n i j) (Finset.range N)
  rw [hsum]
  simp only [responseWalkPolynomial_eval _ R h C D x y p.1 p.2 _ hn.1,
    Matrix.add_mul,Matrix.sum_mul, Matrix.mul_assoc]

def distanceToPair (h : ℕ) (i : ℤ) : ℕ := min i.natAbs (i-(h : ℤ)).natAbs

theorem distanceToPair_le_resonance (h : ℕ) (i : ℤ) (j : Fin 2) :
    distanceToPair h i ≤ (i-resonantHarmonic h j).natAbs := by
  fin_cases j <;> simp [distanceToPair,resonantHarmonic]

theorem distanceToPair_pos (h : ℕ) (i : HarmonicInterior h) :
    0 < distanceToPair h i.val := by
  obtain ⟨_,h₀,hh⟩ := Finset.mem_filter.mp i.property
  rw [distanceToPair,lt_min_iff]
  exact ⟨Nat.pos_of_ne_zero (by simpa using h₀),
    Nat.pos_of_ne_zero (by simpa using sub_ne_zero.mpr hh)⟩

theorem distanceToPair_le_guard (h : ℕ) (i : HarmonicInterior h) :
    distanceToPair h i.val ≤ h+1 := by
  have hi := Finset.mem_Icc.mp (Finset.mem_filter.mp i.property).1
  by_cases hs : i.val ≤ (h : ℤ)
  · apply (min_le_left _ _).trans
    omega
  · apply (min_le_right _ _).trans
    omega

theorem finiteResponsePolynomial_factor (w : ℝ) (R : ℤ) (h : ℕ) (C D x y E : ℝ)
    (N : ℕ) (i : HarmonicInterior h) (j : Fin 2) :
    (X : ℂ[X])^(distanceToPair h i.val) ∣ finiteResponsePolynomial w R h C D x y E N i j := by
  rw [X_pow_dvd_iff]
  intro k hk
  simp only [finiteResponsePolynomial,Matrix.sum_apply,finsetSum_coeff]
  exact Finset.sum_eq_zero fun n _ =>
    responseWalkPolynomial_below_distance w R h C D x y E n i j k
      (hk.trans_le (distanceToPair_le_resonance h i.val j))

#print axioms finiteResponsePolynomial_eval_add_tail
#print axioms finiteResponsePolynomial_factor

private theorem response_coeff_continuousAt (α : ℝ) (hα : Irrational α) (R : ℤ)
    (h : ℕ) (C D x y : ℝ) (hC : C ≠ 0) (N k : ℕ)
    (i : HarmonicInterior h) (j : Fin 2) :
    let w := Real.pi*α
    ContinuousAt (fun E => (finiteResponsePolynomial w R h C D x y E N i j).coeff k)
      (rowFreeEnergy w R h C 0) := by
  dsimp only
  let w := Real.pi*α
  let E₀ := rowFreeEnergy w R h C 0
  have hinv : ContinuousAt (fun E : ℝ => (interiorDetuning w R h C D x y E 0)⁻¹) E₀ := by
    let f : ℝ → ℝ × ℝ := fun E => (E,0)
    have hf : ContinuousAt f E₀ := (continuous_id.prodMk continuous_const).continuousAt
    have ha : ContinuousAt (fun p : ℝ × ℝ => (interiorDetuning w R h C D x y p.1 p.2)⁻¹)
        (f E₀) := detuning_inv_continuousAt α hα R h C D x y hC
    exact ha.comp hf
  have hwalk (a b : HarmonicInterior h) (n : ℕ) (p : Fin n → HarmonicInterior h) :
      ContinuousAt (fun E => harmonicWalkCoeff (interiorWalkCoefficient w R h C D x y E)
        a b n p) E₀ := by
    induction n generalizing a with
    | zero => simp [harmonicWalkCoeff]; exact continuousAt_const
    | succ n ih =>
      simp only [harmonicWalkCoeff]
      apply ContinuousAt.mul _ (ih (p 0) (Fin.tail p))
      exact (matrix_entry_continuous _ _).continuousAt.comp (hinv.mul continuousAt_const)
  simp only [finiteResponsePolynomial,Matrix.sum_apply,finsetSum_coeff,responseWalkPolynomial_coeff]
  apply continuousAt_finite_sum
  intro n _
  apply continuousAt_finite_sum
  intro b _
  apply continuousAt_finite_sum
  intro p _
  split_ifs
  · apply (hwalk i b n p).mul
    simp only [Matrix.mul_apply]
    apply continuousAt_finite_sum
    intro a _
    exact ((matrix_entry_continuous b a).continuousAt.comp hinv).mul continuousAt_const
  · exact continuousAt_const

private theorem response_uniform_degree (h N : ℕ) (i : HarmonicInterior h) (j : Fin 2) :
    ∃ M : ℕ, ∀ (w : ℝ) (R : ℤ) (C D x y E : ℝ),
      (finiteResponsePolynomial w R h C D x y E N i j).natDegree ≤ M := by
  classical
  let ord (n : ℕ) (q : HarmonicInterior h × (Fin n → HarmonicInterior h)) :=
    harmonicWalkOrder Subtype.val i n q.2 + (q.1.val-resonantHarmonic h j).natAbs
  let deg (n : ℕ) := Finset.univ.sup (ord n)
  refine ⟨(Finset.range N).sup deg, ?_⟩
  intro w R C D x y E
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  simp only [finiteResponsePolynomial,Matrix.sum_apply,finsetSum_coeff,responseWalkPolynomial_coeff]
  apply Finset.sum_eq_zero
  intro n hn
  apply Finset.sum_eq_zero
  intro b _
  apply Finset.sum_eq_zero
  intro p _
  have hw : ord n (b,p) ≤ deg n := Finset.le_sup (f := ord n) (Finset.mem_univ (b,p))
  have hm : deg n ≤ (Finset.range N).sup deg := Finset.le_sup hn
  have hne : ord n (b,p) ≠ k := ((hw.trans hm).trans_lt hk).ne
  simp only [ord] at hne
  simp only [ite_eq_right hne]

theorem guardedResponse_entry_bound (α : ℝ) (hα : Irrational α) (R : ℤ)
    (h : ℕ) (C D x y : ℝ) (hC : C ≠ 0) (i : HarmonicInterior h) (j : Fin 2) :
    let w := Real.pi*α
    let E₀ := rowFreeEnergy w R h C 0
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ p : ℝ × ℝ in 𝓝 (E₀,(0:ℝ)),
      ‖((interiorDetuning w R h C D x y p.1 p.2)⁻¹ *
        resonantToInterior w R h C D x y p.2) i j‖ ≤ K*|p.2|^(distanceToPair h i.val) := by
  dsimp only
  let w := Real.pi*α
  let E₀ := rowFreeEnergy w R h C 0
  let N := h+2
  let d := distanceToPair h i.val
  let F (E : ℝ) := finiteResponsePolynomial w R h C D x y E N i j
  have hd : 0 < d := distanceToPair_pos h i
  have hdN : d ≤ N := (distanceToPair_le_guard h i).trans (by dsimp [N]; omega)
  have hF₀ (E : ℝ) : (F E).coeff 0 = 0 :=
    (X_pow_dvd_iff.mp (finiteResponsePolynomial_factor w R h C D x y E N i j)) 0 hd
  have hf (E : ℝ) : ∃ H : ℂ[X], F E = monomial 0 ((F E).coeff 0) + X^d*H := by
    obtain ⟨H,hH⟩ := finiteResponsePolynomial_factor w R h C D x y E N i j
    exact ⟨H,by simpa only [hF₀,monomial_zero_right,zero_add] using hH⟩
  obtain ⟨K,hK,hP⟩ := polynomial_factor_uniform hd
    (fun k => response_coeff_continuousAt α hα R h C D x y hC N k i j) hf
    (by
      obtain ⟨M,hM⟩ := response_uniform_degree h N i j
      exact ⟨M,hM w R C D x y⟩)
  obtain ⟨L,hL,hT⟩ := interior_detuning_tail_bound α hα R h C D x y hC N
  obtain ⟨U,V,hU,hV,hUV⟩ := schur_endpoint_bounds w R h C D x y
  have hs : ∀ᶠ p : ℝ × ℝ in 𝓝 (E₀,(0:ℝ)), |p.2| ≤ 1 :=
    (continuous_snd.continuousAt (x := (E₀,(0:ℝ)))).tendsto.eventually abs_eventually_le_one
  refine ⟨K+L*V,by positivity,?_⟩
  filter_upwards [hP,hT,hs,finiteResponsePolynomial_eval_add_tail α hα R h C D x y hC N,
    (continuous_snd.continuousAt (x := (E₀,(0:ℝ)))).tendsto.eventually hUV] with p hp htail hs' he hUV'
  let Q := (interiorDetuning w R h C D x y p.1 0)⁻¹ *
    (interiorHarmonicMatrix w R h C D x y p.2 - interiorHarmonicMatrix w R h C D x y 0)
  let G := (interiorDetuning w R h C D x y p.1 p.2)⁻¹
  let B := resonantToInterior w R h C D x y p.2
  have hb : ‖B‖ ≤ V := hUV'.2.trans (mul_le_of_le_one_right hV hs')
  have hT' : ‖Q^N*G‖ ≤ L*|p.2|^N := by
    simpa only [Q,G,Matrix.nonsing_inv_eq_ringInverse] using htail
  have he' : (G*B) i j = (F p.1).eval (p.2 : ℂ) + ((Q^N*G)*B) i j := by
    simpa only [Matrix.add_apply,Matrix.map_apply,coe_evalRingHom,Q,G,B,F]
      using congrArg (fun M : Matrix (HarmonicInterior h) (Fin 2) ℂ => M i j) he
  have hPre : ‖(F p.1).eval (p.2 : ℂ)‖ ≤ K*|p.2|^d := by
    change ‖(F p.1).eval (p.2 : ℂ) - (p.2 : ℂ)^0*(F p.1).coeff 0‖ ≤ _ at hp
    simpa only [hF₀,pow_zero,mul_zero,sub_zero] using hp
  have hTail : ‖((Q^N*G)*B) i j‖ ≤ (L*V)*|p.2|^d :=
    calc
      _ ≤ ‖(Q^N*G)*B‖ := entry_norm_le _ _ _
      _ ≤ ‖Q^N*G‖*‖B‖ := Matrix.linfty_opNorm_mul _ _
      _ ≤ (L*|p.2|^d)*V := mul_le_mul (hT'.trans
        (mul_le_mul_of_nonneg_left (abs_pow_order hs' hdN) hL)) hb (norm_nonneg _) (by positivity)
      _ = _ := by ring
  change ‖(G*B) i j‖ ≤ _
  rw [he',add_mul]
  exact (norm_add_le _ _).trans (add_le_add hPre hTail)

/-- Every reconstructed interior amplitude has the order prescribed
by its distance to the pair, uniformly as the energy approaches resonance. -/
theorem guardedInteriorAmplitude_bound (α : ℝ) (hα : Irrational α) (R : ℤ)
    (h : ℕ) (C D x y : ℝ) (hC : C ≠ 0) (a : Fin 2 → ℂ) (i : HarmonicInterior h) :
    let w := Real.pi*α
    let E₀ := rowFreeEnergy w R h C 0
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ p : ℝ × ℝ in 𝓝 (E₀,(0:ℝ)),
      ‖guardedInteriorAmplitude w R h C D x y p.1 p.2 a i‖ ≤ K*|p.2|^(distanceToPair h i.val) := by
  dsimp only
  obtain ⟨K,hK,hK'⟩ := guardedResponse_entry_bound α hα R h C D x y hC i 0
  obtain ⟨L,hL,hL'⟩ := guardedResponse_entry_bound α hα R h C D x y hC i 1
  refine ⟨K*‖a 0‖+L*‖a 1‖,by positivity,?_⟩
  filter_upwards [hK',hL'] with p hp hq
  rw [guardedInteriorAmplitude,Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,add_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_right hp (norm_nonneg _))
    (mul_le_mul_of_nonneg_right hq (norm_nonneg _))).trans_eq (by ring)

#print axioms guardedInteriorAmplitude_bound

/-- The reflection symmetry of the full finite solve, not just of its
two-dimensional Schur complement. -/
theorem guardedInteriorAmplitude_reflect (w : ℝ) (R : ℤ) (h : ℕ)
    (C D x y E s : ℝ) (a : Fin 2 → ℂ) (q : ℂ)
    (ha : a ∘ Fin.revPerm = q • a) (i : HarmonicInterior h) :
    guardedInteriorAmplitude w R h C D x y E s a (reflectInterior h i) =
      q*guardedInteriorAmplitude w R h C D x y E s a i := by
  let u := reflectInterior h
  let v : Equiv.Perm (Fin 2) := Fin.revPerm
  let F := interiorDetuning w R h C D x y E s
  let B := resonantToInterior w R h C D x y s
  have hB : B.submatrix u v = B := by
    ext i j
    simp only [B,u,v,Matrix.submatrix_apply,resonantToInterior,resonantHarmonic_reflect,
      reflectInterior_val,harmonicEntry_reflect]
  have hF : F.submatrix u u = F := by
    ext i j
    simp only [F,Matrix.submatrix_apply,interiorDetuning,Matrix.sub_apply,Matrix.smul_apply,
      interiorHarmonicMatrix,reflectInterior_val,u,harmonicEntry_reflect,Matrix.one_apply,
      (reflectInterior h).injective.eq_iff]
  have hFi : F⁻¹.submatrix u u = F⁻¹ := by
    rw [← Matrix.inv_submatrix_equiv,hF]
  have hP : (F⁻¹*B).submatrix u v = F⁻¹*B := by
    rw [← Matrix.submatrix_mul_equiv _ _ u u v,hFi,hB]
  have he := Matrix.submatrix_mulVec_equiv (F⁻¹*B) (a ∘ v) u v
  have hv : (a ∘ v) ∘ v.symm = a := by ext; simp
  rw [hP,hv,ha,Matrix.mulVec_smul] at he
  have he' := congrFun he i
  simp only [Pi.smul_apply,smul_eq_mul,Function.comp_apply] at he'
  simpa only [guardedInteriorAmplitude,Matrix.mulVec_mulVec,F,B,u] using he'.symm

theorem harmonicWave_reflect (w : ℝ) (R : ℤ) (h : ℕ) (i j : ℤ) :
    wave (harmonicMomentum w R h ((h : ℤ)-i)) j =
      wave (harmonicMomentum w R h i) (-j) := by
  rw [wave,wave,harmonicMomentum_reflect]
  push_cast
  rw [show (-harmonicMomentum w R h i+(R : ℝ)*(2*Real.pi))*(j : ℝ) =
      harmonicMomentum w R h i * -(j : ℝ) + ((R*j : ℤ) : ℝ)*(2*Real.pi) by push_cast; ring]
  rw [Reflection.phase_add,Reflection.phase_int_twopi,mul_one]

def guardedStandingWave (w : ℝ) (R : ℤ) (h : ℕ) (C D x y E s : ℝ) (a : Fin 2 → ℂ)
    (j : ℤ) : ℂ :=
  (∑ i : Fin 2, a i * wave (harmonicMomentum w R h (resonantHarmonic h i)) j) +
    ∑ i : HarmonicInterior h, guardedInteriorAmplitude w R h C D x y E s a i *
      wave (harmonicMomentum w R h i.val) j

/-- Harmonic reflection gives the exact even and odd physical waves. -/
theorem guardedStandingWave_reflect (w : ℝ) (R : ℤ) (h : ℕ)
    (C D x y E s : ℝ) (a : Fin 2 → ℂ) (q : ℂ)
    (ha : a ∘ Fin.revPerm = q • a) (j : ℤ) :
    guardedStandingWave w R h C D x y E s a (-j) =
      q*guardedStandingWave w R h C D x y E s a j := by
  unfold guardedStandingWave
  rw [mul_add,Finset.mul_sum,Finset.mul_sum]
  congr 1
  · rw [← Equiv.sum_comp Fin.revPerm (fun i : Fin 2 =>
      a i * wave (harmonicMomentum w R h (resonantHarmonic h i)) (-j))]
    apply Finset.sum_congr rfl
    intro i _
    have hi := congrFun ha i
    simp only [Function.comp_apply,Pi.smul_apply,smul_eq_mul] at hi
    rw [hi,resonantHarmonic_reflect,harmonicWave_reflect,neg_neg,mul_assoc]
  · rw [← Equiv.sum_comp (reflectInterior h) (fun i : HarmonicInterior h =>
      guardedInteriorAmplitude w R h C D x y E s a i * wave (harmonicMomentum w R h i.val) (-j))]
    apply Finset.sum_congr rfl
    intro i _
    rw [guardedInteriorAmplitude_reflect w R h C D x y E s a q ha,
      reflectInterior_val,harmonicWave_reflect,neg_neg,mul_assoc]

#print axioms guardedStandingWave_reflect

theorem harmonicWave_norm (κ : ℝ) (j : ℤ) : ‖wave κ j‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

def pairWave (w : ℝ) (R : ℤ) (h : ℕ) (a : Fin 2 → ℂ) (j : ℤ) : ℂ :=
  ∑ i : Fin 2, a i * wave (harmonicMomentum w R h (resonantHarmonic h i)) j

/-- Uniform proximity to the two free harmonics, before specializing
their normalization to the free sine and cosine. -/
theorem guardedStandingWave_near_pair (α : ℝ) (hα : Irrational α) (R : ℤ)
    (h : ℕ) (C D x y : ℝ) (hC : C ≠ 0) (a : Fin 2 → ℂ) :
    let w := Real.pi*α
    let E₀ := rowFreeEnergy w R h C 0
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ p : ℝ × ℝ in 𝓝 (E₀,(0:ℝ)), ∀ j : ℤ,
      ‖guardedStandingWave w R h C D x y p.1 p.2 a j - pairWave w R h a j‖ ≤ K*|p.2| := by
  dsimp only
  let w := Real.pi*α
  let E₀ := rowFreeEnergy w R h C 0
  choose K hK hk using guardedInteriorAmplitude_bound α hα R h C D x y hC a
  have hs : ∀ᶠ p : ℝ × ℝ in 𝓝 (E₀,(0:ℝ)), |p.2| ≤ 1 :=
    (continuous_snd.continuousAt (x := (E₀,(0:ℝ)))).tendsto.eventually abs_eventually_le_one
  refine ⟨∑ i, K i, Finset.sum_nonneg (fun i _ => hK i), ?_⟩
  filter_upwards [eventually_all.mpr hk,hs] with p hp hs'
  intro j
  simp only [guardedStandingWave,pairWave,add_sub_cancel_left]
  calc
    _ ≤ ∑ i : HarmonicInterior h, ‖guardedInteriorAmplitude w R h C D x y p.1 p.2 a i *
        wave (harmonicMomentum w R h i.val) j‖ := norm_sum_le _ _
    _ ≤ ∑ i : HarmonicInterior h, K i*|p.2| := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul,harmonicWave_norm,mul_one]
      exact (hp i).trans (mul_le_mul_of_nonneg_left
        (by simpa only [pow_one] using abs_pow_order hs' (distanceToPair_pos h i)) (hK i))
    _ = _ := (Finset.sum_mul _ _ _).symm

#print axioms guardedStandingWave_near_pair

end ExtendedHarper
