import ExtendedHarper.StandingWaveTuning
import ExtendedHarper.GuardedEnergyDerivative
import Mathlib.Algebra.Polynomial.Inductions

/-! Uniform estimates near the resonant pair, in the manuscript's
Schur reduction and signed tuning argument (§3.2). -/

noncomputable section

namespace ExtendedHarper

open Filter Topology Asymptotics
open scoped Matrix.Norms.Operator BigOperators Polynomial

theorem norm_eventually_le {X Y : Type*} [TopologicalSpace X]
    [SeminormedAddGroup Y] {x : X} {F : X → Y} (hf : ContinuousAt F x) :
    ∀ᶠ t in 𝓝 x, ‖F t‖ ≤ ‖F x‖ + 1 := by
  apply hf.norm.eventually (p := fun r : ℝ => r ≤ ‖F x‖ + 1)
  refine mem_of_superset (Iio_mem_nhds (by linarith : ‖F x‖ < ‖F x‖+1)) ?_
  intro t ht
  exact (show t < ‖F x‖ + 1 from ht).le

private theorem resonant_ne_interior (h : ℕ) (i : Fin 2) (j : HarmonicInterior h) :
    resonantHarmonic h i ≠ j.val := by
  have hj := (Finset.mem_filter.mp j.property).2
  unfold resonantHarmonic
  split_ifs <;> tauto

private theorem harmonicEndpoint_factor (w : ℝ) (R : ℤ) (h : ℕ)
    (C D x y s : ℝ) (i j : ℤ) (hij : i ≠ j) :
    harmonicEntry w R h C D x y s i j =
      (s : ℂ) * ((s : ℂ)^((i-j).natAbs-1)*harmonicEntry w R h C D x y 1 i j) := by
  rw [harmonicEntry_grading w R h C D x y s i j, ← mul_assoc, ← pow_succ']
  congr 2
  have hn : (i-j).natAbs ≠ 0 := by simpa using sub_ne_zero.mpr hij
  omega

private def endpointMatrix {m n : Type*} (w : ℝ) (R : ℤ) (h : ℕ)
    (C D x y s : ℝ) (f : m → ℤ) (g : n → ℤ) : Matrix m n ℂ :=
  fun i j => harmonicEntry w R h C D x y s (f i) (g j)

private theorem endpoint_norm_le {m n : Type*} [Fintype m] [Fintype n]
    (w : ℝ) (R : ℤ) (h : ℕ) (C D x y : ℝ) (f : m → ℤ) (g : n → ℤ)
    (hfg : ∀ i j, f i ≠ g j) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ s in 𝓝 (0:ℝ),
      ‖endpointMatrix w R h C D x y s f g‖ ≤ K*|s| := by
  let F (s : ℝ) : Matrix m n ℂ := fun i j =>
    (s : ℂ)^((f i-g j).natAbs-1)*harmonicEntry w R h C D x y 1 (f i) (g j)
  have hc : Continuous F := by
    apply continuous_matrix
    intro i j
    change Continuous (fun s : ℝ => (s : ℂ)^((f i-g j).natAbs-1) *
      harmonicEntry w R h C D x y 1 (f i) (g j))
    exact (Complex.continuous_ofReal.pow _).mul continuous_const
  refine ⟨‖F 0‖+1, by positivity, ?_⟩
  filter_upwards [norm_eventually_le hc.continuousAt (x := (0:ℝ))] with s hs
  have he : endpointMatrix w R h C D x y s f g =
      (s : ℂ) • F s := by
    ext i j
    exact harmonicEndpoint_factor w R h C D x y s (f i) (g j) (hfg i j)
  rw [he, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right hs (abs_nonneg _)

theorem schur_endpoint_bounds (w : ℝ) (R : ℤ) (h : ℕ) (C D x y : ℝ) :
    ∃ K L : ℝ, 0 ≤ K ∧ 0 ≤ L ∧ ∀ᶠ s in 𝓝 (0:ℝ),
      ‖interiorToResonant w R h C D x y s‖ ≤ K*|s| ∧
      ‖resonantToInterior w R h C D x y s‖ ≤ L*|s| := by
  obtain ⟨K,hK,hk⟩ := endpoint_norm_le w R h C D x y (resonantHarmonic h)
    (Subtype.val : HarmonicInterior h → ℤ) (resonant_ne_interior h)
  obtain ⟨L,hL,hl⟩ := endpoint_norm_le w R h C D x y
    (Subtype.val : HarmonicInterior h → ℤ) (resonantHarmonic h)
    (fun i j => (resonant_ne_interior h j i).symm)
  exact ⟨K,L,hK,hL,hk.and hl⟩

theorem detuning_inv_continuousAt (α : ℝ) (hα : Irrational α) (R : ℤ)
    (h : ℕ) (C D x y : ℝ) (hC : C ≠ 0) :
    let w := Real.pi*α
    ContinuousAt (fun p : ℝ × ℝ => (interiorDetuning w R h C D x y p.1 p.2)⁻¹)
      (rowFreeEnergy w R h C 0,0) := by
  dsimp only
  let T (p : ℝ × ℝ) := interiorDetuning (Real.pi*α) R h C D x y p.1 p.2
  have hc : Continuous T := interiorDetuning_continuous _ R h C D x y
  obtain ⟨u,hu⟩ := interiorDetuning_isUnit_at_resonance α hα R h C D x y hC
  have hi := NormedRing.inverse_continuousAt u
  rw [hu] at hi
  have hh : ContinuousAt Ring.inverse (T (rowFreeEnergy (Real.pi*α) R h C 0,0)) := hi
  rw [show (fun p : ℝ × ℝ => (interiorDetuning (Real.pi*α) R h C D x y p.1 p.2)⁻¹) =
    Ring.inverse ∘ T by funext p; exact Matrix.nonsing_inv_eq_ringInverse _]
  exact hh.comp hc.continuousAt

theorem detuning_isUnit_near (α : ℝ) (hα : Irrational α) (R : ℤ)
    (h : ℕ) (C D x y : ℝ) (hC : C ≠ 0) :
    let w := Real.pi*α
    ∀ᶠ p : ℝ × ℝ in 𝓝 (rowFreeEnergy w R h C 0,(0:ℝ)),
      IsUnit (interiorDetuning w R h C D x y p.1 p.2) :=
  (interiorDetuning_continuous _ R h C D x y).continuousAt.eventually
    (Units.isOpen.mem_nhds (interiorDetuning_isUnit_at_resonance α hα R h C D x y hC))

theorem entry_norm_le {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℂ) (i : m) (j : n) : ‖M i j‖ ≤ ‖M‖ := by
  rw [Matrix.linfty_opNorm_def]
  exact_mod_cast (Finset.single_le_sum (fun j _ => (zero_le : 0 ≤ ‖M i j‖₊))
    (Finset.mem_univ j)).trans (Finset.le_sup (f := fun i : m => ∑ j : n, ‖M i j‖₊)
      (Finset.mem_univ i))

private theorem norm_three_mul {l m n k : Type*} [Fintype l] [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix l m ℂ) (G : Matrix m n ℂ) (B : Matrix n k ℂ) :
    ‖A*G*B‖ ≤ ‖A‖*‖G‖*‖B‖ :=
  (Matrix.linfty_opNorm_mul _ _).trans
    (mul_le_mul_of_nonneg_right (Matrix.linfty_opNorm_mul _ _) (norm_nonneg _))

/-- The diagonal receives two endpoint couplings and hence is unchanged
to first order, uniformly in detuning near the free energy. -/
theorem pairDiagonal_uniform_bound (α : ℝ) (hα : Irrational α) (R : ℤ)
    (h : ℕ) (C D x y : ℝ) (hC : C ≠ 0) :
    let w := Real.pi*α
    let E₀ := rowFreeEnergy w R h C 0
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ p : ℝ × ℝ in 𝓝 (E₀,(0:ℝ)),
      |pairDiagonal w R h C D x y p.1 p.2-E₀| ≤ K*|p.2|^2 := by
  dsimp only
  let w := Real.pi*α
  let E₀ := rowFreeEnergy w R h C 0
  let G (p : ℝ × ℝ) := (interiorDetuning w R h C D x y p.1 p.2)⁻¹
  let U := ‖G (E₀,0)‖+1
  have hU : 0 ≤ U := by dsimp [U]; positivity
  obtain ⟨K,L,hK,hL,hKL⟩ := schur_endpoint_bounds w R h C D x y
  refine ⟨K*U*L, by positivity, ?_⟩
  filter_upwards [norm_eventually_le (detuning_inv_continuousAt α hα R h C D x y hC),
    (continuous_snd.continuousAt (x := (E₀,(0:ℝ)))).tendsto.eventually hKL] with p hG hp
  let A := interiorToResonant w R h C D x y p.2
  let B := resonantToInterior w R h C D x y p.2
  have he : pairDiagonal w R h C D x y p.1 p.2-E₀ = ((A*G p*B : Matrix _ _ ℂ) 0 0).re := by
    simp [pairDiagonal,effectiveResonantBlock,resonantBlock,resonantHarmonic,harmonicEntry,E₀,A,B,G]
  rw [he]
  calc
    _ ≤ ‖(A*G p*B : Matrix _ _ ℂ) 0 0‖ := Complex.abs_re_le_norm _
    _ ≤ ‖A*G p*B‖ := entry_norm_le _ _ _
    _ ≤ ‖A‖*‖G p‖*‖B‖ := norm_three_mul _ _ _
    _ ≤ (K*|p.2|)*U*(L*|p.2|) := by
      exact mul_le_mul (mul_le_mul hp.1 hG (norm_nonneg _) (by positivity))
        hp.2 (norm_nonneg _) (by positivity)
    _ = _ := by ring

#print axioms pairDiagonal_uniform_bound

private theorem schurDiagonal_linear_norm {I : Type*} [Fintype I]
    (A : Matrix (Fin 2) I ℂ) (B : Matrix I (Fin 2) ℂ) (G : Matrix I I ℂ) :
    ‖((A*G*B : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re‖ ≤ (‖A‖*‖B‖)*‖G‖ := by
  rw [Real.norm_eq_abs]
  calc
    _ ≤ ‖(A*G*B : Matrix (Fin 2) (Fin 2) ℂ) 0 0‖ := Complex.abs_re_le_norm _
    _ ≤ ‖A*G*B‖ := entry_norm_le _ _ _
    _ ≤ ‖A‖*‖G‖*‖B‖ := norm_three_mul _ _ _
    _ = _ := by ring

private def schurDiagonal_linear {I : Type*} [Fintype I]
    (A : Matrix (Fin 2) I ℂ) (B : Matrix I (Fin 2) ℂ) :
    Matrix I I ℂ →L[ℝ] ℝ :=
  let L : Matrix I I ℂ →ₗ[ℝ] ℝ :=
    { toFun := fun G => ((A*G*B : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re
      map_add' := fun G H => by
        simp only [Matrix.mul_add,Matrix.add_mul,Matrix.add_apply,Complex.add_re]
      map_smul' := fun c G => by
        simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_apply,Complex.smul_re,RingHom.id_apply] }
  L.mkContinuous (‖A‖*‖B‖) (schurDiagonal_linear_norm A B)

/-- The actual diagonal entry of the guarded Schur reduction satisfies
the printed pointwise energy derivative bound `∂ₑ a₀ = O(s²)` throughout
a single rectangle near the free energy. -/
theorem pairDiagonal_energy_derivative_bound (α : ℝ) (hα : Irrational α) (R : ℤ)
    (h : ℕ) (C D x y : ℝ) (hC : C ≠ 0) :
    let w := Real.pi*α
    let E₀ := rowFreeEnergy w R h C 0
    ∃ ρ K : ℝ, 0 < ρ ∧ 0 ≤ K ∧ ∀ s ∈ Metric.ball (0 : ℝ) ρ,
      ∀ E ∈ Metric.ball E₀ ρ,
        let a := fun e => pairDiagonal w R h C D x y e s
        DifferentiableAt ℝ a E ∧ ‖deriv a E‖ ≤ K*|s|^2 := by
  dsimp only
  let w := Real.pi*α
  let E₀ := rowFreeEnergy w R h C 0
  obtain ⟨ρ,U,hρ,hU,hderiv⟩ := guardedDetuning_derivative_near α hα R h C D x y hC
  obtain ⟨K,L,hK,hL,hKL⟩ := schur_endpoint_bounds w R h C D x y
  obtain ⟨r,hr,hrKL⟩ := Metric.eventually_nhds_iff_ball.mp hKL
  refine ⟨min ρ r,K*U*L,lt_min hρ hr,by positivity,?_⟩
  intro s hs E he
  obtain ⟨hG,hGnorm⟩ := hderiv s (Metric.ball_subset_ball (min_le_left _ _) hs) E
    (Metric.ball_subset_ball (min_le_left _ _) he)
  obtain ⟨hA,hB⟩ := hrKL s (Metric.ball_subset_ball (min_le_right _ _) hs)
  let A := interiorToResonant w R h C D x y s
  let B := resonantToInterior w R h C D x y s
  let G := fun e => Ring.inverse (interiorDetuning w R h C D x y e s)
  let T := schurDiagonal_linear A B
  let c := ((resonantBlock w R h C D x y s) 0 0).re
  have hx (e : ℝ) : pairDiagonal w R h C D x y e s = c + T (G e) := by
    simp only [pairDiagonal,effectiveResonantBlock,c,Matrix.add_apply,Complex.add_re,
      G,Matrix.nonsing_inv_eq_ringInverse]
    rfl
  have hd : HasDerivAt (fun e => c + T (G e)) (T (deriv G E)) E :=
    (T.hasFDerivAt.comp_hasDerivAt E hG.hasDerivAt).const_add c
  rw [show (fun e => pairDiagonal w R h C D x y e s) = _ from funext hx]
  refine ⟨hd.differentiableAt,?_⟩
  rw [hd.deriv]
  change ‖((A*deriv G E*B : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re‖ ≤ _
  calc
    _ ≤ (‖A‖*‖B‖)*‖deriv G E‖ := schurDiagonal_linear_norm _ _ _
    _ ≤ ((K*|s|)*(L*|s|))*U := by
      apply mul_le_mul _ hGnorm (norm_nonneg _) (by positivity)
      exact mul_le_mul hA hB (norm_nonneg _) (by positivity)
    _ = _ := by ring

#print axioms pairDiagonal_energy_derivative_bound

/-- Use the printed derivative bound to subtract the two tuned equations. -/
theorem pairDiagonal_energy_difference_bound (α : ℝ) (hα : Irrational α) (R : ℤ)
    (h : ℕ) (C D x y : ℝ) (hC : C ≠ 0) :
    let w := Real.pi*α
    let E₀ := rowFreeEnergy w R h C 0
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (E₀,E₀,(0:ℝ)),
      |pairDiagonal w R h C D x y p.1 p.2.2 -
        pairDiagonal w R h C D x y p.2.1 p.2.2| ≤ K*|p.2.2|^2*|p.1-p.2.1| := by
  dsimp only
  let w := Real.pi*α
  let E₀ := rowFreeEnergy w R h C 0
  let base := (E₀,E₀,(0:ℝ))
  obtain ⟨ρ,K,hρ,hK,hderiv⟩ := pairDiagonal_energy_derivative_bound α hα R h C D x y hC
  have hmem (p : ℝ × ℝ × ℝ) (hp : p ∈ Metric.ball base ρ) :
      p.1 ∈ Metric.ball E₀ ρ ∧ p.2.1 ∈ Metric.ball E₀ ρ ∧
        p.2.2 ∈ Metric.ball (0:ℝ) ρ := by
    simpa only [Metric.mem_ball, Prod.dist_eq, max_lt_iff,base] using hp
  refine ⟨K,hK,?_⟩
  filter_upwards [Metric.ball_mem_nhds base hρ] with p hp
  obtain ⟨hp1,hp2,hps⟩ := hmem p hp
  simpa only [Real.norm_eq_abs] using
    (convex_ball E₀ ρ).norm_image_sub_le_of_norm_deriv_le
      (fun E he => (hderiv p.2.2 hps E he).1) (fun E he => (hderiv p.2.2 hps E he).2) hp2 hp1

#print axioms pairDiagonal_energy_difference_bound

open Polynomial

theorem continuousAt_finite_sum {X ι : Type*} [TopologicalSpace X]
    {x : X} {F : ι → X → ℂ} {S : Finset ι}
    (hF : ∀ i ∈ S, ContinuousAt (F i) x) :
    ContinuousAt (fun t => ∑ i ∈ S, F i t) x := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (continuousAt_const : ContinuousAt (fun _ : X => (0:ℂ)) x)
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self _ _)).add
      (ih (fun i hi => hF i (Finset.mem_insert_of_mem hi)))

theorem matrix_entry_continuous {m n : Type*} (i : m) (j : n) :
    Continuous (fun M : Matrix m n ℂ => M i j) :=
  (continuous_apply j).comp (continuous_apply i)

private theorem schurWalkWeight_continuousAt (α : ℝ) (hα : Irrational α) (R : ℤ)
    (h : ℕ) (C D x y : ℝ) (hC : C ≠ 0)
    (i j : Fin 2) (n : ℕ) (a b : HarmonicInterior h) (p : Fin n → HarmonicInterior h) :
    let w := Real.pi*α
    ContinuousAt (fun E => schurWalkWeight w R h C D x y E i j n a b p)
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
  unfold schurWalkWeight
  apply (continuousAt_const.mul (hwalk a b n p)).mul
  simp only [Matrix.mul_apply]
  apply continuousAt_finite_sum
  intro k _
  have hi := (matrix_entry_continuous b k).continuousAt.comp hinv
  exact hi.mul continuousAt_const

private theorem finiteSchur_coeff_continuousAt (α : ℝ) (hα : Irrational α) (R : ℤ)
    (h : ℕ) (C D x y : ℝ) (hC : C ≠ 0) (N k : ℕ) (i j : Fin 2) :
    let w := Real.pi*α
    ContinuousAt (fun E => (finiteSchurPolynomial w R h C D x y E N i j).coeff k)
      (rowFreeEnergy w R h C 0) := by
  dsimp only
  simp only [finiteSchurPolynomial,Matrix.add_apply,coeff_add,Matrix.sum_apply,finsetSum_coeff,
    schurWalkPolynomial_coeff]
  apply continuousAt_const.add
  apply continuousAt_finite_sum
  intro n _
  apply continuousAt_finite_sum
  intro b _
  apply continuousAt_finite_sum
  intro a _
  apply continuousAt_finite_sum
  intro p _
  by_cases he : schurWalkOrder h i j n a b p = k
  · simpa only [he,ite_true] using schurWalkWeight_continuousAt α hα R h C D x y hC i j n a b p
  · simpa only [he,ite_false] using (continuousAt_const : ContinuousAt (fun _ : ℝ => (0:ℂ)) _)

private theorem finiteSchur_uniform_degree (h N : ℕ) (i j : Fin 2) :
    ∃ M : ℕ, ∀ (w : ℝ) (R : ℤ) (C D x y E : ℝ),
      (finiteSchurPolynomial w R h C D x y E N i j).natDegree ≤ M := by
  classical
  let ord (n : ℕ) (q : HarmonicInterior h × HarmonicInterior h × (Fin n → HarmonicInterior h)) :=
    schurWalkOrder h i j n q.1 q.2.1 q.2.2
  let deg (n : ℕ) := Finset.univ.sup (ord n)
  refine ⟨max (resonantHarmonic h i-resonantHarmonic h j).natAbs
    ((Finset.range N).sup deg), ?_⟩
  intro w R C D x y E
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  have hd := (lt_of_le_of_lt (le_max_left _ _) hk).ne
  simp only [finiteSchurPolynomial,Matrix.add_apply,coeff_add,gradedHarmonicMatrix,
    coeff_monomial,ite_eq_right hd,zero_add,Matrix.sum_apply,finsetSum_coeff,schurWalkPolynomial_coeff]
  apply Finset.sum_eq_zero
  intro n hn
  apply Finset.sum_eq_zero
  intro b _
  apply Finset.sum_eq_zero
  intro a _
  apply Finset.sum_eq_zero
  intro p _
  have hw : schurWalkOrder h i j n a b p ≤ deg n :=
    Finset.le_sup (f := ord n) (Finset.mem_univ (a,b,p))
  have hn' : deg n ≤ (Finset.range N).sup deg := Finset.le_sup hn
  simp only [ite_eq_right (hw.trans (hn'.trans (le_max_right _ _)) |>.trans_lt hk).ne]

/-- A polynomial tail with fixed finite degree and continuous
coefficients has a uniform bound after the forced vanishing powers. -/
theorem polynomial_factor_uniform {E₀ : ℝ} {F : ℝ → ℂ[X]} {d r : ℕ} (hr : r < d)
    (hc : ∀ k, ContinuousAt (fun E => (F E).coeff k) E₀)
    (hf : ∀ E, ∃ H : ℂ[X], F E = monomial r ((F E).coeff r) + X^d*H)
    (hb : ∃ M, ∀ E, (F E).natDegree ≤ M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ p : ℝ × ℝ in 𝓝 (E₀,(0:ℝ)),
      ‖(F p.1).eval (p.2 : ℂ) - (p.2 : ℂ)^r*(F p.1).coeff r‖ ≤ K*|p.2|^d := by
  obtain ⟨M,hM⟩ := hb
  let U (p : ℝ × ℝ) := ∑ k ∈ Finset.range (M+1),
    (F p.1).coeff (k+d) * (p.2 : ℂ)^k
  have hu : ContinuousAt U (E₀,0) := by
    apply continuousAt_finite_sum
    intro k _
    have hp : ContinuousAt (Prod.fst : ℝ × ℝ → ℝ) (E₀,(0:ℝ)) := continuous_fst.continuousAt
    have hck := (hc (k+d)).comp hp
    exact hck.mul ((Complex.continuous_ofReal.comp continuous_snd).pow _).continuousAt
  refine ⟨‖U (E₀,0)‖+1, by positivity, ?_⟩
  filter_upwards [norm_eventually_le hu] with p hp
  obtain ⟨H,hH⟩ := hf p.1
  have hcoeff (k : ℕ) : H.coeff k = (F p.1).coeff (k+d) := by
    conv_rhs => rw [hH]
    simp only [coeff_add,coeff_X_pow_mul,coeff_monomial,ite_eq_right (by omega : r ≠ k+d),zero_add]
  have hdeg : H.natDegree ≤ M := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [hcoeff]
    exact natDegree_le_iff_coeff_eq_zero.mp (hM p.1) _ (by omega)
  have hEval : H.eval (p.2 : ℂ) = U p := by
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
    simp only [U,hcoeff]
  have he : (F p.1).eval (p.2 : ℂ) - (p.2 : ℂ)^r*(F p.1).coeff r =
      (p.2 : ℂ)^d * U p := by
    conv_lhs => lhs; rw [hH]
    simp only [eval_add,eval_monomial,eval_mul,eval_pow,eval_X,hEval]
    ring
  rw [he,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,mul_comm]
  exact mul_le_mul_of_nonneg_right hp (by positivity)

/-- The actual off-diagonal scalar (not just its truncated expansion)
has the leading forward-walk coefficient, with two orders to the
next possible term. The estimate is uniform in nearby energies. -/
theorem pairCrossing_uniform_complex_bound (α : ℝ) (hα : Irrational α) (R : ℤ)
    (h : ℕ) (hh : 0 < h) (C D x y : ℝ) (hC : C ≠ 0) :
    let w := Real.pi*α
    let E₀ := rowFreeEnergy w R h C 0
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ p : ℝ × ℝ in 𝓝 (E₀,(0:ℝ)),
      ‖(pairCrossing w R h C D x y p.1 p.2 : ℂ) -
        (p.2 : ℂ)^h*forwardAmplitudeAtEnergy w R h C D x y p.1‖ ≤ K*|p.2|^(h+2) := by
  dsimp only
  let w := Real.pi*α
  let E₀ := rowFreeEnergy w R h C 0
  let N := h+2
  let F (E : ℝ) := finiteSchurPolynomial w R h C D x y E N 1 0
  obtain ⟨K,hK,hpol⟩ := polynomial_factor_uniform (by omega : h < h+2)
    (fun k => finiteSchur_coeff_continuousAt α hα R h C D x y hC N k 1 0)
    (fun E => finiteSchur_offDiagonal_factor w R h C D x y E N)
    (by
      obtain ⟨M,hM⟩ := finiteSchur_uniform_degree h N 1 0
      exact ⟨M,hM w R C D x y⟩)
  obtain ⟨L,hL,htail⟩ := interior_detuning_tail_bound α hα R h C D x y hC N
  obtain ⟨U,V,hU,hV,hUV⟩ := schur_endpoint_bounds w R h C D x y
  have hsmall : ∀ᶠ p : ℝ × ℝ in 𝓝 (E₀,(0:ℝ)), |p.2| ≤ 1 := by
    apply (continuous_abs.comp continuous_snd).continuousAt.eventually (p := fun s : ℝ => s ≤ 1)
    change {s : ℝ | s ≤ 1} ∈ 𝓝 |(0:ℝ)|
    rw [abs_zero]
    refine mem_of_superset (Iio_mem_nhds (by norm_num : (0:ℝ) < 1)) ?_
    intro t ht
    exact (show t < 1 from ht).le
  refine ⟨K+U*L*V,by positivity,?_⟩
  filter_upwards [hpol,htail,hsmall,finiteSchurPolynomial_eval_add_tail α hα R h C D x y hC N,
    interior_detuning_neumann α hα R h C D x y hC,
    (continuous_snd.continuousAt (x := (E₀,(0:ℝ)))).tendsto.eventually hUV]
    with p hP hT hs hE hI hp
  let Q := (interiorDetuning w R h C D x y p.1 0)⁻¹ *
    (interiorHarmonicMatrix w R h C D x y p.2 - interiorHarmonicMatrix w R h C D x y 0)
  let G := (interiorDetuning w R h C D x y p.1 p.2)⁻¹
  let A := interiorToResonant w R h C D x y p.2
  let B := resonantToInterior w R h C D x y p.2
  have ha : ‖A‖ ≤ U := hp.1.trans (mul_le_of_le_one_right hU hs)
  have hb : ‖B‖ ≤ V := hp.2.trans (mul_le_of_le_one_right hV hs)
  have hT' : ‖Q^N*G‖ ≤ L*|p.2|^N := by
    simpa only [Q,G,Matrix.nonsing_inv_eq_ringInverse] using hT
  have hM : ‖(A*(Q^N*G)*B : Matrix _ _ ℂ) 1 0‖ ≤ (U*L*V)*|p.2|^N :=
    calc
      _ ≤ ‖A*(Q^N*G)*B‖ := entry_norm_le _ _ _
      _ ≤ ‖A‖*‖Q^N*G‖*‖B‖ := norm_three_mul _ _ _
      _ ≤ U*(L*|p.2|^N)*V := by gcongr
      _ = _ := by ring
  have hcoeff : (F p.1).coeff h = forwardAmplitudeAtEnergy w R h C D x y p.1 :=
    finiteSchur_leading_eq_forwardWalk w R h hh C D x y p.1 N (by dsimp [N]; omega) hI.1
  rw [← hcoeff]
  have hentry : (pairCrossing w R h C D x y p.1 p.2 : ℂ) =
      (F p.1).eval (p.2 : ℂ) + (A*(Q^N*G)*B : Matrix _ _ ℂ) 1 0 := by
    have he := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 0) hE
    rw [effectiveResonantBlock_eq_coefficients] at he
    change (pairCrossing w R h C D x y p.1 p.2 : ℂ) = _ at he
    simpa only [Matrix.add_apply,Matrix.map_apply,coe_evalRingHom,
      ← Matrix.mul_assoc,F,A,B,Q,G] using he
  rw [hentry,add_sub_right_comm,add_mul]
  exact (norm_add_le _ _).trans (add_le_add hP hM)

#print axioms pairCrossing_uniform_complex_bound

/-- For real energies near resonance, the forward coefficient itself is real.
The imaginary part of the complex error is bounded by two extra powers
of the coupling, whereas the exact effective crossing has zero imaginary part. -/
theorem forwardAmplitudeAtEnergy_im_eq_zero_near (α : ℝ) (hα : Irrational α) (R : ℤ)
    (h : ℕ) (hh : 0 < h) (C D x y : ℝ) (hC : C ≠ 0) :
    let w := Real.pi*α
    let E₀ := rowFreeEnergy w R h C 0
    ∀ᶠ E in 𝓝 E₀, (forwardAmplitudeAtEnergy w R h C D x y E).im = 0 := by
  dsimp only
  let w := Real.pi*α
  let E₀ := rowFreeEnergy w R h C 0
  obtain ⟨K,_,hB⟩ := pairCrossing_uniform_complex_bound α hα R h hh C D x y hC
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff_ball.mp hB
  filter_upwards [Metric.ball_mem_nhds E₀ hr] with E hE
  let z := forwardAmplitudeAtEnergy w R h C D x y E
  change z.im = 0
  apply abs_eq_zero.mp
  apply le_antisymm _ (abs_nonneg _)
  have hlim : Tendsto (fun s : ℝ => K*|s|^2) (𝓝[≠] (0:ℝ)) (𝓝 0) := by
    have hc : ContinuousAt (fun s : ℝ => K*|s|^2) 0 := by fun_prop
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  apply ge_of_tendsto hlim
  have hsball : ∀ᶠ s in 𝓝[≠] (0:ℝ), s ∈ Metric.ball 0 r :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hr)
  filter_upwards [hsball,eventually_mem_nhdsWithin] with s hs hs0
  have hs' : s ≠ 0 := hs0
  have hpair : (E,s) ∈ Metric.ball (E₀,(0:ℝ)) r := by
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
    exact ⟨hE,hs⟩
  have hb := hball (E,s) hpair
  change ‖(pairCrossing w R h C D x y E s : ℂ) - (s : ℂ)^h*z‖ ≤ K*|s|^(h+2) at hb
  have hi := (Complex.abs_im_le_norm
    ((pairCrossing w R h C D x y E s : ℂ) - (s : ℂ)^h*z)).trans hb
  simp only [← Complex.ofReal_pow,Complex.sub_im,Complex.ofReal_im,Complex.mul_im,
    Complex.ofReal_re,zero_mul,add_zero,zero_sub,abs_neg,abs_mul,abs_pow] at hi
  have hspos : 0 < |s|^h := pow_pos (abs_pos.mpr hs') _
  apply le_of_mul_le_mul_left _ hspos
  simpa only [pow_add,mul_left_comm K] using hi

#print axioms forwardAmplitudeAtEnergy_im_eq_zero_near

/-- Real projection of the full complex Schur estimate. -/
theorem pairCrossing_uniform_bound (α : ℝ) (hα : Irrational α) (R : ℤ)
    (h : ℕ) (hh : 0 < h) (C D x y : ℝ) (hC : C ≠ 0) :
    let w := Real.pi*α
    let E₀ := rowFreeEnergy w R h C 0
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ p : ℝ × ℝ in 𝓝 (E₀,(0:ℝ)),
      |pairCrossing w R h C D x y p.1 p.2 -
        p.2^h*(forwardAmplitudeAtEnergy w R h C D x y p.1).re| ≤ K*|p.2|^(h+2) := by
  obtain ⟨K,hK,hb⟩ := pairCrossing_uniform_complex_bound α hα R h hh C D x y hC
  refine ⟨K,hK,?_⟩
  filter_upwards [hb] with p hp
  have he := (Complex.abs_re_le_norm
    ((pairCrossing (Real.pi*α) R h C D x y p.1 p.2 : ℂ) -
      (p.2 : ℂ)^h*forwardAmplitudeAtEnergy (Real.pi*α) R h C D x y p.1)).trans hp
  simpa only [← Complex.ofReal_pow,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero] using he

#print axioms pairCrossing_uniform_bound

theorem abs_eventually_le_one : ∀ᶠ s : ℝ in 𝓝 0, |s| ≤ 1 := by
  apply continuous_abs.continuousAt.eventually (p := fun x : ℝ => x ≤ 1)
  rw [abs_zero]
  exact mem_of_superset (Iio_mem_nhds (by norm_num : (0:ℝ) < 1))
    (fun t ht => (show t < 1 from ht).le)

theorem abs_pow_order {s : ℝ} (hs : |s| ≤ 1) {n m : ℕ} (hn : m ≤ n) :
    |s|^n ≤ |s|^m := pow_le_pow_of_le_one (abs_nonneg _) hs hn

/-- Along either implicit energy, the variation in the forward coefficient
only contributes at order h+2. The h=1 path has no energy denominator. -/
theorem pairCrossing_on_tuned_energy (α : ℝ) (hα : Irrational α) (R : ℤ)
    (h : ℕ) (hh : 0 < h) (C D x y σ : ℝ) (hC : C ≠ 0) (e : ℝ → ℝ)
    (he : e 0 = rowFreeEnergy (Real.pi*α) R h C 0) (hc : ContinuousAt e 0)
    (ht : ∀ᶠ s in 𝓝 (0:ℝ), standingWaveEquation (Real.pi*α) R h C D x y σ (s,e s) = 0) :
    let w := Real.pi*α
    let A := (forwardAmplitudeAtEnergy w R h C D x y (e 0)).re
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ s in 𝓝 (0:ℝ),
      |pairCrossing w R h C D x y (e s) s - A*s^h| ≤ K*|s|^(h+2) := by
  dsimp only
  let w := Real.pi*α
  let E₀ := rowFreeEnergy w R h C 0
  let A := forwardAmplitudeAtEnergy w R h C D x y
  let a (s : ℝ) := pairDiagonal w R h C D x y (e s) s
  let b (s : ℝ) := pairCrossing w R h C D x y (e s) s
  have hcomp : Tendsto (fun s : ℝ => (e s,s)) (𝓝 0) (𝓝 (E₀,(0:ℝ))) := by
    have he' : e 0 = E₀ := he
    rw [← he']
    exact hc.prodMk continuousAt_id
  obtain ⟨K,hK,hb⟩ := pairCrossing_uniform_bound α hα R h hh C D x y hC
  have hb' : ∀ᶠ s in 𝓝 (0:ℝ), |b s-(A (e s)).re*s^h| ≤ K*|s|^(h+2) := by
    filter_upwards [hcomp.eventually hb] with s hs
    change |b s - s^h*(A (e s)).re| ≤ _ at hs
    rw [mul_comm (s^h)] at hs
    exact hs
  by_cases hOne : h = 1
  · refine ⟨K,hK,?_⟩
    filter_upwards [hb'] with s hs
    simpa only [A,b,hOne,forwardAmplitudeAtEnergy,Reflection.forwardWalkWeight] using hs
  have htwo : 2 ≤ h := by omega
  obtain ⟨L,hL,ha⟩ := pairDiagonal_uniform_bound α hα R h C D x y hC
  have hAcont : ContinuousAt (fun s => A (e s)) 0 := by
    have ha' : ContinuousAt A (e 0) := by
      rw [he]
      exact (forwardAmplitudeAtEnergy_analytic α hα R h C D x y hC).continuousAt
    exact ha'.comp hc
  let V := ‖A (e 0)‖+1
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have henergy : ∀ᶠ s in 𝓝 (0:ℝ), |e s-E₀| ≤ (L+|σ| *(V+K))*|s|^2 := by
    filter_upwards [ht, hcomp.eventually ha,hb',norm_eventually_le hAcont,abs_eventually_le_one]
      with s hEq ha' hb'' hA hs
    have hr : |(A (e s)).re| ≤ V := (Complex.abs_re_le_norm _).trans hA
    have hB : |b s| ≤ (V+K)*|s|^2 := by
      calc
        _ ≤ |b s-(A (e s)).re*s^h|+|(A (e s)).re*s^h| := by
          simpa only [sub_add_cancel] using abs_add_le (b s-(A (e s)).re*s^h) ((A (e s)).re*s^h)
        _ ≤ K*|s|^(h+2)+V*|s|^h := by rw [abs_mul,abs_pow]; gcongr
        _ ≤ K*|s|^2+V*|s|^2 :=
          add_le_add (mul_le_mul_of_nonneg_left (abs_pow_order hs (by omega)) hK)
            (mul_le_mul_of_nonneg_left (abs_pow_order hs htwo) hV)
        _ = _ := by ring
    have heq : e s - E₀ = (a s-E₀)+σ*b s := by
      change e s - a s - σ*b s = 0 at hEq
      linarith only [hEq]
    rw [heq]
    calc
      _ ≤ |a s-E₀|+|σ*b s| := abs_add_le _ _
      _ ≤ L*|s|^2+|σ| *((V+K)*|s|^2) := by rw [abs_mul]; gcongr
      _ = _ := by ring
  obtain ⟨M,hM,hm⟩ := isBigO_iff'.mp (forwardAmplitude_energy_bigO α hα R h C D x y hC)
  have hm' : ∀ᶠ s in 𝓝 (0:ℝ), ‖A (e s)-A E₀‖ ≤ M*‖e s-E₀‖ := by
    have he' : e 0 = E₀ := he
    have hce : Tendsto e (𝓝 0) (𝓝 E₀) := he' ▸ hc.tendsto
    exact hce.eventually hm
  refine ⟨K+M*(L+|σ| *(V+K)),by positivity,?_⟩
  filter_upwards [hb',hm',henergy] with s hs hsM hsE
  have hdelta : |(A (e s)).re-(A E₀).re| ≤ (M*(L+|σ| *(V+K)))*|s|^2 := by
    rw [← Complex.sub_re]
    apply (Complex.abs_re_le_norm _).trans
    rw [Real.norm_eq_abs] at hsM
    exact hsM.trans ((mul_le_mul_of_nonneg_left hsE hM.le).trans_eq (by ring))
  change |b s-(A (e 0)).re*s^h| ≤ _
  rw [show e 0 = E₀ from he,show b s-(A E₀).re*s^h =
    (b s-(A (e s)).re*s^h)+((A (e s)).re-(A E₀).re)*s^h by ring]
  calc
    _ ≤ |b s-(A (e s)).re*s^h|+|((A (e s)).re-(A E₀).re)*s^h| := abs_add_le _ _
    _ ≤ K*|s|^(h+2)+((M*(L+|σ| *(V+K)))*|s|^2)*|s|^h := by rw [abs_mul,abs_pow]; gcongr
    _ = _ := by rw [pow_add]; ring

/-- The manuscript's signed splitting, for the actual even and odd
analytic roots of the guarded Schur pair, before any infinite-row
cutoff or spectral inference. -/
theorem standingWave_tuned_split (α : ℝ) (hα : Irrational α) (R : ℤ)
    (h : ℕ) (hh : 0 < h) (C D x y : ℝ) (hC : C ≠ 0) :
    let w := Real.pi*α
    let E₀ := rowFreeEnergy w R h C 0
    let A := (forwardAmplitudeAtEnergy w R h C D x y E₀).re
    ∃ Ef Eg : ℝ → ℝ, Ef 0 = E₀ ∧ Eg 0 = E₀ ∧
      AnalyticAt ℝ Ef 0 ∧ AnalyticAt ℝ Eg 0 ∧
      (∀ᶠ s in 𝓝 (0:ℝ), standingWaveEquation w R h C D x y 1 (s,Ef s) = 0 ∧
        standingWaveEquation w R h C D x y (-1) (s,Eg s) = 0) ∧
      (fun s => (Ef s-Eg s)-2*A*s^h) =O[𝓝 0] (fun s => s^(h+2)) := by
  dsimp only
  let w := Real.pi*α
  let E₀ := rowFreeEnergy w R h C 0
  let A := (forwardAmplitudeAtEnergy w R h C D x y E₀).re
  obtain ⟨Ef,hf₀,hfAn,hfEq,_⟩ := standingWave_tuned_energy α hα R h hh C D x y 1 hC
  obtain ⟨Eg,hg₀,hgAn,hgEq,_⟩ := standingWave_tuned_energy α hα R h hh C D x y (-1) hC
  obtain ⟨K,hK,hdiag⟩ := pairDiagonal_energy_difference_bound α hα R h C D x y hC
  obtain ⟨F,hF,hfB⟩ := pairCrossing_on_tuned_energy α hα R h hh C D x y 1 hC Ef
    hf₀ hfAn.continuousAt hfEq
  obtain ⟨G,hG,hgB⟩ := pairCrossing_on_tuned_energy α hα R h hh C D x y (-1) hC Eg
    hg₀ hgAn.continuousAt hgEq
  let B := max F G
  have hB : 0 ≤ B := hF.trans (le_max_left _ _)
  have hcomp : Tendsto (fun s : ℝ => (Ef s,Eg s,s)) (𝓝 0) (𝓝 (E₀,E₀,(0:ℝ))) := by
    rw [← show Ef 0 = E₀ from hf₀]
    have ht := hfAn.continuousAt.prodMk (hgAn.continuousAt.prodMk continuousAt_id)
    have ht₀ : Eg 0 = Ef 0 := hg₀.trans hf₀.symm
    change Tendsto (fun s : ℝ => (Ef s,Eg s,s)) (𝓝 0) (𝓝 (Ef 0,Eg 0,(0:ℝ))) at ht
    simpa only [ht₀] using ht
  have hsmall : ∀ᶠ s : ℝ in 𝓝 0, K*|s|^2 ≤ 1/2 := by
    have hc : ContinuousAt (fun s : ℝ => K*|s|^2) 0 := by fun_prop
    apply hc.eventually (p := fun t : ℝ => t ≤ 1/2)
    change {t : ℝ | t ≤ 1/2} ∈ 𝓝 (K*|(0:ℝ)|^2)
    simp only [abs_zero,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero]
    exact mem_of_superset (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/2))
      (fun t ht => (show t < 1/2 from ht).le)
  refine ⟨Ef,Eg,hf₀,hg₀,hfAn,hgAn,hfEq.and hgEq,?_⟩
  apply isBigO_iff.mpr
  refine ⟨2*K*(2*|A|+2*B)+2*B,?_⟩
  filter_upwards [hfEq,hgEq,hfB,hgB,hcomp.eventually hdiag,abs_eventually_le_one,hsmall]
    with s hf hg hfb hgb hd hs hs'
  let af := pairDiagonal w R h C D x y (Ef s) s
  let ag := pairDiagonal w R h C D x y (Eg s) s
  let bf := pairCrossing w R h C D x y (Ef s) s
  let bg := pairCrossing w R h C D x y (Eg s) s
  have hef : Ef s = af+bf := by
    change Ef s - af - 1*bf = 0 at hf
    linarith only [hf]
  have heg : Eg s = ag-bg := by
    change Eg s - ag - (-1)*bg = 0 at hg
    linarith only [hg]
  have hbf : |bf-A*s^h| ≤ B*|s|^(h+2) := by
    rw [hf₀] at hfb
    exact hfb.trans (mul_le_mul_of_nonneg_right (le_max_left F G) (by positivity))
  have hbg : |bg-A*s^h| ≤ B*|s|^(h+2) := by
    rw [hg₀] at hgb
    exact hgb.trans (mul_le_mul_of_nonneg_right (le_max_right F G) (by positivity))
  simpa only [Real.norm_eq_abs,abs_pow] using
    standingWave_signed_split_estimate s A (Ef s) (Eg s) af ag bf bg K B h
      hs hK hB hs' hef heg hd hbf hbg

#print axioms standingWave_tuned_split

/-- The real coefficient used in the tuned splitting is the same
signed determinant quotient verified for the harmonic block. -/
theorem tuned_forwardAmplitude_formula (α : ℝ) (hα : Irrational α) (R : ℤ)
    (h : ℕ) (hh : 0 < h) (C D x y : ℝ) (hC : C ≠ 0) :
    let w := Real.pi*α
    let E₀ := rowFreeEnergy w R h C 0
    forwardAmplitudeAtEnergy w R h C D x y E₀ =
      (((y+(-1 : ℝ)^R*x)^(h%2) *
        ∏ j ∈ Finset.range (h/2), Reflection.restoredMark x y (C*D)
          (Reflection.midpointAngle w R h j)) /
        (∏ j ∈ Finset.range (h-1), (E₀-rowFreeEnergy w R h C ((j : ℤ)+1))) : ℝ) := by
  dsimp only
  let w := Real.pi*α
  let E₀ := rowFreeEnergy w R h C 0
  have hc := finiteSchur_leading_at_resonance_formula α hα R h hh C D x y hC h (by omega)
  have hl := finiteSchur_leading_eq_forwardWalk w R h hh C D x y E₀ h (by omega)
    (interiorDetuning_isUnit_at_resonance α hα R h C D x y hC)
  change (finiteSchurPolynomial w R h C D x y E₀ h 1 0).coeff h =
    forwardAmplitudeAtEnergy w R h C D x y E₀ at hl
  rw [← hl,hc]
  push_cast
  simp only [harmonicDetuning]

#print axioms tuned_forwardAmplitude_formula

end ExtendedHarper
