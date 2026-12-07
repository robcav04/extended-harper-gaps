import ExtendedHarper.WeakGapCommonWaves
import ExtendedHarper.ResponseSpliceError
import ExtendedHarper.ResponseGapResolvent
import ExtendedHarper.StandingWaveMidpointAsymptotic
import ExtendedHarper.WeakGapAngleChart
import ExtendedHarper.ResponseUniformGrowth
import ExtendedHarper.TransferTrial
import ExtendedHarper.WeakGapEdgeScale
import ExtendedHarper.WeakGapFilling

/-! A spectral margin from a decaying wave, for the exclusion and the central sign of
Proposition 3.3. -/
noncomputable section
namespace ExtendedHarper
open MeasureTheory Filter Topology Set
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate
local notation "𝕋" => AddCircle PhasePeriod
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℂ
set_option maxHeartbeats 1500000

theorem waveMargin_beta_lower (α C D x s φ : ℝ) (u v : ℂ)
    (hC : 0 < C) (hD : |D| ≤ C) (hx : |x| ≤ C+D)
    (hs : 0 ≤ s) (hs₁ : s ≤ 1/2) (hxu : u+v = (x : ℂ)) (hpu : u*v = ((C*D : ℝ) : ℂ))
    (j : ℤ) :
    C/4 ≤ ‖bondAt α C s φ u v j‖ := by
  rw [← reflectedCircleBond_orbit]
  have ha : |s| < 1 := by rw [abs_of_nonneg hs]; linarith
  have hh := reflectedCircleBond_norm_lower α C D x s hC hD hx ha hxu hpu
    ((φ : 𝕋)+j • longitudinalRotation α 1)
  rw [abs_of_nonneg hs] at hh
  refine le_trans ?_ hh
  have hs' : (1/2 : ℝ) ≤ 1-s := by linarith
  have hk := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hs' 2) hC.le
  linarith

theorem waveMargin_sqrt_bounds {a X : ℝ} (ha : 0 ≤ a) (ha₁ : a < 1) (hX : |X| ≤ a) :
    let Y := Real.sqrt (1-X^2)
    0 < Real.sqrt (1-a^2) ∧ Real.sqrt (1-a^2) ≤ Y ∧ Y ≤ 1 ∧
      (X : ℂ)^2+(Y : ℂ)^2 = 1 := by
  intro Y
  have hs : X^2 ≤ a^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg X) hX 2
  have hpos : 0 < 1-a^2 := by nlinarith [mul_pos (sub_pos.mpr ha₁) (show 0 < 1+a by linarith)]
  have hY : 0 ≤ 1-X^2 := by linarith
  have hY' : Y^2 = 1-X^2 := Real.sq_sqrt hY
  refine ⟨Real.sqrt_pos.mpr hpos,Real.sqrt_le_sqrt (by linarith),?_,?_⟩
  · exact (Real.sqrt_le_iff.mpr ⟨zero_le_one, by nlinarith⟩)
  · exact_mod_cast (show X^2+Y^2 = 1 by linarith)

private theorem matrix_entry_bound (A : M₂) (K : ℝ) (hK : 0 ≤ K)
    (h : ∀ i j, ‖A i j‖ ≤ K) : ‖A‖ ≤ 8*K := by
  apply (matrix_norm_le_four_transferHilbert A).trans
  have ht : ‖transferHilbert A‖ ≤ 2*K := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [EuclideanSpace.norm_sq_eq]
    calc
      _ ≤ ∑ _ : Fin 2 × Fin 2, K^2 := Finset.sum_le_sum fun p _ =>
        pow_le_pow_left₀ (norm_nonneg _) (h p.1 p.2) 2
      _ = _ := by simp [Finset.sum_const,nsmul_eq_mul]; ring
  linarith

private theorem decay_clearance (b : ℝ) (hb : 0 ≤ b) (hb₁ : b ≤ 1) :
    b/2 ≤ |1-Real.exp b| ∧ b/2 ≤ |1-Real.exp (-b)| := by
  have h₁ : 1 ≤ Real.exp b := by linarith [Real.add_one_le_exp b]
  have h₂ : Real.exp (-b) ≤ 1 := by simpa using Real.exp_le_one_iff.mpr (neg_nonpos.mpr hb)
  have h₃ : Real.exp (-b) ≤ (1+b)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp b])
  constructor
  · rw [abs_of_nonpos (sub_nonpos.mpr h₁)]
    linarith [Real.add_one_le_exp b]
  · rw [abs_of_nonneg (sub_nonneg.mpr h₂)]
    have hmid : b/2 ≤ 1-(1+b)⁻¹ := by
      have hEq : 1-(1+b)⁻¹ = b/(1+b) := by field_simp [show 1+b ≠ 0 by positivity] <;> ring
      rw [hEq,le_div_iff₀ (by positivity : 0 < 1+b)]
      nlinarith [mul_nonneg hb (sub_nonneg.mpr hb₁)]
    linarith

/-- The exact free profile of the right-decaying carrier after normalizing
its leading displacement at the mirror to one. -/
theorem centre_carrier_normalized (k ε : ℝ) (j : ℤ) (hε : ε^2 = 1) :
    responseCarrier k 1 ((ε : ℂ)*Complex.I) j / (1+(ε : ℂ)*Complex.I) =
      ((Real.cos ((j : ℝ)*k)+ε*Real.sin ((j : ℝ)*k) : ℝ) : ℂ) := by
  have hεc : (ε : ℂ)^2 = 1 := by exact_mod_cast hε
  have hh : 1+(ε : ℂ)*Complex.I ≠ 0 := by
    intro h
    have he := congrArg Complex.re h
    simp at he
  apply (div_eq_iff hh).2
  unfold responseCarrier
  rw [neg_mul,← Reflection.phase_inv]
  simp only [Complex.ofReal_add,Complex.ofReal_mul]
  let z := (j : ℝ)*k
  change Reflection.phase z + 1*((ε : ℂ)*Complex.I)*(Reflection.phase z)⁻¹ =
    ((Real.cos z : ℂ)+(ε : ℂ)*(Real.sin z : ℂ))*(1+(ε : ℂ)*Complex.I)
  have hsum := Reflection.phase_add_inverse z
  have hdiff := Reflection.phase_sub_inverse z
  linear_combination ((1+(ε : ℂ)*Complex.I)/2)*hsum +
    ((1-(ε : ℂ)*Complex.I)/2)*hdiff -
    ((ε : ℂ)*(Real.sin z : ℂ))*Complex.I_sq -
    ((Real.sin z : ℂ)*Complex.I)*hεc

/-- The free determinant of the centre-normalised wave and its linear reverse, in
right-then-left column order. -/
theorem centre_mirror_free_det (k ε : ℝ) (j : ℤ) :
    let a := fun i : ℤ => ((Real.cos ((i : ℝ)*k)+ε*Real.sin ((i : ℝ)*k) : ℝ) : ℂ)
    (!![a j,a (-j);a (j-1),a (-(j-1))] : Matrix (Fin 2) (Fin 2) ℂ).det =
      ((2*ε*Real.sin k : ℝ) : ℂ) := by
  dsimp only
  simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Int.cast_neg, neg_mul, Real.cos_neg, Real.sin_neg, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_neg, Complex.ofReal_ofNat]
  have h := Real.sin_sub ((j : ℝ)*k) (((j-1 : ℤ) : ℝ)*k)
  rw [show (j : ℝ)*k-(((j-1 : ℤ) : ℝ)*k) = k by push_cast; ring] at h
  have hc := congrArg (fun r : ℝ => (r : ℂ)) h
  simp only [Complex.ofReal_sub, Complex.ofReal_mul] at hc
  linear_combination -(2*(ε : ℂ))*hc

/-- The phase-zero physical row's pointwise force commutes with
linear reflection, including on sequences not in `ℓ²`. -/
theorem physical_mirror_waveDefect (α : ℝ) (t : Hoppings) (E : ℂ)
    (U : ℤ → ℂ) (j : ℤ) :
    waveDefect (diagonalBond α t 0) (fun i => (eastwardSiteEnergy α t 0 i : ℂ))
        E (fun i => U (-i)) j =
      waveDefect (diagonalBond α t 0)
        (fun i => (eastwardSiteEnergy α t 0 i : ℂ)) E U (-j) := by
  have hb := diagonalBond_reflect α t (j-1)
  rw [show -(j-1)-1 = -j by ring] at hb
  simp only [waveDefect]
  rw [diagonalOnsite_reflect, diagonalBond_reflect, hb]
  simp only [starRingEnd_apply, star_star]
  rw [show -(j-1) = -j+1 by ring, show -(j+1) = -j-1 by ring]
  ring

/-- The splice at the physical mirror has the printed central force.
The reusable splice multiplies by the common central amplitude; for a
unit-normalized source this is exactly the printed unscaled force. -/
theorem physical_mirror_source_force (α : ℝ) (t : Hoppings) (E : ℂ) (U : ℤ → ℂ) :
    let V := fun i => (eastwardSiteEnergy α t 0 i : ℂ)
    let β := diagonalBond α t 0
    waveDefect β V E (splicedWave (fun i => U (-i)) U) 0 =
      U 0 * ((E-V 0)*U 0 - 2*β 0*U 1) := by
  dsimp only
  have hb := diagonalBond_reflect α t 0
  simp only [neg_zero, zero_sub] at hb
  simp only [waveDefect, splicedWave]
  norm_num only [zero_sub, zero_add, neg_neg, le_refl, ite_true, ite_false, show ¬(1 : ℤ) ≤ 0 by omega,
    show (-1 : ℤ) ≤ 0 by omega]
  rw [hb]
  simp only [starRingEnd_apply, star_star]
  ring

/-- The near-identity multiplier bound needed after restoring the local
physical phase and dividing each column by its own envelope. -/
private theorem phase_entry_error (x x₀ w : ℂ) (P Z M : ℝ)
    (hP : 0 ≤ P) (hw : ‖w-1‖ ≤ Z) (hx : ‖x-x₀‖ ≤ P) (h₀ : ‖x₀‖ ≤ M) :
    ‖w*x-x₀‖ ≤ P+Z*(M+P) := by
  have hx' : ‖x‖ ≤ M+P := by
    calc
      _ = ‖x₀+(x-x₀)‖ := by congr 1; ring
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add h₀ hx)
  calc
    _ = ‖(x-x₀)+(w-1)*x‖ := by congr 1; ring
    _ ≤ _ := norm_add_le _ _
    _ ≤ _ := by
      rw [norm_mul]
      exact add_le_add hx (mul_le_mul hw hx' (norm_nonneg _) ((norm_nonneg _).trans hw))

/-- The physical wave and its reflection give a bounded basis.
The unit phase is allowed to vary with the site, since only adjacent
phase ratios occur in the determinant estimate. -/
theorem centre_mirror_inverse (U χ : ℤ → ℂ) (k ε : ℝ)
    (a : ℂ) (η ζ D : ℝ) (hη : 0 ≤ η) (hζ : 0 ≤ ζ) (hD : 0 < D)
    (hLead : D ≤ ‖((2*ε*Real.sin k : ℝ) : ℂ)‖)
    (hχ : ∀ i, ‖χ i‖ = 1)
    (ha : ∀ i, ‖a⁻¹*(χ (i-1)/χ i)-1‖ ≤ ζ)
    (hb : ∀ i, ‖a*(χ (i+1)/χ i)-1‖ ≤ ζ)
    (hU : ∀ i, ‖U i/χ i-((Real.cos ((i : ℝ)*k)+ε*Real.sin ((i : ℝ)*k) : ℝ) : ℂ)‖ ≤ η)
    (hsmall : let M := 1+|ε|; let e := η+ζ*(M+η); 2*e*(2*M+e) ≤ D/2)
    (j : ℤ) :
    let M := 1+|ε|
    let e := η+ζ*(M+η)
    let P : Matrix (Fin 2) (Fin 2) ℂ := !![U j,U (-j);a⁻¹*U (j-1),a*U (-(j-1))]
    ∃ Q : Matrix (Fin 2) (Fin 2) ℂ, P*Q=1 ∧ Q*P=1 ∧
      ‖P‖ ≤ 8*(M+e) ∧ ‖Q‖ ≤ 16*(M+e)/D := by
  intro M e P
  let A (i : ℤ) : ℂ := ((Real.cos ((i : ℝ)*k)+ε*Real.sin ((i : ℝ)*k) : ℝ) : ℂ)
  let B : Matrix (Fin 2) (Fin 2) ℂ :=
    !![A j*χ j,A (-j)*χ (-j);A (j-1)*χ j,A (-(j-1))*χ (-j)]
  have hA (i : ℤ) : ‖A i‖ ≤ M := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact add_le_add (Real.abs_cos_le_one _)
      ((mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)).trans_eq (mul_one _))
  have hB (i l : Fin 2) : ‖B i l‖ ≤ M := by
    fin_cases i <;> fin_cases l <;> simp [B, norm_mul, hχ, hA]
  have hdet : B.det =
      (!![A j,A (-j);A (j-1),A (-(j-1))] : Matrix (Fin 2) (Fin 2) ℂ).det *
        χ j * χ (-j) := by
    simp [B, Matrix.det_fin_two]
    ring
  have hBd : D ≤ ‖B.det‖ := by
    rw [hdet, norm_mul, norm_mul, hχ, hχ, mul_one, mul_one]
    rw [show (!![A j,A (-j);A (j-1),A (-(j-1))] : Matrix (Fin 2) (Fin 2) ℂ).det = _ from centre_mirror_free_det k ε j]
    exact hLead
  have hχ₀ (i) : χ i ≠ 0 := norm_ne_zero_iff.mp (by rw [hχ]; exact one_ne_zero)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have heη : η ≤ e := le_add_of_nonneg_right (mul_nonneg hζ (add_nonneg hM hη))
  have htop (i : ℤ) : ‖U i-A i*χ i‖ ≤ e := by
    have h := hU i
    change ‖U i/χ i-A i‖ ≤ η at h
    have heq : U i-A i*χ i = (U i/χ i-A i)*χ i := by
      rw [sub_mul, div_mul_cancel₀ _ (hχ₀ i)]
    rw [heq,norm_mul,hχ,mul_one]
    exact h.trans heη
  have hbot (i o : ℤ) (m : ℂ) (hm : ‖m*(χ o/χ i)-1‖ ≤ ζ) :
      ‖m*U o-A o*χ i‖ ≤ e := by
    have heq : m*U o-A o*χ i = ((m*(χ o/χ i))*(U o/χ o)-A o)*χ i := by
      field_simp [hχ₀] <;> ring
    rw [heq,norm_mul,hχ,mul_one]
    exact phase_entry_error _ _ _ _ _ _ hη hm (hU o) (hA o)
  apply responseBasis_uniform_inverse P B (hη.trans heη) hD hBd hB _ hsmall
  intro i l
  fin_cases i <;> fin_cases l
  · exact htop j
  · exact htop (-j)
  · exact hbot j (j-1) a⁻¹ (ha j)
  · exact hbot (-j) (-(j-1)) a (by rw [show -(j-1) = -j+1 by ring]; exact hb (-j))

/-- Source-fixed gauge that transports the reflected-band row back to
the physical row without requiring square summability. -/
private def trialGauge (β sharp : ℤ → ℂ) (j : ℤ) : ℂ :=
  bondGauge sharp j / bondGauge β j

private theorem trialGauge_norm (β sharp : ℤ → ℂ) (j : ℤ) :
    ‖trialGauge β sharp j‖ = 1 := by
  simp [trialGauge,norm_div,bondGauge_norm]

private theorem trialGauge_zero (β sharp : ℤ → ℂ) :
    trialGauge β sharp 0 = 1 := by
  simp [trialGauge,bondGauge_zero]

private theorem trialGauge_hops (β sharp : ℤ → ℂ)
    (hn : ∀ i, ‖β i‖ = ‖sharp i‖) (j : ℤ) :
    β j*trialGauge β sharp (j+1) = trialGauge β sharp j*sharp j ∧
      conj (β (j-1))*trialGauge β sharp (j-1) =
        trialGauge β sharp j*conj (sharp (j-1)) := by
  have h₀ (i : ℤ) : bondGauge β i ≠ 0 := norm_ne_zero_iff.mp (by rw [bondGauge_norm]; exact one_ne_zero)
  constructor
  · unfold trialGauge
    rw [← mul_div_assoc,div_mul_eq_mul_div,div_eq_div_iff (h₀ _) (h₀ _)]
    calc
      _ = (bondGauge β j*β j)*bondGauge sharp (j+1) := by ring
      _ = (‖sharp j‖ : ℂ)*bondGauge β (j+1)*bondGauge sharp (j+1) := by
        rw [bondGauge_forward, hn]
      _ = _ := by
        linear_combination -(bondGauge β (j+1))*(bondGauge_forward sharp j)
  · unfold trialGauge
    rw [← mul_div_assoc,div_mul_eq_mul_div,div_eq_div_iff (h₀ _) (h₀ _)]
    calc
      _ = (bondGauge β j*conj (β (j-1)))*bondGauge sharp (j-1) := by ring
      _ = (‖sharp (j-1)‖ : ℂ)*bondGauge β (j-1)*bondGauge sharp (j-1) := by
        rw [bondGauge_backward, hn]
      _ = _ := by
        linear_combination -(bondGauge β (j-1))*(bondGauge_backward sharp j)

private theorem trialGauge_step_bound (β sharp : ℤ → ℂ)
    (b δ : ℝ) (hb : 0 < b) (hβ : ∀ i, b ≤ ‖β i‖)
    (hn : ∀ i, ‖β i‖ = ‖sharp i‖)
    (hδ : ∀ i, ‖sharp i-β i‖ ≤ δ) (j : ℤ) :
    ‖trialGauge β sharp (j+1)/trialGauge β sharp j-1‖ ≤ δ/b := by
  have hβ₀ := norm_pos_iff.mp (hb.trans_le (hβ j))
  have hq₀ : trialGauge β sharp j ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [trialGauge_norm]; exact one_ne_zero)
  have hEq : trialGauge β sharp (j+1)/trialGauge β sharp j-1 =
      (sharp j-β j)/β j := by
    field_simp [hβ₀,hq₀]
    linear_combination (trialGauge_hops β sharp hn j).1
  rw [hEq,norm_div]
  exact (div_le_div_of_nonneg_right (hδ j) (norm_nonneg _)).trans
    (div_le_div_of_nonneg_left ((norm_nonneg _).trans (hδ j)) hb (hβ j))

/-- Multiplication by a unit-site phase followed by rephasing of the
constant real momentum transports the divided force exactly. -/
private theorem trialGauge_transport (β sharp V : ℤ → ℂ) (E a p : ℂ)
    (W : ℤ → ℂ) (ha : a ≠ 0) (hp : p ≠ 0)
    (hn : ∀ i, ‖β i‖ = ‖sharp i‖) (j : ℤ) :
    let χ := fun i : ℤ => trialGauge β sharp i * p^i
    let d := a*p
    let U := fun i : ℤ => χ i*W i
    (E-V j)*U j - conj (β (j-1))*(a⁻¹*U (j-1)) - β j*a*U (j+1) =
      χ j*((E-V j)*W j - conj (sharp (j-1))*(d⁻¹*W (j-1)) -
        sharp j*d*W (j+1)) := by
  dsimp only
  rw [zpow_sub₀ hp,zpow_add₀ hp,zpow_one,mul_inv_rev,div_eq_mul_inv]
  have hf := (trialGauge_hops β sharp hn j).1
  have hb := (trialGauge_hops β sharp hn j).2
  linear_combination
    -(a*p^j*p*W (j+1))*hf -
    (a⁻¹*(p^j*p⁻¹)*W (j-1))*hb

/-- Source fix, physical gauge, and exact centre mixture for the one
right-decaying wave. The partner is not constructed by a second
harmonic lift: it will be obtained by linear reflection. -/
theorem centre_right_wave_lift (α : ℝ) (t : Hoppings) (sharp : ℤ → ℂ)
    (E τ μ v γ k ε P F : ℝ) (W : ℤ → ℂ) (hε : ε^2 = 1)
    (hμ : 0 < μ) (hv : 0 < v) (hγ : 0 ≤ γ)
    (hdet : (responseLeadingMatrix (μ : ℂ) 0 ((v*γ : ℝ) : ℂ) (ε : ℂ)).det = 0)
    (hmods : ∀ i, ‖diagonalBond α t 0 i‖ = ‖sharp i‖)
    (hProfile : ∀ j,
      ‖W j / complexCarrier (responseOffset τ μ v 1 true) j -
        responseCarrier k 1 (responseRatio 0 1 (ε : ℂ) true) j‖ ≤ P)
    (hForce : ∀ j,
      ‖waveDefect sharp (fun i => (eastwardSiteEnergy α t 0 i : ℂ)) (E : ℂ) W j /
        complexCarrier (responseOffset τ μ v 1 true) j‖ ≤ F) :
    let β := diagonalBond α t 0
    let a : ℂ := (Real.exp (-γ) : ℝ)
    let χ := fun i : ℤ => trialGauge β sharp i * (Reflection.phase τ)^i
    ∃ U : ℤ → ℂ,
      (∀ i, ‖U i/χ i-((Real.cos ((i : ℝ)*k)+ε*Real.sin ((i : ℝ)*k) : ℝ) : ℂ)‖ ≤ P) ∧
      (∀ j, ‖((E : ℂ)-(eastwardSiteEnergy α t 0 j : ℂ))*U j -
        conj (β (j-1))*(a⁻¹*U (j-1)) - β j*a*U (j+1)‖ ≤ F) := by
  intro β a χ
  have hγ' : γ = μ/v := (response_centre_decay_rate μ v γ ε hμ hv hγ hε).mp hdet
  let θ := responseOffset τ μ v 1 true
  let p := Reflection.phase τ
  let n : ℂ := 1+(ε : ℂ)*Complex.I
  have hn : 1 ≤ ‖n‖ := by
    have h := Complex.re_le_norm n
    simpa [n] using h
  have hn₀ : n ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hn)
  have hp₀ : p ≠ 0 := norm_ne_zero_iff.mp (by change ‖Reflection.phase τ‖ ≠ 0; rw [phase_norm]; exact one_ne_zero)
  have ha₀ : a ≠ 0 := by dsimp only [a]; exact_mod_cast (Real.exp_pos _).ne'
  have hχn (i : ℤ) : ‖χ i‖ = 1 := by
    simp [χ,norm_mul,trialGauge_norm,norm_zpow,phase_norm]
  have hχ₀ (i : ℤ) : χ i ≠ 0 := norm_ne_zero_iff.mp (by rw [hχn]; exact one_ne_zero)
  have hOff : θ = (τ : ℂ)+Complex.I*(γ : ℂ) := by
    simp only [θ,responseOffset,hγ',mul_one,Complex.ofReal_div]
    ring
  have hd : complexCarrier θ 1 = a*p := by
    rw [complexCarrier,hOff]
    simp only [Int.cast_one,mul_one]
    rw [show ((τ : ℂ)+Complex.I*(γ : ℂ))*Complex.I =
        ((-γ : ℝ) : ℂ)+(τ : ℂ)*Complex.I by
      push_cast; linear_combination (γ : ℂ)*Complex.I_sq]
    rw [Complex.exp_add]
    simp [a,p,Reflection.phase]
  let A (i : ℤ) := W i / complexCarrier θ i
  let U (i : ℤ) := χ i*(A i/n)
  refine ⟨U,?_,?_⟩
  · intro i
    have hq : U i/χ i = A i/n := by
      change (χ i*(A i/n))/χ i = A i/n
      rw [mul_comm, mul_div_cancel_right₀ _ (hχ₀ i)]
    rw [hq,← centre_carrier_normalized k ε i hε,← sub_div,norm_div]
    have h := hProfile i
    have hr : responseRatio 0 1 (ε : ℂ) true = (ε : ℂ)*Complex.I := by
      simp [responseRatio]
    rw [hr] at h
    exact (div_le_div_of_nonneg_right h (norm_nonneg _)).trans
      (div_le_self ((norm_nonneg _).trans h) hn)
  · intro j
    have h := response_demodulated_stencil sharp (eastwardSiteEnergy α t 0) (E : ℂ) θ W j
    change _ = ((E : ℂ)-(eastwardSiteEnergy α t 0 j : ℂ))*A j -
      conj (sharp (j-1))*((complexCarrier θ 1)⁻¹*A (j-1)) -
      sharp j*complexCarrier θ 1*A (j+1) at h
    rw [hd] at h
    have ht := trialGauge_transport β sharp (fun i => (eastwardSiteEnergy α t 0 i : ℂ))
      (E : ℂ) a p (fun i => A i/n) ha₀ hp₀ hmods j
    change ((E : ℂ)-(eastwardSiteEnergy α t 0 j : ℂ))*U j -
      conj (β (j-1))*(a⁻¹*U (j-1)) - β j*a*U (j+1) =
      χ j*(((E : ℂ)-(eastwardSiteEnergy α t 0 j : ℂ))*(A j/n) -
        conj (sharp (j-1))*((a*p)⁻¹*(A (j-1)/n)) -
        sharp j*(a*p)*(A (j+1)/n)) at ht
    rw [ht, norm_mul, hχn, one_mul]
    have hdivide : ((E : ℂ)-(eastwardSiteEnergy α t 0 j : ℂ))*(A j/n) -
        conj (sharp (j-1))*((a*p)⁻¹*(A (j-1)/n)) - sharp j*(a*p)*(A (j+1)/n) =
        (waveDefect sharp (fun i => (eastwardSiteEnergy α t 0 i : ℂ)) (E : ℂ) W j /
          complexCarrier θ j)/n := by
      rw [h]
      ring
    rw [hdivide,norm_div]
    exact (div_le_div_of_nonneg_right (hForce j) (norm_nonneg _)).trans
      (div_le_self ((norm_nonneg _).trans (hForce j)) hn)

/-- The physical centre test uses a single right-decaying wave and the
linear reflection of that wave. The two divided residuals coincide at
reflected sites, not merely up to an estimate. -/
theorem centre_mirror_spectral_margin (α : ℝ) (t : Hoppings) (E γ : ℝ)
    (U χ : ℤ → ℂ) (k ε σ η ζ D K : ℝ)
    (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (hη : 0 ≤ η) (hζ : 0 ≤ ζ) (hD : 0 < D)
    (hLead : D ≤ ‖((2*ε*Real.sin k : ℝ) : ℂ)‖)
    (hχ : ∀ i, ‖χ i‖ = 1)
    (ha : ∀ i, ‖((Real.exp (-γ) : ℂ))⁻¹*(χ (i-1)/χ i)-1‖ ≤ ζ)
    (hd : ∀ i, ‖((Real.exp (-γ) : ℂ))*(χ (i+1)/χ i)-1‖ ≤ ζ)
    (hU : ∀ i, ‖U i/χ i-((Real.cos ((i : ℝ)*k)+ε*Real.sin ((i : ℝ)*k) : ℝ) : ℂ)‖ ≤ η)
    (hsmall : let M := 1+|ε|; let e := η+ζ*(M+η); 2*e*(2*M+e) ≤ D/2)
    (hK : let M := 1+|ε|; let e := η+ζ*(M+η);
      max 1 (max (8*(M+e)) (16*(M+e)/D)) ≤ K)
    (b : ℝ) (hb : 0 < b) (hβ : ∀ j, b ≤ ‖diagonalBond α t 0 j‖)
    (hσ : 0 ≤ σ) (hcone : 32*(K*σ/b) ≤ γ)
    (hForce : ∀ j,
      let β := diagonalBond α t 0
      let V := eastwardSiteEnergy α t 0
      let a : ℂ := (Real.exp (-γ) : ℝ)
      ‖((E : ℂ)-(V j : ℂ))*U j - conj (β (j-1))*(a⁻¹*U (j-1)) -
        β j*a*U (j+1)‖ ≤ σ) :
    ∀ q ∈ spectrum ℝ (diagonalJacobiOperator α t 0), γ*b/(4*(K*K)) ≤ |E-q| := by
  let β := diagonalBond α t 0
  let V := eastwardSiteEnergy α t 0
  let L : ℤ → ℂ := fun j => U (-j)
  let a : ℂ := (Real.exp (-γ) : ℝ)
  let d : ℂ := a⁻¹
  have ha₀ : a ≠ 0 := by dsimp only [a]; exact_mod_cast (Real.exp_pos (-γ)).ne'
  have hd₀ : d ≠ 0 := inv_ne_zero ha₀
  have hd' : d⁻¹ = a := inv_inv a
  have hL (j : ℤ) :
      ‖((E : ℂ)-(V j : ℂ))*L j - conj (β (j-1))*(d⁻¹*L (j-1)) -
        β j*d*L (j+1)‖ ≤ σ := by
    have hb₁ := diagonalBond_reflect α t (j-1)
    rw [show -(j-1)-1 = -j by ring] at hb₁
    have hEq : ((E : ℂ)-(V j : ℂ))*L j - conj (β (j-1))*(d⁻¹*L (j-1)) -
        β j*d*L (j+1) =
        ((E : ℂ)-(V (-j) : ℂ))*U (-j) - conj (β (-j-1))*(a⁻¹*U (-j-1)) -
        β (-j)*a*U (-j+1) := by
      dsimp [V, L, β]
      rw [diagonalOnsite_reflect, diagonalBond_reflect, hb₁, hd']
      simp only [starRingEnd_apply, star_star]
      rw [show -(j-1) = -j+1 by ring, show -(j+1) = -j-1 by ring]
      ring
    rw [hEq]
    exact hForce (-j)
  let P := normalizedResponseBasis U L a d
  have hInv (j : ℤ) := centre_mirror_inverse U χ k ε a η ζ D hη hζ hD
    hLead hχ ha hd hU hsmall j
  have hInv' (j : ℤ) :
      ∃ Q : M₂, P j*Q=1 ∧ Q*P j=1 ∧ ‖P j‖ ≤ K ∧ ‖Q‖ ≤ K := by
    obtain ⟨Q,hPQ,hQP,hP,hQ⟩ := hInv j
    refine ⟨Q,?_,?_,?_,?_⟩
    · simpa [P,normalizedResponseBasis,L,d] using hPQ
    · simpa [P,normalizedResponseBasis,L,d] using hQP
    · exact (by simpa [P,normalizedResponseBasis,L,d] using hP : ‖P j‖ ≤ _).trans
        ((le_max_left _ _).trans ((le_max_right _ _).trans hK))
    · exact hQ.trans ((le_max_right _ _).trans ((le_max_right _ _).trans hK))
  choose Q hPQ hQP hP hQ using hInv'
  have hK₀ : 1 ≤ K := (le_max_left _ _).trans hK
  have hT (j : ℤ) :
      ∃ e₀ e₁ e₂ e₃ : ℂ,
        dividedJacobiStep (β j) (β (j-1)) (V j) E * P j =
          P (j+1) * !![a+e₀,e₁;e₂,d+e₃] ∧
        ‖e₀‖ ≤ K*σ/b ∧ ‖e₁‖ ≤ K*σ/b ∧ ‖e₂‖ ≤ K*σ/b ∧ ‖e₃‖ ≤ K*σ/b := by
    have heq : P (j+1) = !![U (j+1),L (j+1);a⁻¹*U j,d⁻¹*L j] := by
      simp only [P,normalizedResponseBasis,add_sub_cancel_right]
    rw [heq]
    exact responseStep_of_wave_defects (β j) (β (j-1)) (V j) E a d
      (a⁻¹*U (j-1)) (d⁻¹*L (j-1)) (U j) (L j) (U (j+1)) (L (j+1))
      (norm_pos_iff.mp (hb.trans_le (hβ j))) ha₀ hd₀ (Q (j+1)) K σ b hb (hβ j)
      (zero_le_one.trans hK₀) hσ (hQ (j+1)) (heq ▸ hPQ (j+1)) (hForce j) (hL j)
  choose e₀ e₁ e₂ e₃ hT h₀ h₁ h₂ h₃ using hT
  let R (j : ℤ) : M₂ := !![e₀ j,e₁ j;e₂ j,e₃ j]
  have hR (j : ℤ) : ‖R j‖ ≤ 8*(K*σ/b) := by
    apply matrix_entry_bound _ _ (by positivity)
    intro i l
    fin_cases i <;> fin_cases l
    · exact h₀ j
    · exact h₁ j
    · exact h₂ j
    · exact h₃ j
  have hT' (j : ℤ) : dividedJacobiStep (β j) (β (j-1)) (V j) E * P j =
      P (j+1) * (!![a,0;0,d]+R j) := by
    rw [hT j]
    congr 1
    ext i l
    fin_cases i <;> fin_cases l <;> simp [R]
  obtain ⟨hg,hs⟩ := decay_clearance γ hγ.le hγ₁
  have han : ‖a‖ = Real.exp (-γ) := by
    change ‖((Real.exp (-γ) : ℝ) : ℂ)‖ = Real.exp (-γ)
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  have hdn : ‖d‖ = Real.exp γ := by
    change ‖a⁻¹‖ = Real.exp γ
    rw [norm_inv,han,Real.exp_neg,inv_inv]
  let J := diagonalJacobiOperator α t 0
  have hdist := rowTransferTrial_spectral_margin J (diagonalJacobiOperator_selfAdjoint α t 0)
    β V E b K K (γ/2) (8*(K*σ/b)) a d P Q R hb
    (zero_lt_one.trans_le hK₀) (zero_lt_one.trans_le hK₀) (by positivity) (by linarith)
    (han.symm ▸ hs) (hdn.symm ▸ hg) hβ (diagonalJacobiOperator_apply α t 0)
    hP hQ hPQ hQP hR hT'
  intro q hq
  apply le_trans _ (hdist q hq)
  rw [show γ*b/(4*(K*K)) = (γ*b/4)/(K*K) by ring]
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith only [mul_le_mul_of_nonneg_right hcone hb.le]

private theorem sharp_bond_error (α C s φ : ℝ) (u v : ℂ) (j : ℤ)
    (hC : 0 < C) (hs : 0 ≤ s) (hs₁ : s ≤ 1) :
    ‖bondAt α C s φ u v j-(C : ℂ)‖ ≤
      (‖u‖*‖v‖/C+‖u‖+‖v‖)*s := by
  let ζ := Reflection.phase (φ+(2*(j : ℝ)+1)*Real.pi*α)
  have hz : ‖ζ‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  unfold bondAt reflectedBond reflectedConstant
  change ‖(C : ℂ)+(s : ℂ)^2*u*conj v/(C : ℂ)+(s : ℂ)*u*ζ+
    (s : ℂ)*conj v*conj ζ-(C : ℂ)‖ ≤ _
  rw [show (C : ℂ)+(s : ℂ)^2*u*conj v/(C : ℂ)+(s : ℂ)*u*ζ+
    (s : ℂ)*conj v*conj ζ-(C : ℂ) =
    ((s : ℂ)^2*u*conj v/(C : ℂ)+(s : ℂ)*u*ζ)+(s : ℂ)*conj v*conj ζ by ring]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  simp only [norm_div,norm_mul,norm_pow,Complex.norm_conj,hz,mul_one,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hC,abs_of_nonneg hs]
  have hsq : s^2 ≤ s := by nlinarith [mul_nonneg hs (sub_nonneg.mpr hs₁)]
  calc
    _ ≤ s*‖u‖*‖v‖/C+s*‖u‖+s*‖v‖ := by gcongr
    _ = _ := by ring

private theorem physical_bond_error (α C D x y s : ℝ) (j : ℤ)
    (hs : 0 ≤ s) (hs₁ : s ≤ 1) :
    ‖diagonalBond α (restoringHops C D x y s) 0 j-(C : ℂ)‖ ≤ (|x|+|D|)*s := by
  let θ := (2*(j : ℝ)+1)*Real.pi*α
  have hB := (restoring_mirror_coefficients α C D x y s j).1
  change diagonalBond α (restoringHops C D x y s) 0 j =
      (C : ℂ)+((s*x : ℝ) : ℂ)*Reflection.phase θ+
        ((s^2*D : ℝ) : ℂ)*Reflection.phase (2*θ) at hB
  rw [hB,add_assoc,add_sub_cancel_left]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,phase_norm,mul_one,abs_mul,
    abs_of_nonneg hs,abs_of_nonneg (sq_nonneg s)]
  have hsq : s^2 ≤ s := by nlinarith [mul_nonneg hs (sub_nonneg.mpr hs₁)]
  nlinarith only [mul_le_mul_of_nonneg_right hsq (abs_nonneg D)]

private theorem trialGauge_adjacent (β sharp : ℤ → ℂ)
    (b δ : ℝ) (hb : 0 < b) (hβ : ∀ i, b ≤ ‖β i‖)
    (hn : ∀ i, ‖β i‖ = ‖sharp i‖)
    (hδ : ∀ i, ‖sharp i-β i‖ ≤ δ) (p a : ℂ)
    (hp : ‖p‖ = 1) (Z : ℝ)
    (hprev : ‖(a*p)⁻¹-1‖ ≤ Z) (hnext : ‖a*p-1‖ ≤ Z) :
    let χ := fun i : ℤ => trialGauge β sharp i*p^i
    (∀ i, ‖χ i‖ = 1) ∧
      (∀ i, ‖a⁻¹*(χ (i-1)/χ i)-1‖ ≤ Z+δ/b) ∧
      (∀ i, ‖a*(χ (i+1)/χ i)-1‖ ≤ Z+δ/b) := by
  intro χ
  let q := trialGauge β sharp
  have hq (j : ℤ) : ‖q j‖ = 1 := trialGauge_norm β sharp j
  have hq₀ (j : ℤ) : q j ≠ 0 := norm_ne_zero_iff.mp (by rw [hq]; exact one_ne_zero)
  have hp₀ : p ≠ 0 := norm_ne_zero_iff.mp (by rw [hp]; exact one_ne_zero)
  have hχ (j : ℤ) : ‖χ j‖ = 1 := by simp [χ,norm_mul,norm_zpow,hp,trialGauge_norm]
  have hqnext (j : ℤ) : ‖q (j+1)/q j-1‖ ≤ δ/b :=
    trialGauge_step_bound β sharp b δ hb hβ hn hδ j
  have hqprev (j : ℤ) : ‖q (j-1)/q j-1‖ ≤ δ/b := by
    have h := hqnext (j-1)
    rw [sub_add_cancel] at h
    have hd : q j/q (j-1)-1 = (q j-q (j-1))/q (j-1) := by
      rw [sub_div,div_self (hq₀ _)]
    rw [hd,norm_div,hq,div_one] at h
    have hEq : q (j-1)/q j-1 = (q (j-1)-q j)/q j := by
      rw [sub_div,div_self (hq₀ _)]
    rw [hEq,norm_div,hq,div_one,norm_sub_rev]
    exact h
  have hcombine (m r : ℂ) (hr : ‖r‖ = 1) (hm : ‖m-1‖ ≤ Z)
      (h : ‖r-1‖ ≤ δ/b) : ‖m*r-1‖ ≤ Z+δ/b := by
    rw [show m*r-1 = (m-1)*r+(r-1) by ring]
    exact (norm_add_le _ _).trans (by rw [norm_mul,hr,mul_one]; exact add_le_add hm h)
  refine ⟨hχ,?_,?_⟩
  · intro i
    have hh : a⁻¹*(χ (i-1)/χ i) = (a*p)⁻¹*(q (i-1)/q i) := by
      change a⁻¹*((q (i-1)*p^(i-1))/(q i*p^i)) = _
      rw [zpow_sub₀ hp₀,zpow_one,mul_inv_rev]
      have hz : p^i ≠ 0 := zpow_ne_zero _ hp₀
      field_simp [hp₀,hz,hq₀] <;> ring
    rw [hh]
    exact hcombine _ _ (by simp [norm_div,hq]) hprev (hqprev i)
  · intro i
    have hh : a*(χ (i+1)/χ i) = (a*p)*(q (i+1)/q i) := by
      change a*((q (i+1)*p^(i+1))/(q i*p^i)) = _
      rw [zpow_add₀ hp₀,zpow_one]
      have hz : p^i ≠ 0 := zpow_ne_zero _ hp₀
      field_simp [hz,hq₀] <;> ring
    rw [hh]
    exact hcombine _ _ (by simp [norm_div,hq]) hnext (hqnext i)

/-- Multiplying the divided physical wave by its real envelope restores
the raw pointwise defect exactly, before any ℓ² restriction. -/
private theorem centre_wave_raw (β V : ℤ → ℂ) (E a : ℂ)
    (U : ℤ → ℂ) (ha : a ≠ 0) (j : ℤ) :
    waveDefect β V E (fun i => a^i*U i) j =
      a^j*((E-V j)*U j - conj (β (j-1))*(a⁻¹*U (j-1)) - β j*a*U (j+1)) := by
  simp only [waveDefect]
  rw [zpow_sub₀ ha,zpow_add₀ ha,zpow_one,div_eq_mul_inv]
  ring

private theorem centre_envelope_norm (γ : ℝ) (j : ℤ) (hj : 0 ≤ j) :
    ‖((Real.exp (-γ) : ℝ) : ℂ)^j‖ = exponentialTail γ j := by
  rw [Complex.ofReal_exp,← Complex.exp_int_mul,Complex.norm_exp]
  have hj' : 0 ≤ (j : ℝ) := by exact_mod_cast hj
  simp [Complex.mul_re,exponentialTail,abs_of_nonneg hj'] <;> ring

/-- The physical half-wave and its linear reflection can be
joined using the same quantitative point-force estimate as in the
appendix, with the explicit centre force found at the mirror. -/
theorem centre_mirror_splice_error
    (α : ℝ) (t : Hoppings) (E γ μ s M c η K W q Q vel ε : ℝ)
    (U : ℤ → ℂ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (hs : 0 ≤ s) (hs₁ : s ≤ 1)
    (hc : 0 < c) (hb : c*μ ≤ γ) (hM : 1 ≤ M) (hη : 0 ≤ η) (hK : 0 ≤ K)
    (hηK : η ≤ K*s*μ) (hW : 0 ≤ W) (hq : 0 ≤ q) (hQ : 0 ≤ Q)
    (hqQ : q ≤ Q*s)
    (hv : 0 < vel) (hε : |ε| = 1)
    (hU : ∀ j, ‖U j‖ ≤ M)
    (hU₀ : ‖U 0-1‖ ≤ q)
    (hE : (E : ℂ) ∉ spectrum ℂ (diagonalJacobiOperator α t 0))
    (hres : ‖resolvent (diagonalJacobiOperator α t 0) (E : ℂ)‖ ≤ W/μ)
    (hForce : ∀ j,
      let β := diagonalBond α t 0
      let V := eastwardSiteEnergy α t 0
      let a : ℂ := (Real.exp (-γ) : ℝ)
      ‖((E : ℂ)-(V j : ℂ))*U j - conj (β (j-1))*(a⁻¹*U (j-1)) -
        β j*a*U (j+1)‖ ≤ η)
    (hsource : let β := diagonalBond α t 0
      let V := eastwardSiteEnergy α t 0
      let a : ℂ := (Real.exp (-γ) : ℝ)
      ‖U 0 * (((E : ℂ)-(V 0 : ℂ))*U 0 - 2*β 0*a*U 1) +
        ((ε*vel : ℝ) : ℂ)‖ ≤ q)
    (hsmall : q ≤ vel/2) :
    let J := diagonalJacobiOperator α t 0
    let f₀ := vel/2
    ‖resolvent J (E : ℂ) rowOrigin 0 + (((ε/vel : ℝ) : ℂ))‖ ≤
      (((M^2/f₀)*(M*K/f₀)+W*(M*K/f₀)^2)*(1+1/c) +
        (2*M/f₀+M^2/f₀^2)*Q)*s := by
  intro J f₀
  let β := diagonalBond α t 0
  let V := fun j => (eastwardSiteEnergy α t 0 j : ℂ)
  let a : ℂ := (Real.exp (-γ) : ℝ)
  let R (j : ℤ) := a^j*U j
  let L (j : ℤ) := R (-j)
  let F := waveDefect β V E (splicedWave L R) 0
  let F₀ : ℂ := ((-ε*vel : ℝ) : ℂ)
  have ha : a ≠ 0 := by dsimp only [a]; exact_mod_cast (Real.exp_pos _).ne'
  have hf₀ : 0 < f₀ := half_pos hv
  have hF₀eq : ‖F₀‖ = vel := by
    simp [F₀,Complex.norm_real,Real.norm_eq_abs,abs_mul,hε,abs_of_pos hv]
  have hFdes : ‖F-F₀‖ ≤ q := by
    change ‖waveDefect β V E (splicedWave (fun j => R (-j)) R) 0-F₀‖ ≤ q
    rw [physical_mirror_source_force α t (E : ℂ) R]
    simpa [R,F₀,a,zpow_zero,zpow_one,sub_neg_eq_add,mul_assoc] using hsource
  have hF : f₀ ≤ ‖F‖ := by
    have h := norm_sub_le F (F-F₀)
    rw [sub_sub_cancel,hF₀eq] at h
    dsimp [f₀]
    linarith

  have hRight (j : ℤ) (hj : 0 ≤ j) : ‖R j‖ ≤ M*exponentialTail γ j := by
    change ‖a^j*U j‖ ≤ _
    rw [norm_mul,centre_envelope_norm γ j hj,mul_comm]
    exact mul_le_mul_of_nonneg_right (hU j) (Real.exp_pos _).le
  have htailSym (j : ℤ) : exponentialTail γ (-j) = exponentialTail γ j := by simp [exponentialTail]
  have hLeft (j : ℤ) (hj : j ≤ 0) : ‖L j‖ ≤ M*exponentialTail γ j := by
    change ‖R (-j)‖ ≤ _
    rw [← htailSym j]
    exact hRight (-j) (neg_nonneg.mpr hj)
  have hdR (j : ℤ) (hj : 0 < j) :
      ‖waveDefect β V E R j‖ ≤ η*exponentialTail γ j := by
    rw [show R = _ by rfl, centre_wave_raw β V E a U ha,norm_mul,
      centre_envelope_norm γ j hj.le,mul_comm]
    exact mul_le_mul_of_nonneg_right (hForce j) (Real.exp_pos _).le
  have hdL (j : ℤ) (hj : j < 0) :
      ‖waveDefect β V E L j‖ ≤ η*exponentialTail γ j := by
    rw [show L = fun j => R (-j) from rfl,physical_mirror_waveDefect α t (E : ℂ) R j,
      ← htailSym j]
    exact hdR (-j) (neg_pos.mpr hj)
  have hg := responseSplice_source_error
    (diagonalJacobiOperator_selfAdjoint α t 0) β V L R (E : ℂ) F
    hμ hμ₁ hs hs₁ (zero_le_one.trans hM) hc hb hf₀ hF hη hK hηK hW hE hres
    (diagonalJacobiOperator_apply α t 0) hLeft hRight hdL hdR rfl
  have hratio := responseSplice_ratio_error (a := U 0) (b := U 0)
    (a₀ := 1) (b₀ := 1) (F := F) (F₀ := F₀) hq hf₀ hF
    (by rw [hF₀eq]; dsimp [f₀]; linarith) (hU 0) (by simpa using hM) (by simpa using hM)
    hU₀ hU₀ hFdes
  have hF₀' : 1/F₀ = -(((ε/vel : ℝ) : ℂ)) := by
    have hε' : ε^2 = 1 := by nlinarith [sq_abs ε,congrArg (fun x : ℝ => x^2) hε]
    have hεc : (ε : ℂ)^2 = 1 := by exact_mod_cast hε'
    have hvc : (vel : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
    have hec : (ε : ℂ) ≠ 0 := by intro h; simp [h] at hεc
    push_cast [F₀]
    field_simp [hec,hvc] <;> linear_combination hεc
  have hzero : splicedWave L R 0 = U 0*U 0 := by
    simp [splicedWave,L,R]
  have hlast : ‖splicedWave L R 0/F + (((ε/vel : ℝ) : ℂ))‖ ≤
      (2*M/f₀+M^2/f₀^2)*Q*s := by
    rw [hzero, ← sub_neg_eq_add, ← hF₀']
    exact (by simpa only [one_mul] using hratio : _ ≤ (2*M/f₀+M^2/f₀^2)*q).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hqQ (by positivity))
  calc
    _ = ‖(resolvent J (E : ℂ) rowOrigin 0-splicedWave L R 0/F) +
        (splicedWave L R 0/F+((ε/vel : ℝ) : ℂ))‖ := by rw [← add_assoc,sub_add_cancel]
    _ ≤ _ := norm_add_le _ _
    _ ≤ _ := by rw [add_mul]; exact add_le_add hg hlast

private theorem product_approach (a b a₀ b₀ : ℂ) (M δ : ℝ)
    (ha : ‖a‖ ≤ M) (hb₀ : ‖b₀‖ ≤ M)
    (hla : ‖a-a₀‖ ≤ δ) (hlb : ‖b-b₀‖ ≤ δ) :
    ‖a*b-a₀*b₀‖ ≤ 2*M*δ := by
  have hM : 0 ≤ M := (norm_nonneg _).trans ha
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hla
  calc
    _ = ‖a*(b-b₀)+(a-a₀)*b₀‖ := by congr 1; ring
    _ ≤ _ := norm_add_le _ _
    _ ≤ M*δ+δ*M := by
      rw [norm_mul,norm_mul]
      exact add_le_add (mul_le_mul ha hlb (norm_nonneg _) hM)
        (mul_le_mul hla hb₀ (norm_nonneg _) hδ)
    _ = _ := by ring

/-- Explicit scalar error in the physical centre's joined force. -/
private theorem centre_force_approach (a b c d b₀ c₀ d₀ : ℂ) (M δ : ℝ)
    (hM : 1 ≤ M) (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) (hc : ‖c‖ ≤ M)
    (hb₀ : ‖b₀‖ ≤ M) (hc₀ : ‖c₀‖ ≤ M) (hd₀ : ‖d₀‖ ≤ M)
    (hda : ‖a-1‖ ≤ δ) (hdb : ‖b-b₀‖ ≤ δ)
    (hdc : ‖c-c₀‖ ≤ δ) (hdd : ‖d-d₀‖ ≤ δ) :
    ‖a*(b*a-2*c*d)-(b₀-2*c₀*d₀)‖ ≤ 9*M^2*δ := by
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hda
  have hp := product_approach b a b₀ 1 M δ hb (by simpa using hM) hdb hda
  have hq := product_approach c d c₀ d₀ M δ hc hd₀ hdc hdd
  have h1 : ‖(b*a-2*c*d)-(b₀-2*c₀*d₀)‖ ≤ 6*M*δ := by
    calc
      _ = ‖(b*a-b₀)-2*(c*d-c₀*d₀)‖ := by congr 1; ring
      _ ≤ _ := norm_sub_le _ _
      _ ≤ 2*M*δ+2*(2*M*δ) := by
        simpa only [mul_one,norm_mul,Complex.norm_ofNat] using
          add_le_add hp (mul_le_mul_of_nonneg_left hq (by norm_num : 0 ≤ (2 : ℝ)))
      _ = _ := by ring
  have h2 : ‖b₀-2*c₀*d₀‖ ≤ 3*M^2 := by
    calc
      _ ≤ _ := norm_sub_le _ _
      _ ≤ M+2*(M*M) := by
        simp only [norm_mul,Complex.norm_ofNat,mul_assoc]
        exact add_le_add hb₀
          (mul_le_mul_of_nonneg_left (mul_le_mul hc₀ hd₀ (norm_nonneg _) hM₀) (by norm_num : (0 : ℝ) ≤ 2))
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hM hM₀]
  calc
    _ = ‖a*((b*a-2*c*d)-(b₀-2*c₀*d₀))+(a-1)*(b₀-2*c₀*d₀)‖ := by congr 1; ring
    _ ≤ _ := norm_add_le _ _
    _ ≤ M*(6*M*δ)+δ*(3*M^2) := by
      simp only [norm_mul]
      exact add_le_add (mul_le_mul ha h1 (norm_nonneg _) hM₀)
        (mul_le_mul hda h2 (norm_nonneg _) hδ)
    _ = _ := by ring

set_option maxHeartbeats 5000000 in
/-- The direct, physical, one-wave centre margin. The same finite
harmonic graph is used for the seed and for the appendix, but the left
wave for the seed is obtained by reflection, not by a second lift. -/
theorem weakGap_centreMirrorMargin
    (α : ℝ) (hα : Irrational α) (n m : ℤ) (hh : 0 < m.natAbs)
    (C D x y : ℝ) (hC : 0 < C) (hD : |D| ≤ C) (hx : |x| ≤ C+D)
    (u v : ℂ) (huv : u+v = (x : ℂ)) (hp : u*v = ((C*D : ℝ) : ℂ))
    (hN₀ : 0 < (n : ℝ)+(m : ℝ)*α) (hN₁ : (n : ℝ)+(m : ℝ)*α < 1)
    (hA : leadingAmplitude α n m C D x y ≠ 0)
    (e t : ℝ → ℝ)
    (he : e 0 = rowFreeEnergy (Real.pi*α) (1-n) m.natAbs C 0) (ht : t 0 = 0)
    (heA : AnalyticAt ℝ e 0) (htA : AnalyticAt ℝ t 0)
    (htuned : ∀ᶠ s in 𝓝 0,
      let B := effectivePair α C y s (t s) (1-n) m.natAbs u v (e s)
      B 0 0 = (e s : ℂ) ∧ B 1 1 = (e s : ℂ)) :
    ∃ c > 0, ∃ M ≥ 0, ∀ᶠ s in 𝓝[>] (0 : ℝ),
      let T := restoringHops C D x y s
      let H := hamiltonian α T
      let A := leadingAmplitude α n m C D x y
      let μ := |A| * s^m.natAbs
      let vel := 2*C*Real.sin (Real.pi*(1-((n : ℝ)+(m : ℝ)*α)))
      (∀ q ∈ realSpectrum H, c*μ ≤ |e s-q|) ∧
        ‖restoringMidpointGreen α T (e s) + (((A/|A|)/vel : ℝ) : ℂ)‖ ≤ M*s := by
  let h := m.natAbs
  let R := 1-n
  let w := Real.pi*α
  let k := Real.pi*(1-((n : ℝ)+(m : ℝ)*α))
  let vel := 2*C*Real.sin k
  let A := leadingAmplitude α n m C D x y
  let ε := A/|A|
  have hv : 0 < vel := (responseActual_order_speed α C n m hC hh hN₀ hN₁).1
  have hsin : 0 < Real.sin k := pos_of_mul_pos_right hv (show 0 ≤ 2*C by positivity)
  have hεn : |ε| = 1 := by simp [ε,A,abs_div,hA]
  have hε : ε^2 = 1 := by nlinarith [sq_abs ε, congrArg (fun x : ℝ => x^2) hεn]
  have hAc : 0 < |A| := abs_pos.mpr hA
  let b₀ := |A|/vel
  let b := C/4
  let D₀ := 2*Real.sin k
  have hb₀ : 0 < b₀ := div_pos hAc hv
  have hb : 0 < b := by dsimp [b]; positivity
  have hD₀ : 0 < D₀ := by dsimp [D₀]; positivity
  have hLead : D₀ ≤ ‖((2*ε*Real.sin k : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_mul,hεn,abs_of_pos hsin]
    simp [D₀]
  obtain ⟨Mt,hMt,hQT⟩ := actualCrossing_graph_quadratic α hα C y hC.ne' R
    h hh u v e t he ht heA htA htuned
  obtain ⟨P,F,hP,hF,hW⟩ := common_waves_uniform_of_graph α hα n m hh
    C D x y hC u v huv hp hN₀ hN₁ hA e t he ht heA htA htuned 1 le_rfl
  let B := ‖u‖*‖v‖/C+‖u‖+‖v‖+|x|+|D|
  let Z := 2*(Mt+b₀)+B/b
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  obtain ⟨K,Hc,hK,hHc,hScale⟩ := responseGrowth_scales
    (h := h) (P := P) (Z := Z) (F := F) (M₀ := 2) (D := D₀) (βmin := b) (b₀ := b₀)
    hP hZ hF (by norm_num) hD₀ hb hb₀
  have hlim (M q : ℝ) (hq : 0 < q) : ∀ᶠ s : ℝ in 𝓝[>] 0, M*s ≤ q := by
    have hCont : Continuous (fun s : ℝ => M*s) := by fun_prop
    have h0 : Tendsto (fun s : ℝ => M*s) (𝓝 0) (𝓝 0) := by
      simpa only [mul_zero] using (hCont.continuousAt (x := (0 : ℝ))).tendsto
    exact (h0.eventually (eventually_le_nhds hq)).filter_mono nhdsWithin_le_nhds
  have hsPos : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  have hsHalf : ∀ᶠ s : ℝ in 𝓝[>] 0, s ≤ 1/2 :=
    (eventually_le_nhds (show (0 : ℝ) < 1/2 by norm_num)).filter_mono nhdsWithin_le_nhds
  let c := b/(4*(K*K)*vel)
  have hc : 0 < c := by dsimp [c]; positivity
  let Lj := P+Z*(2+P)
  let Lβ := |x|+|D|
  let LV := Mt+2*|y|
  let L := max P (max Lj (max Lβ LV))
  let M := 3+P+(2*C+LV)+(C+Lβ)
  let Q := 9*M^2*L
  let KForce := F/|A|
  let df := vel/2
  let Mres := ((M^2/df)*(M*KForce/df)+c⁻¹*(M*KForce/df)^2)*(1+1/(vel⁻¹)) +
    (2*M/df+M^2/df^2)*Q
  have hLj : 0 ≤ Lj := by dsimp [Lj]; positivity
  have hLβ : 0 ≤ Lβ := by dsimp [Lβ]; positivity
  have hLV : 0 ≤ LV := by dsimp [LV]; positivity
  have hL : 0 ≤ L := hP.trans (le_max_left _ _)
  have hM : 1 ≤ M := by dsimp [M]; linarith
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hKF : 0 ≤ KForce := by dsimp [KForce]; positivity
  refine ⟨c,hc,Mres,by dsimp [Mres,df]; positivity,?_⟩
  filter_upwards [hsPos,hsHalf,hQT.filter_mono nhdsWithin_le_nhds,hW,hScale,
    hlim (Mt+b₀) 1 zero_lt_one,hlim (32*Hc) b₀ hb₀,
    hlim |A| 1 zero_lt_one,hlim Q (vel/2) (half_pos hv)] with
    s hs hsHalf hQT hW hSc hSmall hTiny hμsmall hQsmall
  let T := restoringHops C D x y s
  let β := diagonalBond α T 0
  let βsharp := bondAt α C s 0 u v
  let J := diagonalJacobiOperator α T 0
  let μ := |A| *s^h
  let γ := μ/vel
  let θ := responseOffset (t s) μ vel 1 true
  let a : ℂ := (Real.exp (-γ) : ℝ)
  let p := Reflection.phase (t s)
  have hs₁ : s ≤ 1 := by linarith
  have hμ : 0 < μ := by dsimp [μ]; positivity
  have hγ : 0 < γ := div_pos hμ hv
  have hγeq : γ = b₀*s^h := by dsimp [γ,μ,b₀]; ring
  have hsPow : s^h ≤ s := by
    simpa only [pow_one] using pow_le_pow_of_le_one hs.le hs₁ (show 1 ≤ h by omega)
  have hγB : γ ≤ b₀*s := by rw [hγeq]; exact mul_le_mul_of_nonneg_left hsPow hb₀.le
  have hssq : s^2 ≤ s := by nlinarith [mul_nonneg hs.le (sub_nonneg.mpr hs₁)]
  have htB : |t s| ≤ Mt*s :=
    (by simpa only [sq_abs] using hQT.2 : |t s| ≤ Mt*s^2).trans
      (mul_le_mul_of_nonneg_left hssq hMt)
  have hτγ : |t s|+|γ| ≤ (Mt+b₀)*s := by rw [abs_of_pos hγ]; linarith
  have hγ₁ : γ ≤ 1 := by
    rw [← abs_of_pos hγ]
    exact (le_add_of_nonneg_left (abs_nonneg (t s))).trans (hτγ.trans hSmall)
  have hδ : ∀ i, ‖βsharp i-β i‖ ≤ B*s := by
    intro i
    calc
      _ = ‖(βsharp i-(C : ℂ))+(C-β i)‖ := by congr 1; ring
      _ ≤ _ := norm_add_le _ _
      _ ≤ B*s := by
        rw [norm_sub_rev (C : ℂ) (β i)]
        exact (add_le_add (sharp_bond_error α C s 0 u v i hC hs.le hs₁)
          (physical_bond_error α C D x y s i hs.le hs₁)).trans_eq (by dsimp [B]; ring)
  have hm : ∀ i, ‖β i‖ = ‖βsharp i‖ := fun i => by
    simpa [β,βsharp,T] using
      (bondAt_norm_eq_diagonal α C D x y s 0 hC.ne' huv hp i).symm
  have hβ : ∀ i, b ≤ ‖β i‖ := by
    intro i
    rw [hm]
    exact waveMargin_beta_lower α C D x s 0 u v hC hD hx hs.le hsHalf huv hp i
  have htSmall : |t s|+|μ*(1 : ℝ)/vel| ≤ 1 := by simpa [γ] using hτγ.trans hSmall
  obtain ⟨_,hd₀,_,hdn,_,hPrev⟩ := responseGrowth_offsets (t s) μ vel 1 htSmall
  have hdn' : ‖complexCarrier θ 1‖ ≤ 1 := by
    have hdn0 : ‖complexCarrier θ 1‖ = Real.exp (-γ) := by
      simpa only [θ,γ,Complex.ofReal_one,mul_one] using hdn
    rw [hdn0]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hγ.le)
  have hPrev' : ‖(complexCarrier θ 1)⁻¹-1‖ ≤ 2*(Mt+b₀)*s := by
    exact (by simpa [θ,γ] using hPrev : ‖(complexCarrier θ 1)⁻¹-1‖ ≤ 2*(|t s|+|γ|)).trans
      (by nlinarith only [hτγ])
  have hNext' : ‖complexCarrier θ 1-1‖ ≤ 2*(Mt+b₀)*s := by
    let d := complexCarrier θ 1
    have hd : d ≠ 0 := Complex.exp_ne_zero _
    rw [show complexCarrier θ 1-1 = -(d*(d⁻¹-1)) by
      change d-1 = -(d*(d⁻¹-1)); rw [mul_sub,mul_inv_cancel₀ hd,mul_one]; ring,
      norm_neg,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hdn').trans hPrev'
  have hθ : θ = (t s : ℂ)+Complex.I*(γ : ℂ) := by
    simp only [θ,γ,responseOffset,mul_one,Complex.ofReal_div]
    ring
  have hd : complexCarrier θ 1 = a*p := by
    simp only [complexCarrier,hθ,Int.cast_one,mul_one]
    rw [show ((t s : ℂ)+Complex.I*(γ : ℂ))*Complex.I =
        ((-γ : ℝ) : ℂ)+(t s : ℂ)*Complex.I by
      push_cast; linear_combination (γ : ℂ)*Complex.I_sq,Complex.exp_add]
    simp [a,p,Reflection.phase]
  have hPstep := trialGauge_adjacent β βsharp b (B*s) hb hβ hm hδ p a (phase_norm _)
    (2*(Mt+b₀)*s) (hd ▸ hPrev') (hd ▸ hNext')
  have hDet : (responseLeadingMatrix (μ : ℂ) 0 ((vel*γ : ℝ) : ℂ) (ε : ℂ)).det = 0 :=
    (response_centre_decay_rate μ vel γ ε hμ hv hγ.le hε).mpr rfl
  obtain ⟨iPlus,iMinus,_,_,hW⟩ := hW
  let r := responseRatio 0 1 (ε : ℂ) true
  -- Solve the eliminated rows at the real tuned offset before applying the envelope.
  let W (j : ℤ) := harmonicWave w R h θ j
    (responseLiftCoefficients w C s y 0 R h u v (t s : ℂ) (e s : ℂ) r iPlus iMinus)
  have hw' := hW 0 1 0 true (by simp) (by simp) (by simp)
  obtain ⟨U,hU,hForce⟩ := centre_right_wave_lift α T βsharp (e s) (t s) μ vel γ k ε
    (P*s) (F*s^(h+1)) W hε hμ hv hγ.le hDet hm
    (fun j => by
      simpa [W, θ, r, μ, vel, k, ε, A, h, R, w, βsharp, T, responseCarrier, Reflection.phase]
        using (hw' j).1)
    (fun j => by
      simpa [W, θ, r, μ, vel, k, ε, A, h, R, w, βsharp, T] using (hw' j).2)
  obtain ⟨hBounds,hKBound,hFBound,_,_⟩ := hSc (1+|ε|) γ (by positivity) (by rw [hεn]; norm_num)
    (le_of_eq hγeq.symm)
  have hCone : 32*(K*(F*s^(h+1))/b) ≤ γ := by
    rw [hγeq]
    calc
      _ ≤ 32*(Hc*s^(h+1)) := mul_le_mul_of_nonneg_left hFBound (by norm_num)
      _ = (32*Hc*s)*s^h := by rw [pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hTiny (pow_nonneg hs.le _)
  have hZeq : 2*(Mt+b₀)*s+B*s/b = Z*s := by dsimp [Z]; ring
  have hMargin := centre_mirror_spectral_margin α T (e s) γ U
    (fun i => trialGauge β βsharp i*p^i) k ε (F*s^(h+1)) (P*s) (Z*s) D₀ K
    hγ hγ₁ (by positivity) (by positivity) hD₀ hLead hPstep.1
    (fun i => hZeq ▸ hPstep.2.1 i) (fun i => hZeq ▸ hPstep.2.2 i)
    hU hBounds hKBound b hb hβ (by positivity) hCone hForce
  have hDist : ∀ q ∈ realSpectrum (hamiltonian α T), c*μ ≤ |e s-q| := by
    intro q hq
    have hq' : (q : ℂ) ∈ spectrum ℂ J := by
      rw [show J = diagonalJacobiOperator α T ((0 : ℝ) : 𝕋) by simp [J],
        diagonalJacobi_spectrum_eq_plane α hα]
      exact hq
    have hqr := (spectrum.algebraMap_mem_iff ℂ (R := ℝ) (A := RowOperator) (a := J) (r := q)).mp hq'
    apply le_trans (le_of_eq _) (hMargin q hqr)
    dsimp [c,γ]; ring
  refine ⟨hDist,?_⟩
  have hSep : ∀ q ∈ spectrum ℂ J, c*μ ≤ ‖(e s : ℂ)-q‖ := by
    intro q hq
    have hJ := diagonalJacobiOperator_selfAdjoint α T 0
    rw [← hJ.spectrumRestricts.algebraMap_image] at hq
    obtain ⟨r,hr,rfl⟩ := hq
    have hr' : (r : ℂ) ∈ spectrum ℂ J :=
      (spectrum.algebraMap_mem_iff ℂ (R := ℝ) (A := RowOperator) (a := J) (r := r)).mpr hr
    have hplane : r ∈ realSpectrum (hamiltonian α T) := by
      change (r : ℂ) ∈ spectrum ℂ (hamiltonian α T)
      rw [show J = diagonalJacobiOperator α T ((0 : ℝ) : 𝕋) by simp [J],
        diagonalJacobi_spectrum_eq_plane α hα] at hr'
      exact hr'
    change c*μ ≤ ‖(e s : ℂ)-(r : ℂ)‖
    simpa only [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using hDist r hplane
  let Jself := diagonalJacobiOperator_selfAdjoint α T 0
  let : IsStarNormal J := Jself.isStarNormal
  have hRes := normal_resolvent_bound J (e s : ℂ) (c*μ) (mul_pos hc hμ) hSep
  have hRes' : ‖resolvent J (e s : ℂ)‖ ≤ c⁻¹/μ := by
    simpa [mul_inv_rev,div_eq_mul_inv,mul_comm] using hRes.2
  let χ := fun i : ℤ => trialGauge β βsharp i*p^i
  have hχ₀ : χ 0 = 1 := by simp [χ,trialGauge_zero]
  have hU₀ : ‖U 0-1‖ ≤ P*s := by
    simpa [χ,hχ₀,trialGauge_zero] using hU 0
  let G (j : ℤ) : ℂ := ((Real.cos ((j : ℝ)*k)+ε*Real.sin ((j : ℝ)*k) : ℝ) : ℂ)
  have hG (j : ℤ) : ‖G j‖ ≤ 2 := by
    change ‖((Real.cos ((j : ℝ)*k)+ε*Real.sin ((j : ℝ)*k) : ℝ) : ℂ)‖ ≤ _
    rw [Complex.norm_real,Real.norm_eq_abs]
    apply (abs_add_le _ _).trans
    rw [abs_mul,hεn,one_mul]
    simpa only [one_add_one_eq_two] using
      add_le_add (Real.abs_cos_le_one ((j : ℝ)*k)) (Real.abs_sin_le_one ((j : ℝ)*k))
  have hUall (j : ℤ) : ‖U j‖ ≤ M := by
    have hj : ‖U j/χ j-G j‖ ≤ P*s := hU j
    have h := norm_add_le (U j/χ j-G j) (G j)
    rw [sub_add_cancel,norm_div,hPstep.1,div_one] at h
    have hpS : P*s ≤ P := mul_le_of_le_one_right hP hs₁
    dsimp [M]
    linarith [hG j]
  have hU₁ : ‖a*U 1-G 1‖ ≤ Lj*s := by
    have h₀ : ‖a*(χ 1/χ 0)-1‖ ≤ Z*s := by
      have hh := hZeq ▸ hPstep.2.2 0
      simpa [χ] using hh
    have hs₀ : ‖U 1/χ 1-G 1‖ ≤ P*s := hU 1
    have hz := phase_entry_error (U 1/χ 1) (G 1) (a*(χ 1/χ 0))
      (P*s) (Z*s) 2 (by positivity) h₀ hs₀ (hG 1)
    have hn₁ : χ 1 ≠ 0 := norm_ne_zero_iff.mp (by rw [hPstep.1]; exact one_ne_zero)
    rw [hχ₀,div_one,show a*χ 1*(U 1/χ 1) = a*U 1 by
      rw [mul_assoc, ← mul_div_assoc, mul_div_cancel_left₀ _ hn₁]] at hz
    exact hz.trans (by
      dsimp [Lj]
      have h := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hP hs₁)
        (mul_nonneg hZ hs.le)
      nlinarith only [h])
  have hfE : rowFreeEnergy w R h C 0 = 2*C*Real.cos k := by
    let κ := harmonicMomentum w R h h
    have hcos : Real.cos κ = Real.cos k := by
      have hwave := labelled_terminalMomentum_wave α n m 1
      change wave κ 1 = wave (if m ≤ 0 then k else -k) 1 at hwave
      have hh := congrArg Complex.re hwave
      simp only [wave,Reflection.phase,Int.cast_one,mul_one,Complex.exp_ofReal_mul_I_re] at hh
      split_ifs at hh <;> simpa only [Real.cos_neg] using hh
    rw [← show rowFreeEnergy w R h C h = rowFreeEnergy w R h C 0 by
      simpa only [sub_zero] using rowFreeEnergy_reflect w R h C 0]
    unfold rowFreeEnergy
    rw [show Real.cos (harmonicMomentum w R h h) = Real.cos k from hcos]
  let E₀ : ℂ := ((2*C*Real.cos k : ℝ) : ℂ)
  let V₀ : ℂ := (eastwardSiteEnergy α T 0 0 : ℂ)
  let Eeff := (e s : ℂ)-V₀
  have hE₀ : ‖E₀‖ ≤ 2*C := by
    simp only [E₀,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg hC.le,
      abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  have hV : ‖V₀‖ ≤ (2*|y|)*s := by
    have h := (restoring_mirror_coefficients α C D x y s 0).2
    rw [show V₀ = ((2*(s*y) : ℝ) : ℂ) by
      change (eastwardSiteEnergy α T 0 0 : ℂ) = _
      norm_cast
      simpa using h]
    simp only [Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg hs.le,abs_of_nonneg
      (by norm_num : 0 ≤ (2 : ℝ))]
    ring_nf; rfl
  have hEeff : ‖Eeff-E₀‖ ≤ LV*s := by
    have hd : ‖(e s : ℂ)-E₀‖ ≤ Mt*s^2 := by
      have he₀ : |e s-rowFreeEnergy w R h C 0| ≤ Mt*s^2 := by
        simpa only [sq_abs] using hQT.1
      rw [hfE] at he₀
      simpa only [E₀,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using he₀
    rw [show Eeff-E₀ = (e s : ℂ)-E₀-V₀ by dsimp [Eeff]; ring]
    exact (norm_sub_le _ _).trans ((add_le_add (hd.trans
      (mul_le_mul_of_nonneg_left hssq hMt))
      hV).trans_eq (by dsimp [LV]; ring))
  have hβC : ‖β 0-(C : ℂ)‖ ≤ Lβ*s := physical_bond_error α C D x y s 0 hs.le hs₁
  have hPL : P ≤ L := le_max_left _ _
  have hJL : Lj ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have hβL : Lβ ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hVL : LV ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hEeffM : ‖Eeff‖ ≤ M := by
    have h := norm_add_le (Eeff-E₀) E₀
    rw [sub_add_cancel] at h
    have hVsmall := (hEeff.trans (mul_le_of_le_one_right hLV hs₁))
    dsimp [M]
    linarith
  have hβM : ‖β 0‖ ≤ M := by
    have h := norm_add_le (β 0-(C : ℂ)) (C : ℂ)
    rw [sub_add_cancel, Complex.norm_real,Real.norm_eq_abs,abs_of_pos hC] at h
    have hBsmall := hβC.trans (mul_le_of_le_one_right hLβ hs₁)
    dsimp [M]
    linarith
  have hCM : ‖(C : ℂ)‖ ≤ M := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hC]
    dsimp [M]
    linarith
  have hForce₀ : ‖U 0*(Eeff*U 0-2*β 0*a*U 1)+((ε*vel : ℝ) : ℂ)‖ ≤ Q*s := by
    have hh := centre_force_approach (U 0) Eeff (β 0) (a*U 1) E₀ (C : ℂ) (G 1)
      M (L*s) hM (hUall 0) hEeffM hβM (hE₀.trans (by dsimp [M]; linarith))
      hCM ((hG 1).trans (by linarith))
      (hU₀.trans (mul_le_mul_of_nonneg_right hPL hs.le))
      (hEeff.trans (mul_le_mul_of_nonneg_right hVL hs.le))
      (hβC.trans (mul_le_mul_of_nonneg_right hβL hs.le))
      (hU₁.trans (mul_le_mul_of_nonneg_right hJL hs.le))
    have hsimpl : E₀-2*(C : ℂ)*G 1 = -((ε*vel : ℝ) : ℂ) := by
      simp only [E₀,G,vel,Int.cast_one,one_mul,Complex.ofReal_mul,Complex.ofReal_add,
        Complex.ofReal_ofNat]
      ring
    rw [hsimpl,sub_neg_eq_add] at hh
    simpa only [← mul_assoc, show 9*M^2*(L*s) = Q*s by dsimp [Q]; ring] using hh
  have hμ₁ : μ ≤ 1 :=
    (mul_le_mul_of_nonneg_left hsPow hAc.le).trans hμsmall
  have hγlo : vel⁻¹*μ ≤ γ := by dsimp [γ]; rw [div_eq_mul_inv,mul_comm]
  have hηK : F*s^(h+1) ≤ KForce*s*μ := le_of_eq (by
    dsimp [KForce,μ]
    rw [pow_succ]
    field_simp [hAc.ne'] <;> ring)
  have hv' : 0 < vel⁻¹ := inv_pos.mpr hv
  have hMSq : (1 : ℝ) ≤ M^2 := by
    simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hM 2
  have hLQ : L ≤ Q := by
    dsimp [Q]
    nlinarith only [mul_le_mul_of_nonneg_right hMSq hL, hL]
  have hsplice := centre_mirror_splice_error α T (e s) γ μ s M vel⁻¹
    (F*s^(h+1)) KForce c⁻¹ (Q*s) Q vel ε U hμ hμ₁ hs.le hs₁ hv' hγlo hM
    (by positivity) hKF hηK (by positivity) (by positivity) hQ le_rfl hv hεn hUall
    (hU₀.trans (mul_le_mul_of_nonneg_right (hPL.trans hLQ) hs.le))
    hRes.1 hRes' hForce hForce₀ hQsmall
  have hg : restoringMidpointGreen α T (e s) = resolvent J (e s : ℂ) rowOrigin 0 := by
    rw [restoringMidpointGreen_eq_coordinate]
    rfl
  rw [hg]
  exact hsplice

/-- A separately constructed bounded inverse supplies the very same
transfer perturbation as the direct inverse comparison. -/
theorem waveBasis_from_inverse (β : ℤ → ℂ) (V : ℤ → ℝ) (E : ℂ)
    (u v : ℤ → ℂ) (a d : ℂ) (K βmin σ : ℝ)
    (ha₀ : a ≠ 0) (hd₀ : d ≠ 0) (hK : 1 ≤ K)
    (hβmin : 0 < βmin) (hβ : ∀ j, βmin ≤ ‖β j‖) (hσ : 0 ≤ σ)
    (hru : ∀ j, ‖(E-(V j : ℂ))*u j - conj (β (j-1))*(a⁻¹*u (j-1)) -
      β j*a*u (j+1)‖ ≤ σ)
    (hrv : ∀ j, ‖(E-(V j : ℂ))*v j - conj (β (j-1))*(d⁻¹*v (j-1)) -
      β j*d*v (j+1)‖ ≤ σ)
    (PInv : ℤ → M₂)
    (hf : ∀ j, normalizedResponseBasis u v a d j*PInv j = 1)
    (hg : ∀ j, PInv j*normalizedResponseBasis u v a d j = 1)
    (hP : ∀ j, ‖normalizedResponseBasis u v a d j‖ ≤ K)
    (hPi : ∀ j, ‖PInv j‖ ≤ K) :
    let P := normalizedResponseBasis u v a d
    ∃ (PInv : ℤ → M₂) (e₀ e₁ e₂ e₃ : ℤ → ℂ),
      (∀ j, P j * PInv j = 1) ∧ (∀ j, PInv j * P j = 1) ∧
      (∀ j, dividedJacobiStep (β j) (β (j-1)) (V j) E * P j =
        P (j+1) * !![a+e₀ j,e₁ j;e₂ j,d+e₃ j]) ∧
      (∀ j, ‖P j‖ ≤ K) ∧ (∀ j, ‖PInv j‖ ≤ K) ∧
      (∀ j, ‖e₀ j‖ ≤ K*σ/βmin) ∧ (∀ j, ‖e₁ j‖ ≤ K*σ/βmin) ∧
      (∀ j, ‖e₂ j‖ ≤ K*σ/βmin) ∧ (∀ j, ‖e₃ j‖ ≤ K*σ/βmin) := by
  intro P
  have hstep (j : ℤ) :
      ∃ e₀ e₁ e₂ e₃ : ℂ, dividedJacobiStep (β j) (β (j-1)) (V j) E * P j =
        P (j+1) * !![a+e₀,e₁;e₂,d+e₃] ∧
      ‖e₀‖ ≤ K*σ/βmin ∧ ‖e₁‖ ≤ K*σ/βmin ∧ ‖e₂‖ ≤ K*σ/βmin ∧ ‖e₃‖ ≤ K*σ/βmin := by
    have hβ₀ : β j ≠ 0 := norm_pos_iff.mp (hβmin.trans_le (hβ j))
    have heq : P (j+1) = !![u (j+1),v (j+1);a⁻¹*u j,d⁻¹*v j] := by
      simp only [P, normalizedResponseBasis, add_sub_cancel_right]
    rw [heq]
    exact responseStep_of_wave_defects (β j) (β (j-1)) (V j) E a d
      (a⁻¹*u (j-1)) (d⁻¹*v (j-1)) (u j) (v j) (u (j+1)) (v (j+1)) hβ₀ ha₀ hd₀
      (PInv (j+1)) K σ βmin hβmin (hβ j) (zero_le_one.trans hK) hσ (hPi (j+1))
      (by rw [← heq]; exact hf (j+1)) (hru j) (hrv j)
  choose e₀ e₁ e₂ e₃ hT h₀ h₁ h₂ h₃ using hstep
  exact ⟨PInv, e₀, e₁, e₂, e₃, hf, hg, hT, hP, hPi, h₀, h₁, h₂, h₃⟩

theorem reflected_margin_of_exact_basis
    (α C D x y s φ E : ℝ) (u v : ℂ)
    (hC : 0 < C) (hD : |D| ≤ C) (hx : |x| ≤ C+D) (hs : 0 ≤ s) (hs₁ : s ≤ 1/2)
    (hxu : u+v = (x : ℂ)) (hpu : u*v = ((C*D : ℝ) : ℂ))
    (a d : ℂ) (U V : ℤ → ℂ)
    (b σ K H : ℝ) (hσ : 0 ≤ σ)
    (ha₀ : a ≠ 0) (hd₀ : d ≠ 0) (ha : ‖a‖ = Real.exp b) (hd : ‖d‖ = Real.exp (-b))
    (hK : 1 ≤ K) (hH : 0 ≤ H) (hb : 0 < b) (hb₁ : b ≤ 1) (hcone : 32*H ≤ b)
    (herror : K*σ/(C/4) ≤ H)
    (hmat : ∀ j, ∃ Q : M₂,
      normalizedResponseBasis U V a d j*Q = 1 ∧
      Q*normalizedResponseBasis U V a d j = 1 ∧
      ‖normalizedResponseBasis U V a d j‖ ≤ K ∧ ‖Q‖ ≤ K)
    (hru : ∀ j, ‖((E : ℂ)-(eastwardSiteEnergy α (restoringHops C D x y s) (φ : 𝕋) j : ℂ))*U j -
      conj (bondAt α C s φ u v (j-1))*(a⁻¹*U (j-1)) -
      bondAt α C s φ u v j*a*U (j+1)‖ ≤ σ)
    (hrv : ∀ j, ‖((E : ℂ)-(eastwardSiteEnergy α (restoringHops C D x y s) (φ : 𝕋) j : ℂ))*V j -
      conj (bondAt α C s φ u v (j-1))*(d⁻¹*V (j-1)) -
      bondAt α C s φ u v j*d*V (j+1)‖ ≤ σ) :
    ∀ q : ℝ, (q : ℂ) ∈ spectrum ℂ (diagonalJacobiOperator α (restoringHops C D x y s) (φ : 𝕋)) →
      b*C/(16*(K*K)) ≤ |E-q| := by
  let β := fun j => bondAt α C s φ u v j
  let vRow := fun j => eastwardSiteEnergy α (restoringHops C D x y s) (φ : 𝕋) j
  have hβ := waveMargin_beta_lower α C D x s φ u v hC hD hx hs hs₁ hxu hpu
  choose Qi hi₁ hi₂ hp₁ hp₂ using hmat
  have hh := waveBasis_from_inverse β vRow (E : ℂ) U V a d K (C/4) σ
    ha₀ hd₀ hK (by positivity) hβ hσ hru hrv Qi hi₁ hi₂ hp₁ hp₂
  obtain ⟨Q,e₀,e₁,e₂,e₃,hP,hQ,hT,hKP,hKI,h₀,h₁,h₂,h₃⟩ := hh
  let P := normalizedResponseBasis U V a d
  let R (j : ℤ) : M₂ := !![e₀ j,e₁ j;e₂ j,e₃ j]
  have hh₀ : K*σ/(C/4) ≤ H := herror
  have hR (j : ℤ) : ‖R j‖ ≤ 8*H := by
    apply matrix_entry_bound _ _ hH
    intro i l
    fin_cases i <;> fin_cases l
    · exact (h₀ j).trans hh₀
    · exact (h₁ j).trans hh₀
    · exact (h₂ j).trans hh₀
    · exact (h₃ j).trans hh₀
  have hS (j : ℤ) :
      dividedJacobiStep (β j) (β (j-1)) (vRow j) (E : ℂ) * P j =
        P (j+1) * (!![a,0;0,d]+R j) := by
    rw [hT j]
    congr 1
    ext i l
    fin_cases i <;> fin_cases l <;> simp [R]
  obtain ⟨hqa,hqd⟩ := decay_clearance b hb.le hb₁
  let J := reflectedRow α C D x y s φ u v
  have hdist := rowTransferTrial_spectral_margin J
    (reflectedRow_selfAdjoint α C D x y s φ u v) β vRow E (C/4) K K (b/2) (8*H) a d P Q R
    (by positivity) (zero_lt_one.trans_le hK) (zero_lt_one.trans_le hK) (by positivity)
    (by linarith) (ha.symm ▸ hqa) (hd.symm ▸ hqd) hβ
    (reflectedRow_apply α C D x y s φ u v)
    hKP hKI hP hQ hR hS
  intro q hq
  have hc : (q : ℂ) ∈ spectrum ℂ J := by
    have hj := (reflectedRow_spectrum_and_green α C D x y s φ hC.ne' hxu hpu).1
    rw [show J = reflectedRow α C D x y s φ u v from rfl, hj]
    exact hq
  apply le_trans _ (hdist q
    ((spectrum.algebraMap_mem_iff ℂ (R := ℝ) (A := RowOperator) (a := J) (r := q)).mp hc))
  rw [show b*C/(16*(K*K)) = (b*C/16)/(K*K) by ring]
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith [mul_le_mul_of_nonneg_right hcone hC.le]

/-- The tuned centre is separated from the spectrum and belongs
to the gap at the prescribed filling by a direct decaying-wave argument.
This does not assume the existence or asymptotic locations of the edges. -/
theorem openingAndMirrorSource
    (α : ℝ) (hα : Irrational α) (n m : ℤ) (hh : 0 < m.natAbs)
    (C D x y : ℝ) (hC : 0 < C) (hD : |D| ≤ C) (hx : |x| ≤ C+D)
    (u v : ℂ) (huv : u+v = (x : ℂ)) (hp : u*v = ((C*D : ℝ) : ℂ))
    (hN₀ : 0 < (n : ℝ)+(m : ℝ)*α) (hN₁ : (n : ℝ)+(m : ℝ)*α < 1)
    (hA : leadingAmplitude α n m C D x y ≠ 0)
    (e t : ℝ → ℝ)
    (he : e 0 = rowFreeEnergy (Real.pi*α) (1-n) m.natAbs C 0) (ht : t 0 = 0)
    (heA : AnalyticAt ℝ e 0) (htA : AnalyticAt ℝ t 0)
    (htuned : ∀ᶠ s in 𝓝 0,
      let B := effectivePair α C y s (t s) (1-n) m.natAbs u v (e s)
      B 0 0 = (e s : ℂ) ∧ B 1 1 = (e s : ℂ)) :
    ∃ c > 0, ∃ K ≥ 0, ∀ᶠ s in 𝓝[>] (0 : ℝ),
      let H := hamiltonian α (restoringHops C D x y s)
      let N := (n : ℝ)+(m : ℝ)*α
      let μ := |leadingAmplitude α n m C D x y| * s^m.natAbs
      e s ∈ Ioo (leftEdge H N) (rightEdge H N) ∧ integratedCount H (e s) = N ∧
        (∀ q ∈ realSpectrum H, c*μ ≤ |e s-q|) ∧
        ‖restoringMidpointGreen α (restoringHops C D x y s) (e s) +
          (((leadingAmplitude α n m C D x y / |leadingAmplitude α n m C D x y|) /
              responseVelocity α C n m : ℝ) : ℂ)‖ ≤ K*s := by
  obtain ⟨c,hc,K,hK,hboth⟩ := weakGap_centreMirrorMargin α hα n m hh C D x y hC hD hx
    u v huv hp hN₀ hN₁ hA e t he ht heA htA htuned
  have hd := hboth.mono fun _ hs => hs.1
  have hp : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s := self_mem_nhdsWithin
  have hcentre : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      e s ∉ realSpectrum (hamiltonian α (restoringHops C D x y s)) := by
    filter_upwards [hd,hp] with s hs hpos hmem
    have H := hs (e s) hmem
    rw [sub_self,abs_zero] at H
    exact (not_lt_of_ge H) (mul_pos hc (mul_pos (abs_pos.mpr hA) (pow_pos hpos _)))
  have hcount := weakGap_count_at_label α C D x y n m hC hN₀ hN₁ e he heA hcentre
  refine ⟨c,hc,K,hK,?_⟩
  filter_upwards [hboth,hcentre,hcount] with s hs hres hsN
  exact ⟨count_resolvent_inside_quantiles _ (hamiltonian_selfAdjoint α _) _ _
    hN₀ hN₁ hres hsN,hsN,hs.1,by simpa only [growth_velocity_eq α C n m hC hh hN₀ hN₁] using hs.2⟩

theorem openingAtTunedCentre
    (α : ℝ) (hα : Irrational α) (n m : ℤ) (hh : 0 < m.natAbs)
    (C D x y : ℝ) (hC : 0 < C) (hD : |D| ≤ C) (hx : |x| ≤ C+D)
    (u v : ℂ) (huv : u+v = (x : ℂ)) (hp : u*v = ((C*D : ℝ) : ℂ))
    (hN₀ : 0 < (n : ℝ)+(m : ℝ)*α) (hN₁ : (n : ℝ)+(m : ℝ)*α < 1)
    (hA : leadingAmplitude α n m C D x y ≠ 0)
    (e t : ℝ → ℝ)
    (he : e 0 = rowFreeEnergy (Real.pi*α) (1-n) m.natAbs C 0) (ht : t 0 = 0)
    (heA : AnalyticAt ℝ e 0) (htA : AnalyticAt ℝ t 0)
    (htuned : ∀ᶠ s in 𝓝 0,
      let B := effectivePair α C y s (t s) (1-n) m.natAbs u v (e s)
      B 0 0 = (e s : ℂ) ∧ B 1 1 = (e s : ℂ)) :
    ∃ c > 0, ∀ᶠ s in 𝓝[>] (0 : ℝ),
      let H := hamiltonian α (restoringHops C D x y s)
      let N := (n : ℝ)+(m : ℝ)*α
      let μ := |leadingAmplitude α n m C D x y| * s^m.natAbs
      e s ∈ Ioo (leftEdge H N) (rightEdge H N) ∧ integratedCount H (e s) = N ∧
        ∀ q ∈ realSpectrum H, c*μ ≤ |e s-q| := by
  obtain ⟨c,hc,_,_,h⟩ := openingAndMirrorSource α hα n m hh C D x y hC hD hx
    u v huv hp hN₀ hN₁ hA e t he ht heA htA htuned
  refine ⟨c,hc,h.mono ?_⟩
  intro s hs
  exact ⟨hs.1,hs.2.1,hs.2.2.1⟩

theorem nearEdge_exact_exclusion (α : ℝ) (hα : Irrational α) (C D x y : ℝ) (n m : ℤ)
    (hC : 0 < C) (hD : |D| ≤ C) (hx : |x| ≤ C+D) (hh : 0 < m.natAbs)
    (u v : ℂ) (hxu : u+v = (x : ℂ)) (hpu : u*v = ((C*D : ℝ) : ℂ))
    (hN₀ : 0 < (n : ℝ)+(m : ℝ)*α) (hN₁ : (n : ℝ)+(m : ℝ)*α < 1)
    (hA : leadingAmplitude α n m C D x y ≠ 0)
    (e t : ℝ → ℝ)
    (he : e 0 = rowFreeEnergy (Real.pi*α) (1-n) m.natAbs C 0) (ht : t 0 = 0)
    (heA : AnalyticAt ℝ e 0) (htA : AnalyticAt ℝ t 0)
    (htuned : ∀ᶠ s in 𝓝 0,
      let B := effectivePair α C y s (t s) (1-n) m.natAbs u v (e s)
      B 0 0 = (e s : ℂ) ∧ B 1 1 = (e s : ℂ)) :
    let h := m.natAbs
    let A := leadingAmplitude α n m C D x y
    ∃ L > 0, ∀ᶠ s in 𝓝[>] 0, ∀ X : ℝ, |X| ≤ 1 →
      L*s ≤ Real.sqrt (1-X^2) → ∀ φ : ℝ,
      ((e s+(|A| *s^h)*X : ℝ) : ℂ) ∉
        spectrum ℂ (diagonalJacobiOperator α (restoringHops C D x y s) (φ : 𝕋)) := by
  intro h A
  let R := 1-n
  let w := Real.pi*α
  let k := Real.pi*(1-((n : ℝ)+(m : ℝ)*α))
  let vStar := 2*C*Real.sin k
  let ε := A / |A|
  have hv : 0 < vStar := (responseActual_order_speed α C n m hC hh hN₀ hN₁).1
  have hsin : 0 < Real.sin k := pos_of_mul_pos_right hv (show 0 ≤ 2*C by positivity)
  have hεn : ‖(ε : ℂ)‖ = 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    simp [ε, abs_div, show A ≠ 0 from hA]
  obtain ⟨Mt,hMt,hT⟩ := actualCrossing_graph_quadratic α hα C y hC.ne' (1-n)
    m.natAbs hh u v e t he ht heA htA htuned
  have hW := common_waves_sharp_of_graph α hα n m hh C D x y hC u v hxu hpu
    hN₀ hN₁ hA e t he ht heA htA htuned 1 le_rfl
  obtain ⟨C₁,C₂,hC₁,hC₂,hdet⟩ := eventual_actual_chart_det α hα n m hh C D x y hC u v
    hxu hpu hN₀ hN₁ hA e t he ht heA htA htuned
  obtain ⟨P,F,hP,hF,hW⟩ := hW
  let B := |A|/vStar
  let Z := 2*(Mt+B)
  have hB : 0 < B := div_pos (abs_pos.mpr hA) hv
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hAn : 0 < |A| := abs_pos.mpr hA
  let F' := F*(max 1 |A|⁻¹)
  let Wbar := (1+Z)*(3+P)
  let Kbar := max 1 (max (8*Wbar) (16*Wbar/(2*Real.sin k)))
  have hKbar : 1 ≤ Kbar := le_max_left _ _
  let Q := 32*Kbar*F'*vStar/(C/4)
  have hQ : 0 ≤ Q := by dsimp [Q,F']; positivity
  obtain ⟨L₂,hL₂,μ₀,hμ₀,hError⟩ := waveResidual_nearEdge_small Q vStar hQ hv
  let L := L₂
  have hL : 0 < L := hL₂
  have hμsmall : ∀ᶠ s in 𝓝[>] (0 : ℝ), |A| *s^h ≤ μ₀ := by
    have hc : Continuous (fun s : ℝ => |A| *s^h) := by fun_prop
    have hl : Tendsto (fun s : ℝ => |A| *s^h) (𝓝 0) (𝓝 0) := by
      have hh' : h ≠ 0 := Nat.ne_of_gt hh
      simpa only [zero_pow hh',mul_zero] using (hc.continuousAt (x := (0 : ℝ))).tendsto
    exact (hl.eventually (eventually_le_nhds hμ₀)).filter_mono nhdsWithin_le_nhds
  have hSmall : ∀ᶠ s : ℝ in 𝓝[>] 0, (Mt+B)*s ≤ 1 := by
    have hc : Continuous (fun s : ℝ => (Mt+B)*s) := by fun_prop
    have hlim : Tendsto (fun s : ℝ => (Mt+B)*s) (𝓝 0) (𝓝 0) := by
      simpa only [mul_zero] using (hc.continuousAt (x := (0 : ℝ))).tendsto
    exact (hlim.eventually (eventually_le_nhds zero_lt_one)).filter_mono nhdsWithin_le_nhds
  have hHalf : ∀ᶠ s : ℝ in 𝓝[>] 0, s ≤ 1/2 :=
    (eventually_le_nhds (show (0 : ℝ) < 1/2 by norm_num)).filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  have hDsmall : ∀ᶠ s in 𝓝[>] (0 : ℝ), C₁*s+C₂*(|A| *s^h) ≤ 2*Real.sin k := by
    have hc : Continuous (fun s : ℝ => C₁*s+C₂*(|A| *s^h)) := by fun_prop
    have ht : Tendsto (fun s : ℝ => C₁*s+C₂*(|A| *s^h)) (𝓝 (0 : ℝ)) (𝓝 0) := by
      have hh' : h ≠ 0 := Nat.ne_of_gt hh
      simpa only [zero_pow hh',mul_zero,add_zero] using (hc.continuousAt (x := (0 : ℝ))).tendsto
    exact (ht.eventually (eventually_le_nhds (by positivity : 0 < 2*Real.sin k))).filter_mono nhdsWithin_le_nhds
  refine ⟨L,hL,?_⟩
  filter_upwards [hpos,hHalf,hSmall,hμsmall,hT.filter_mono nhdsWithin_le_nhds,hW,hdet,hDsmall] with
    s hs hsHalf hsSmall hsμ hsT hsW hsDet hsD
  intro X hX hcut φ
  let Y := Real.sqrt (1-X^2)
  let μ := |A| *s^h
  let E := (e s : ℂ)+(μ : ℂ)*(X : ℂ)
  let tm := responseOffset (t s) μ vStar (Y : ℂ) false
  let tp := responseOffset (t s) μ vStar (Y : ℂ) true
  let a := complexCarrier tm 1
  let d := complexCarrier tp 1
  let b := μ*Y/vStar
  have hY : 0 < Y := (mul_pos hL hs).trans_le hcut
  have hsq : X^2 ≤ 1 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg X) hX 2
  have hY₁ : Y ≤ 1 := by
    calc
      Y ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith [sq_nonneg X])
      _ = 1 := Real.sqrt_one
  have hXY : (X : ℂ)^2+(Y : ℂ)^2 = 1 := by
    exact_mod_cast (show X^2+Y^2 = 1 by
      dsimp [Y]; rw [Real.sq_sqrt (by linarith)]; ring)
  have hXs : ‖(X : ℂ)‖ ≤ 1 := by simpa using hX
  have hYs : ‖(Y : ℂ)‖ ≤ 1 := by rwa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hY]
  have hμ : 0 < μ := by dsimp [μ]; positivity
  have hb : 0 < b := div_pos (mul_pos hμ hY) hv
  have hs₁ : s ≤ 1 := by linarith
  have hq : s^h ≤ s := by
    simpa only [pow_one] using pow_le_pow_of_le_one hs.le hs₁ (show 1 ≤ h by omega)
  have hq₂ : s^2 ≤ s := by nlinarith
  have hbUp : b ≤ B*s := by
    calc
      _ ≤ μ*1/vStar := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hY₁ hμ.le) hv.le
      _ = B*s^h := by dsimp [μ,B]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hq hB.le
  have htUp : |t s| ≤ Mt*s := by
    have ht := hsT.2
    rw [abs_of_pos hs] at ht
    exact ht.trans (mul_le_mul_of_nonneg_left hq₂ hMt)
  have htb : |t s|+|b| ≤ (Mt+B)*s := by rw [abs_of_pos hb]; linarith
  obtain ⟨ha₀,hd₀,ha,hd,hza,hzd⟩ := responseGrowth_offsets (t s) μ vStar Y (htb.trans hsSmall)
  have hza' : ‖a⁻¹-1‖ ≤ Z*s := hza.trans (by dsimp [Z]; linarith)
  have hzd' : ‖d⁻¹-1‖ ≤ Z*s := hzd.trans (by dsimp [Z]; linarith)
  let K := Kbar/Y
  have hKY : Kbar ≤ K := (le_div_iff₀ hY).mpr
    (mul_le_of_le_one_right (zero_le_one.trans hKbar) hY₁)
  have hK : 1 ≤ K := hKbar.trans hKY
  let σ := F'*(μ*s^2+s*b+b^2)
  have hσ : 0 ≤ σ := by dsimp [σ,F']; positivity
  have hErr := hError μ s Y hμ hsμ hs hcut
  have hErr' : K*σ/(C/4) ≤ b/32 := by
    have heq : 32*(K*σ/(C/4))/b =
        Q*((μ*s^2+s*|b| +|b| ^2)/Y/(μ*Y)) := by
      rw [abs_of_pos hb]
      dsimp [K,σ,Q,b]
      field_simp
      <;> ring
    have ht : 32*(K*σ/(C/4))/b ≤ 1/4 := heq.trans_le hErr
    have ht' := (div_le_iff₀ hb).mp ht
    linarith
  obtain ⟨iPlus,iMinus,hi,hOrd,hsW'⟩ := hsW
  have hγ₁ : b ≤ 1 := hbUp.trans ((show B*s ≤ (Mt+B)*s by
    nlinarith only [mul_nonneg hMt hs.le]).trans hsSmall)
  have he : ((e s+μ*X : ℝ) : ℂ) = E := by dsimp [E]; push_cast; rfl
  let rm := responseRatio (X : ℂ) (Y : ℂ) (ε : ℂ) false
  let rp := responseRatio (X : ℂ) (Y : ℂ) (ε : ℂ) true
  let fm := responseLiftCoefficients w C s y φ R h u v (t s : ℂ) E rm iPlus iMinus
  let fp := responseLiftCoefficients w C s y φ R h u v (t s : ℂ) E rp iPlus iMinus
  let Wm (j : ℤ) := harmonicWave w R h tm j fm
  let Wp (j : ℤ) := harmonicWave w R h tp j fp
  let Um (j : ℤ) := Wm j / complexCarrier tm j
  let Up (j : ℤ) := Wp j / complexCarrier tp j
  let ρ := Reflection.phase ((m : ℝ)*φ)
  let β := fun j => bondAt α C s φ u v j
  let vRow := fun j => eastwardSiteEnergy α (restoringHops C D x y s) (φ : 𝕋) j
  have hm := hsW' (X : ℂ) (Y : ℂ) φ false hXs hYs hXY
  have hp := hsW' (X : ℂ) (Y : ℂ) φ true hXs hYs hXY
  have hξm : ‖tm-(t s : ℂ)‖ = b := by
    have hEq : tm-(t s : ℂ) = -(Complex.I*(b : ℂ)) := by
      dsimp [tm,b,responseOffset]
      push_cast
      ring
    rw [hEq,norm_neg,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb]
  have hξp : ‖tp-(t s : ℂ)‖ = b := by
    have hEq : tp-(t s : ℂ) = Complex.I*(b : ℂ) := by
      dsimp [tp,b,responseOffset]
      push_cast
      ring
    rw [hEq,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb]
  have hrescale : F*(s^(h+2)+s*b+b^2) ≤ σ := by
    let q := max 1 |A|⁻¹
    have hq1 : 1 ≤ q := le_max_left _ _
    have hqA : 1 ≤ q*|A| := by
      have hq := (le_max_right 1 |A|⁻¹ : |A|⁻¹ ≤ q)
      exact (inv_mul_cancel₀ hAn.ne').symm.le.trans (mul_le_mul_of_nonneg_right hq hAn.le)
    have hfirst : s^(h+2) ≤ q*(μ*s^2) := by
      dsimp [μ]
      rw [pow_add]
      nlinarith only [mul_le_mul_of_nonneg_right hqA (show 0 ≤ s^h*s^2 by positivity)]
    have hsecond := mul_le_mul_of_nonneg_right hq1 (mul_nonneg hs.le hb.le)
    have hthird := mul_le_mul_of_nonneg_right hq1 (sq_nonneg b)
    dsimp [σ,F']
    nlinarith only [mul_le_mul_of_nonneg_left hfirst hF,
      mul_le_mul_of_nonneg_left hsecond hF,mul_le_mul_of_nonneg_left hthird hF]
  have hp_norm (r : ℂ) (l : ℤ) (hr : ‖r‖ ≤ 2) :
      ‖responseCarrier k ρ r l‖ ≤ 3 := by
    unfold responseCarrier
    apply (norm_add_le _ _).trans
    have hρ : ‖ρ‖ = 1 := phase_norm _
    rw [norm_mul,norm_mul,phase_norm ((l : ℝ)*k),phase_norm (-(l : ℝ)*k),
      hρ,one_mul,mul_one]
    linarith
  have harr : ‖rm‖ ≤ 2 ∧ ‖rp‖ ≤ 2 := by
    have ha := norm_sub_le (X : ℂ) (Complex.I*(Y : ℂ))
    have hb := norm_add_le (X : ℂ) (Complex.I*(Y : ℂ))
    rw [norm_mul,Complex.norm_I,one_mul] at ha hb
    constructor
    · dsimp [rm,responseRatio]
      rw [norm_mul,hεn,one_mul]
      exact ha.trans (by linarith)
    · dsimp [rp,responseRatio]
      rw [norm_mul,hεn,one_mul]
      exact hb.trans (by linarith)
  have hUm (j : ℤ) : ‖Um j‖ ≤ 3+P := by
    have h := norm_add_le (Um j-responseCarrier k ρ rm j) (responseCarrier k ρ rm j)
    rw [sub_add_cancel] at h
    exact h.trans (add_le_add ((hm j).1.trans (mul_le_of_le_one_right hP hs₁))
      (hp_norm rm j harr.1)) |>.trans_eq (by ring)
  have hUp (j : ℤ) : ‖Up j‖ ≤ 3+P := by
    have h := norm_add_le (Up j-responseCarrier k ρ rp j) (responseCarrier k ρ rp j)
    rw [sub_add_cancel] at h
    exact h.trans (add_le_add ((hp j).1.trans (mul_le_of_le_one_right hP hs₁))
      (hp_norm rp j harr.2)) |>.trans_eq (by ring)
  have hainv : ‖a⁻¹‖ ≤ 1+Z := by
    have h := norm_add_le (a⁻¹-1) (1 : ℂ)
    rw [sub_add_cancel,norm_one] at h
    linarith [hza',mul_le_of_le_one_right hZ hs₁]
  have hdinv : ‖d⁻¹‖ ≤ 1+Z := by
    have h := norm_add_le (d⁻¹-1) (1 : ℂ)
    rw [sub_add_cancel,norm_one] at h
    linarith [hzd',mul_le_of_le_one_right hZ hs₁]
  have hmat (j : ℤ) : ∃ B : M₂,
      normalizedResponseBasis Um Up a d j*B = 1 ∧
      B*normalizedResponseBasis Um Up a d j = 1 ∧
      ‖normalizedResponseBasis Um Up a d j‖ ≤ K ∧ ‖B‖ ≤ K := by
    let D₀ := 2*Y*Real.sin k
    have hD₀ : 0 < D₀ := by dsimp [D₀]; positivity
    have hd₀ := hsDet X Y hX hY.le hY₁ iPlus iMinus hi hOrd φ j
    have hd₁ : D₀ ≤ ‖(normalizedResponseBasis Um Up a d j).det‖ := by
      apply le_trans _ hd₀
      dsimp only [D₀]
      rw [abs_of_pos hsin]
      have hh := mul_le_mul_of_nonneg_left hsD hY.le
      nlinarith only [hh]
    have hb (i l : Fin 2) : ‖normalizedResponseBasis Um Up a d j i l‖ ≤ Wbar := by
      have hh : 3+P ≤ Wbar := by dsimp [Wbar]; nlinarith [mul_nonneg hZ hP]
      fin_cases i <;> fin_cases l
      · exact (hUm j).trans hh
      · exact (hUp j).trans hh
      · change ‖a⁻¹*Um (j-1)‖ ≤ Wbar
        rw [norm_mul]
        exact mul_le_mul hainv (hUm _) (norm_nonneg _) (by positivity)
      · change ‖d⁻¹*Up (j-1)‖ ≤ Wbar
        rw [norm_mul]
        exact mul_le_mul hdinv (hUp _) (norm_nonneg _) (by positivity)
    obtain ⟨B,hPB,hBP,hP,hI⟩ := matrix_inverse_from_det _ Wbar D₀ (by dsimp [Wbar]; positivity)
      hD₀ hd₁ hb
    refine ⟨B,hPB,hBP,hP.trans ?_,hI.trans ?_⟩
    · exact ((le_max_left _ _).trans (le_max_right _ _)).trans hKY
    · rw [show 16*Wbar/D₀ = (16*Wbar/(2*Real.sin k))/Y by dsimp [D₀]; field_simp <;> ring]
      exact div_le_div_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hY.le
  have hdist := reflected_margin_of_exact_basis α C D x y s φ (e s+μ*X) u v
    hC hD hx hs.le hsHalf hxu hpu a d Um Up b σ K (b/32) hσ ha₀ hd₀ ha hd hK (by positivity)
    hb hγ₁ (by linarith) hErr' hmat
    (by
      intro j
      rw [he]
      have h := response_demodulated_stencil β vRow E tm Wm j
      have hh := (hm j).2
      change ‖waveDefect β (fun j => (vRow j : ℂ)) E Wm j / complexCarrier tm j‖ ≤ _ at hh
      rw [hξm] at hh
      exact h ▸ hh.trans hrescale)
    (by
      intro j
      rw [he]
      have h := response_demodulated_stencil β vRow E tp Wp j
      have hh := (hp j).2
      change ‖waveDefect β (fun j => (vRow j : ℂ)) E Wp j / complexCarrier tp j‖ ≤ _ at hh
      rw [hξp] at hh
      exact h ▸ hh.trans hrescale)
  intro hq
  have hh := hdist (e s+μ*X) hq
  rw [sub_self,abs_zero] at hh
  exact (not_lt_of_ge hh) (by positivity)

end ExtendedHarper
