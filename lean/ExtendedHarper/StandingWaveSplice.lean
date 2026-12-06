import ExtendedHarper.StandingWaveEnvelopes

/-! The exact spatial splice at the site where the unit force is placed.
The uncorrected column is made out of the left and right decaying waves,
in the same normalization and with the same jump as in the manuscript. -/

noncomputable section

namespace ExtendedHarper

open scoped ComplexConjugate

def shiftedEnvelope (γ : ℝ) (p : ℤ) (f : ℤ → ℂ) (q : ℂ) (j : ℤ) : ℂ :=
  (Real.exp (γ*((j-p : ℤ) : ℝ)) : ℂ)*f j*q

def splicedStandingWave (γ : ℝ) (X Y : ℤ → ℂ) (p j : ℤ) : ℂ :=
  if j ≤ p then shiftedEnvelope γ p X (Y p) j else shiftedEnvelope (-γ) p Y (X p) j

def spliceForce (α : ℝ) (t : Hoppings) (γ : ℝ) (X Y : ℤ → ℂ) (p : ℤ) : ℂ :=
  diagonalBond α t 0 p *
    ((Real.exp γ : ℂ)*X (p+1)*Y p - (Real.exp (-γ) : ℂ)*X p*Y (p+1))

def envelopeDefect (α : ℝ) (t : Hoppings) (E γ : ℝ) (f : ℤ → ℂ) (j : ℤ) : ℂ :=
  (E : ℂ)*f j - diagonalRowAction α t 0 f j -
    (γ : ℂ)*rowSkew α t f j - envelopeQuadratic α t γ f j

theorem shiftedEnvelope_center (γ : ℝ) (p : ℤ) (f : ℤ → ℂ) (q : ℂ) :
    shiftedEnvelope γ p f q p = f p*q := by simp [shiftedEnvelope]

theorem splice_eq_left (γ : ℝ) (X Y : ℤ → ℂ) (p j : ℤ) (hj : j ≤ p) :
    splicedStandingWave γ X Y p j = shiftedEnvelope γ p X (Y p) j :=
  ite_eq_left hj

theorem splice_eq_right (γ : ℝ) (X Y : ℤ → ℂ) (p j : ℤ) (hj : p ≤ j) :
    splicedStandingWave γ X Y p j = shiftedEnvelope (-γ) p Y (X p) j := by
  by_cases hj' : j ≤ p
  · have : p = j := le_antisymm hj hj'
    subst j
    rw [splice_eq_left _ _ _ _ _ le_rfl,shiftedEnvelope_center,shiftedEnvelope_center,mul_comm]
  · exact ite_eq_right hj'

private theorem diagonalRowAction_mul_right (α : ℝ) (t : Hoppings) (f : ℤ → ℂ) (q : ℂ) (j : ℤ) :
    diagonalRowAction α t 0 (fun i => f i*q) j = diagonalRowAction α t 0 f j*q := by
  unfold diagonalRowAction
  ring

theorem shiftedEnvelope_residual (α : ℝ) (t : Hoppings) (E γ : ℝ) (f : ℤ → ℂ)
    (p j : ℤ) (q : ℂ) :
    (E : ℂ)*shiftedEnvelope γ p f q j -
      diagonalRowAction α t 0 (shiftedEnvelope γ p f q) j =
        shiftedEnvelope γ p (envelopeDefect α t E γ f) q j := by
  let c := (Real.exp (-γ*(p : ℝ)) : ℂ)*q
  have he (i : ℤ) : (Real.exp (γ*((i-p : ℤ) : ℝ)) : ℂ) =
      (Real.exp (γ*(i : ℝ)) : ℂ)*(Real.exp (-γ*(p : ℝ)) : ℂ) := by
    rw [show γ*((i-p : ℤ) : ℝ) = γ*(i : ℝ)+(-γ*(p : ℝ)) by push_cast; ring,Real.exp_add]
    push_cast
    rfl
  have hF (g : ℤ → ℂ) : shiftedEnvelope γ p g q = fun i => envelope γ g i*c := by
    funext i
    rw [shiftedEnvelope,he]
    unfold envelope c
    ring
  rw [hF,hF,diagonalRowAction_mul_right]
  have hr := row_envelope_exact α t γ E f j
  unfold envelopeDefect
  change (E : ℂ)*(envelope γ f j*c) - diagonalRowAction α t 0 (envelope γ f) j*c =
    ((Real.exp (γ*(j : ℝ)) : ℂ)*_) * c
  have hh := congrArg (fun u : ℂ => -u*c) hr
  dsimp [envelope] at hh ⊢
  linear_combination hh

/-- Exact defect of the patched wave. At the join only the higher
neighbour changes, and the change in E-J is the printed W_p. -/
theorem splicedStandingWave_residual (α : ℝ) (t : Hoppings) (E γ : ℝ)
    (X Y : ℤ → ℂ) (p j : ℤ) :
    (E : ℂ)*splicedStandingWave γ X Y p j -
      diagonalRowAction α t 0 (splicedStandingWave γ X Y p) j =
        (if j = p then spliceForce α t γ X Y p else 0) +
          if j ≤ p then shiftedEnvelope γ p (envelopeDefect α t E γ X) (Y p) j
          else shiftedEnvelope (-γ) p (envelopeDefect α t E (-γ) Y) (X p) j := by
  by_cases hlt : j < p
  · rw [ite_eq_right hlt.ne,zero_add,ite_eq_left hlt.le,
      ← shiftedEnvelope_residual]
    unfold diagonalRowAction
    rw [splice_eq_left _ _ _ _ _ hlt.le,splice_eq_left _ _ _ _ _ (by omega : j-1 ≤ p),
      splice_eq_left _ _ _ _ _ (by omega : j+1 ≤ p)]
  · by_cases hgt : p < j
    · rw [ite_eq_right hgt.ne',zero_add,ite_eq_right hgt.not_ge,
        ← shiftedEnvelope_residual]
      unfold diagonalRowAction
      rw [splice_eq_right _ _ _ _ _ hgt.le,splice_eq_right _ _ _ _ _ (by omega : p ≤ j-1),
        splice_eq_right _ _ _ _ _ (by omega : p ≤ j+1)]
    · have hj : j = p := by omega
      subst j
      rw [ite_eq_left rfl,ite_eq_left le_rfl,← shiftedEnvelope_residual]
      unfold diagonalRowAction
      rw [splice_eq_left _ _ _ _ _ le_rfl,splice_eq_left _ _ _ _ _ (by omega : p-1 ≤ p),
        splice_eq_right _ _ _ _ _ (by omega : p ≤ p+1)]
      unfold spliceForce
      have hX : shiftedEnvelope γ p X (Y p) (p+1) = (Real.exp γ : ℂ)*X (p+1)*Y p := by
        simp [shiftedEnvelope,show p+1-p = (1:ℤ) by ring]
      have hY : shiftedEnvelope (-γ) p Y (X p) (p+1) = (Real.exp (-γ) : ℂ)*Y (p+1)*X p := by
        simp [shiftedEnvelope,show p+1-p = (1:ℤ) by ring]
      rw [hX,hY]
      ring

#print axioms splicedStandingWave_residual

def approximateGreen (α : ℝ) (t : Hoppings) (γ : ℝ) (X Y : ℤ → ℂ) (j p : ℤ) : ℂ :=
  splicedStandingWave γ X Y p j / spliceForce α t γ X Y p

theorem splicedStandingWave_eq_exp_min_max (γ : ℝ) (X Y : ℤ → ℂ) (j p : ℤ) :
    splicedStandingWave γ X Y p j =
      (Real.exp (-γ*|((j-p : ℤ) : ℝ)|) : ℂ) * X (min j p) * Y (max j p) := by
  by_cases hj : j ≤ p
  · rw [splice_eq_left _ _ _ _ _ hj,min_eq_left hj,max_eq_right hj]
    unfold shiftedEnvelope
    have hh : ((j-p : ℤ) : ℝ) ≤ 0 := by exact_mod_cast sub_nonpos.mpr hj
    rw [abs_of_nonpos hh]
    rw [show -γ * -((j-p : ℤ) : ℝ) = γ*((j-p : ℤ) : ℝ) by ring]
  · have hp := le_of_lt (lt_of_not_ge hj)
    rw [splice_eq_right _ _ _ _ _ hp,min_eq_right hp,max_eq_left hp]
    unfold shiftedEnvelope
    have hh : 0 ≤ ((j-p : ℤ) : ℝ) := by exact_mod_cast sub_nonneg.mpr hp
    rw [abs_of_nonneg hh]
    ring

/-- Quantitative row-action defect of the actual unit-force kernel,
before summing the exponential in either index. -/
theorem approximateGreen_entry_error (α : ℝ) (t : Hoppings) (E γ : ℝ)
    (X Y : ℤ → ℂ) (D M : ℝ) (hD : 0 ≤ D) (_hM : 0 ≤ M)
    (hX : ∀ j, ‖X j‖ ≤ M) (hY : ∀ j, ‖Y j‖ ≤ M)
    (hrX : ∀ j, ‖envelopeDefect α t E γ X j‖ ≤ D)
    (hrY : ∀ j, ‖envelopeDefect α t E (-γ) Y j‖ ≤ D)
    (j p : ℤ) (hW : spliceForce α t γ X Y p ≠ 0) :
    ‖(E : ℂ)*approximateGreen α t γ X Y j p -
        diagonalRowAction α t 0 (fun i => approximateGreen α t γ X Y i p) j -
        (if j = p then (1 : ℂ) else 0)‖ ≤
      Real.exp (-γ*|((j-p : ℤ) : ℝ)|)*(D*M/‖spliceForce α t γ X Y p‖) := by
  let W := spliceForce α t γ X Y p
  have hf : (fun i => approximateGreen α t γ X Y i p) =
      fun i => splicedStandingWave γ X Y p i*W⁻¹ := by funext i; rfl
  rw [hf,diagonalRowAction_mul_right]
  change ‖(E : ℂ)*(splicedStandingWave γ X Y p j*W⁻¹) -
      diagonalRowAction α t 0 (splicedStandingWave γ X Y p) j*W⁻¹ -
      (if j = p then (1 : ℂ) else 0)‖ ≤ _
  rw [show ∀ a b c d : ℂ, a*(b*d)-c*d=(a*b-c)*d by intros; ring,
    splicedStandingWave_residual]
  have hcancel : (if j = p then W else 0)*W⁻¹ = (if j = p then 1 else 0) := by
    split_ifs <;> simp [W,hW]
  change ‖((if j = p then W else 0) + _) * W⁻¹ - _‖ ≤ _
  rw [add_mul,hcancel,add_sub_cancel_left]
  have hcoef (a : ℝ) (f : ℤ → ℂ) (z : ℂ)
      (ha : a*((j-p : ℤ) : ℝ) = -γ*|((j-p : ℤ) : ℝ)|) (hf' : ‖f j‖ ≤ D) (hz : ‖z‖ ≤ M) :
      ‖shiftedEnvelope a p f z j*W⁻¹‖ ≤ Real.exp (-γ*|((j-p : ℤ) : ℝ)|)*(D*M/‖W‖) := by
    simp only [shiftedEnvelope,ha,norm_mul,Complex.norm_real,Real.norm_eq_abs,Real.abs_exp,norm_inv]
    have h0 : 0 ≤ Real.exp (-γ*|((j-p : ℤ) : ℝ)|) := (Real.exp_pos _).le
    have ht := mul_le_mul (mul_le_mul_of_nonneg_left hf' h0) hz (by positivity) (by positivity)
    exact (mul_le_mul_of_nonneg_right ht (inv_nonneg.mpr (norm_nonneg W))).trans_eq (by ring)
  split_ifs with hj
  · have hh : ((j-p : ℤ) : ℝ) ≤ 0 := by exact_mod_cast sub_nonpos.mpr hj
    exact hcoef γ _ _ (by rw [abs_of_nonpos hh]; ring) (hrX j) (hY p)
  · have hh : 0 ≤ ((j-p : ℤ) : ℝ) := by exact_mod_cast sub_nonneg.mpr (le_of_lt (lt_of_not_ge hj))
    exact hcoef (-γ) _ _ (by rw [abs_of_nonneg hh]) (hrY j) (hX p)

#print axioms splicedStandingWave_eq_exp_min_max
#print axioms approximateGreen_entry_error

def mixedLeft (a b ε : ℝ) (f g : ℤ → ℂ) (j : ℤ) : ℂ :=
  (a : ℂ)*f j + ((ε*b : ℝ) : ℂ)*g j

def mixedRight (a b ε : ℝ) (f g : ℤ → ℂ) (j : ℤ) : ℂ :=
  (a : ℂ)*f j - ((ε*b : ℝ) : ℂ)*g j

def standingWaveWronskian (f g : ℤ → ℂ) (p : ℤ) : ℂ :=
  g (p+1)*f p - f (p+1)*g p

/-- The unweighted splice difference has exactly the signed
Wronskian and the two mixture factors. -/
theorem mixedWronskian (a b ε : ℝ) (f g : ℤ → ℂ) (p : ℤ) :
    mixedLeft a b ε f g (p+1)*mixedRight a b ε f g p -
        mixedLeft a b ε f g p*mixedRight a b ε f g (p+1) =
      ((2*ε*a*b : ℝ) : ℂ)*standingWaveWronskian f g p := by
  unfold mixedLeft mixedRight standingWaveWronskian
  push_cast
  ring

theorem freeWronskian (k : ℝ) (p : ℤ) :
    standingWaveWronskian (freeStandingWave true k) (freeStandingWave false k) p =
      -(Real.sin k : ℂ) := by
  have ht : k*((p+1:ℤ) : ℝ) = k*(p : ℝ)+k := by push_cast; ring
  have hsum : (Real.cos (k*(p:ℝ)) : ℂ)^2 + (Real.sin (k*(p:ℝ)) : ℂ)^2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (k*(p:ℝ))
  simp only [standingWaveWronskian,freeStandingWave,ite_true,Bool.false_eq_true,ite_false,
    ht,Real.sin_add,Real.cos_add,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_mul]
  linear_combination -(Real.sin k : ℂ)*hsum

theorem standingWaveWronskian_error (k : ℝ) (f g : ℤ → ℂ) (δ : ℝ)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (hf : ∀ j, ‖f j-freeStandingWave true k j‖ ≤ δ)
    (hg : ∀ j, ‖g j-freeStandingWave false k j‖ ≤ δ) (p : ℤ) :
    ‖standingWaveWronskian f g p+(Real.sin k : ℂ)‖ ≤ 6*δ := by
  let F := freeStandingWave true k
  let G := freeStandingWave false k
  have hF (j : ℤ) : ‖F j‖ ≤ 1 := by
    simpa only [F,freeStandingWave,ite_true,Complex.norm_real,Real.norm_eq_abs]
      using Real.abs_cos_le_one (k*(j:ℝ))
  have hG (j : ℤ) : ‖G j‖ ≤ 1 := by
    simpa only [G,freeStandingWave,ite_false,Bool.false_eq_true,norm_neg,Complex.norm_real,Real.norm_eq_abs]
      using Real.abs_sin_le_one (k*(j:ℝ))
  have hnorm (u v : ℂ) (hvu : ‖v‖ ≤ 1) (hclose : ‖u-v‖ ≤ δ) : ‖u‖ ≤ 2 := by
    have h := norm_add_le (u-v) v
    rw [sub_add_cancel] at h
    linarith only [h,hvu,hclose,hδ']
  have hprod (u v U V : ℂ) (hu : ‖u-U‖ ≤ δ) (hv : ‖v-V‖ ≤ δ)
      (hU : ‖U‖ ≤ 1) (hV : ‖V‖ ≤ 1) : ‖u*v-U*V‖ ≤ 3*δ := by
    rw [show u*v-U*V = u*(v-V)+(u-U)*V by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul]
    have h₁ := mul_le_mul (hnorm u U hU hu) hv (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
    have h₂ := mul_le_mul hu hV (norm_nonneg _) hδ
    linarith only [h₁,h₂]
  have hW : standingWaveWronskian F G p = -(Real.sin k : ℂ) := freeWronskian k p
  rw [show (Real.sin k : ℂ) = -standingWaveWronskian F G p by rw [hW,neg_neg]]
  rw [show standingWaveWronskian f g p + -standingWaveWronskian F G p =
    (g (p+1)*f p-G (p+1)*F p) - (f (p+1)*g p-F (p+1)*G p) by
    unfold standingWaveWronskian; ring]
  exact (norm_sub_le _ _).trans ((add_le_add
    (hprod _ _ _ _ (hg _) (hf _) (hG _) (hF _)) (hprod _ _ _ _ (hf _) (hg _) (hF _) (hG _))).trans_eq
    (by ring))

#print axioms mixedWronskian
#print axioms standingWaveWronskian_error

def linearStandingMixture (a z : ℝ) (f g : ℤ → ℂ) (j : ℤ) : ℂ :=
  (a : ℂ)*f j+(z : ℂ)*g j

theorem envelopeDefect_mixture_exact (α : ℝ) (t : Hoppings) (E Ef Eg γ v a z : ℝ)
    (f g : ℤ → ℂ) (j : ℤ)
    (h₁ : (Ef-E)*a-γ*v*z = 0) (h₂ : γ*v*a+(Eg-E)*z = 0) :
    let X := linearStandingMixture a z f g
    envelopeDefect α t E γ X j =
      -(a : ℂ)*(diagonalRowAction α t 0 f j-(Ef : ℂ)*f j) -
      (z : ℂ)*(diagonalRowAction α t 0 g j-(Eg : ℂ)*g j) -
      (γ : ℂ)*((a : ℂ)*(rowSkew α t f j-(v : ℂ)*g j) +
        (z : ℂ)*(rowSkew α t g j+(v : ℂ)*f j)) -
      envelopeQuadratic α t γ X j := by
  have hc₁ : ((Ef-E)*a-γ*v*z : ℝ) = 0 := h₁
  have hc₂ : (γ*v*a+(Eg-E)*z : ℝ) = 0 := h₂
  have h₁' := congrArg (fun x : ℝ => (x : ℂ)) hc₁
  have h₂' := congrArg (fun x : ℝ => (x : ℂ)) hc₂
  push_cast at h₁' h₂'
  dsimp only
  unfold envelopeDefect
  unfold diagonalRowAction rowSkew linearStandingMixture
  linear_combination -f j*h₁' - g j*h₂'

/-- The envelope defect is bounded by the sum of exactly three
contributions: the two standing errors, γ times the skew errors,
and the quadratic exponential Taylor term. -/
theorem envelopeDefect_mixture_norm (α : ℝ) (t : Hoppings)
    (E Ef Eg γ v a z : ℝ) (f g : ℤ → ℂ) (j : ℤ)
    (B M η δ : ℝ) (hB : 0 ≤ B) (hM : 0 ≤ M) (_hη : 0 ≤ η) (_hδ : 0 ≤ δ)
    (hγ : |γ| ≤ 1) (ha : |a| ≤ 1) (hz : |z| ≤ 1)
    (hb : ∀ i, ‖diagonalBond α t 0 i‖ ≤ B)
    (hf : ∀ i, ‖f i‖ ≤ M) (hg : ∀ i, ‖g i‖ ≤ M)
    (hfη : ‖diagonalRowAction α t 0 f j-(Ef : ℂ)*f j‖ ≤ η)
    (hgη : ‖diagonalRowAction α t 0 g j-(Eg : ℂ)*g j‖ ≤ η)
    (hfδ : ‖rowSkew α t f j-(v : ℂ)*g j‖ ≤ δ)
    (hgδ : ‖rowSkew α t g j+(v : ℂ)*f j‖ ≤ δ)
    (h₁ : (Ef-E)*a-γ*v*z = 0) (h₂ : γ*v*a+(Eg-E)*z = 0) :
    ‖envelopeDefect α t E γ (linearStandingMixture a z f g) j‖ ≤ 2*η+2*|γ| * δ+4*B*M*γ^2 := by
  have hmix (i : ℤ) : ‖linearStandingMixture a z f g i‖ ≤ 2*M := by
    unfold linearStandingMixture
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
    exact (add_le_add (mul_le_mul ha (hf i) (norm_nonneg _) (by norm_num))
      (mul_le_mul hz (hg i) (norm_nonneg _) (by norm_num))).trans_eq (by ring)
  have hQ := envelopeQuadratic_norm α t γ (linearStandingMixture a z f g) j B (2*M)
    hB (by positivity) hγ hb hmix
  rw [envelopeDefect_mixture_exact α t E Ef Eg γ v a z f g j h₁ h₂]
  apply (norm_sub_le _ _).trans
  apply add_le_add _ (hQ.trans_eq (by ring))
  apply (norm_sub_le _ _).trans
  apply add_le_add
  · apply (norm_sub_le _ _).trans
    simp only [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs]
    have h₁' := mul_le_mul ha hfη (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
    have h₂' := mul_le_mul hz hgη (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
    linarith only [h₁',h₂']
  · simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    calc
      _ ≤ |γ| * (‖(a : ℂ)*(rowSkew α t f j-(v : ℂ)*g j)‖ +
          ‖(z : ℂ)*(rowSkew α t g j+(v : ℂ)*f j)‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (abs_nonneg _)
      _ ≤ |γ| * (1*δ+1*δ) := by
        simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul ha hfδ (norm_nonneg _) (by norm_num))
            (mul_le_mul hz hgδ (norm_nonneg _) (by norm_num))) (abs_nonneg _)
      _ = _ := by ring

#print axioms envelopeDefect_mixture_exact
#print axioms envelopeDefect_mixture_norm

theorem mixProduct (df dg : ℝ) (hf : 0 < df) (hg : 0 < dg) :
    leftMixA df dg * leftMixB df dg = Real.sqrt (df*dg)/(df+dg) := by
  unfold leftMixA leftMixB
  rw [Real.sqrt_div hg.le,Real.sqrt_div hf.le,div_mul_div_comm,← sq,Real.sq_sqrt (by positivity),
    ← Real.sqrt_mul hg.le,mul_comm df dg]

theorem envelopeDecay_over_mixProduct (v df dg : ℝ) (hv : 0 < v) (hf : 0 < df) (hg : 0 < dg) :
    envelopeDecay v df dg / (leftMixA df dg*leftMixB df dg) = (df+dg)/v := by
  rw [mixProduct df dg hf hg,envelopeDecay]
  have h : Real.sqrt (df*dg) ≠ 0 := (Real.sqrt_pos.2 (mul_pos hf hg)).ne'
  field_simp

theorem mixWeights_bounds (df dg : ℝ) (hf : 0 < df) (hg : 0 < dg) :
    0 < leftMixA df dg ∧ leftMixA df dg ≤ 1 ∧
      0 < leftMixB df dg ∧ leftMixB df dg ≤ 1 := by
  unfold leftMixA leftMixB
  have hD : 0 < df+dg := add_pos hf hg
  exact ⟨Real.sqrt_pos.2 (div_pos hg hD),
    (Real.sqrt_le_sqrt (div_le_one₀ hD |>.mpr (by linarith))).trans_eq Real.sqrt_one,
    Real.sqrt_pos.2 (div_pos hf hD),
    (Real.sqrt_le_sqrt (div_le_one₀ hD |>.mpr (by linarith))).trans_eq Real.sqrt_one⟩

/-- Quantitative comparison of the actual weighted jump with the
manuscript's signed leading Wronskian, before dividing by a*b. -/
theorem spliceForce_leading_bound (α : ℝ) (t : Hoppings) (C k γ a b ε : ℝ)
    (f g : ℤ → ℂ) (p : ℤ) (B M ρ δ : ℝ)
    (hB : 0 ≤ B) (hM : 0 ≤ M) (hρ : 0 ≤ ρ) (_hδ : 0 ≤ δ)
    (hγ : |γ| ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (hε : |ε| = 1)
    (hb₀ : ‖diagonalBond α t 0 p‖ ≤ B)
    (hb₁ : ‖diagonalBond α t 0 p-(C : ℂ)‖ ≤ ρ)
    (hW : ‖standingWaveWronskian f g p+(Real.sin k : ℂ)‖ ≤ δ)
    (hX : ∀ j, ‖mixedLeft a b ε f g j‖ ≤ M)
    (hY : ∀ j, ‖mixedRight a b ε f g j‖ ≤ M) :
    ‖spliceForce α t γ (mixedLeft a b ε f g) (mixedRight a b ε f g) p -
      ((-(ε*carrierVelocity C k)*a*b : ℝ) : ℂ)‖ ≤
      4*B*M^2*|γ| + 2*a*b*(ρ*(1+δ)+|C| *δ) := by
  let X := mixedLeft a b ε f g
  let Y := mixedRight a b ε f g
  let Bp := diagonalBond α t 0 p
  let Q := X (p+1)*Y p-X p*Y (p+1)
  let Δ := (((Real.exp γ-1 : ℝ) : ℂ)*X (p+1)*Y p -
    ((Real.exp (-γ)-1 : ℝ) : ℂ)*X p*Y (p+1))
  let P := (2*ε*a*b : ℝ)
  let W := standingWaveWronskian f g p
  have hQ : Q = (P : ℂ)*W := mixedWronskian a b ε f g p
  have hP : |P| = 2*a*b := by
    simp only [P,abs_mul,hε,abs_of_nonneg ha,abs_of_nonneg hb,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]; ring
  have hΔ : ‖Δ‖ ≤ 4*M^2*|γ| := by
    have hExpPos := Real.abs_exp_sub_one_le hγ
    have hExpNeg : |Real.exp (-γ)-1| ≤ 2*|γ| := by
      simpa only [abs_neg] using Real.abs_exp_sub_one_le (x := -γ) (by simpa only [abs_neg] using hγ)
    unfold Δ
    apply (norm_sub_le _ _).trans
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (add_le_add
      (mul_le_mul (mul_le_mul hExpPos (hX _) (norm_nonneg _) (by positivity)) (hY _) (by positivity) (by positivity))
      (mul_le_mul (mul_le_mul hExpNeg (hX _) (norm_nonneg _) (by positivity)) (hY _) (by positivity) (by positivity))).trans_eq
        (by ring)
  have hw : ‖W‖ ≤ 1+δ := by
    have ht := norm_sub_le (W+(Real.sin k : ℂ)) (Real.sin k : ℂ)
    rw [add_sub_cancel_right,Complex.norm_real,Real.norm_eq_abs] at ht
    have hsin := Real.abs_sin_le_one k
    linarith only [ht,hW,hsin]
  have hQ' : ‖Q‖ ≤ (2*a*b)*(1+δ) := by
    rw [hQ,norm_mul,Complex.norm_real,Real.norm_eq_abs,hP]
    exact mul_le_mul_of_nonneg_left hw (by positivity)
  have he : spliceForce α t γ X Y p - ((-(ε*carrierVelocity C k)*a*b : ℝ) : ℂ) =
      Bp*Δ + (Bp-(C : ℂ))*Q + (C : ℂ)*(P : ℂ)*(W+(Real.sin k : ℂ)) := by
    unfold spliceForce
    change Bp*(_-_) - _ = _
    unfold Δ carrierVelocity Q P
    unfold Q P at hQ
    push_cast at hQ ⊢
    linear_combination (C : ℂ)*hQ
  change ‖spliceForce α t γ X Y p - _‖ ≤ _
  rw [he]
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_add_le _ _) (le_refl _)).trans
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,hP]
  exact (add_le_add
    (add_le_add (mul_le_mul hb₀ hΔ (by positivity) hB) (mul_le_mul hb₁ hQ' (norm_nonneg _) hρ))
    (mul_le_mul_of_nonneg_left hW (by positivity))).trans_eq (by ring)

#print axioms spliceForce_leading_bound

theorem mix_product_decay_bounds (v df dg : ℝ) (hv : 0 < v) (hf : 0 < df) (hg : 0 < dg) :
    let a := leftMixA df dg
    let b := leftMixB df dg
    let γ := envelopeDecay v df dg
    let d := min df dg
    let D := df+dg
    d/(2*v) ≤ a*b*γ ∧ (a*b)⁻¹ ≤ Real.sqrt (2*D/d) := by
  dsimp only
  let d := min df dg
  let D := df+dg
  let A := leftMixA df dg*leftMixB df dg
  let γ := envelopeDecay v df dg
  change d/(2*v) ≤ A*γ ∧ A⁻¹ ≤ Real.sqrt (2*D/d)
  have hd : 0 < d := lt_min hf hg
  have hD : 0 < D := add_pos hf hg
  have hdg : d*D ≤ 2*(df*dg) := by
    unfold d D
    rcases le_total df dg with h|h
    · rw [min_eq_left h]
      nlinarith [mul_nonneg hf.le (sub_nonneg.mpr h)]
    · rw [min_eq_right h]
      nlinarith [mul_nonneg hg.le (sub_nonneg.mpr h)]
  have hprod : A = Real.sqrt (df*dg)/D := mixProduct df dg hf hg
  have hsq := Real.sq_sqrt (show 0 ≤ df*dg by positivity)
  constructor
  · rw [hprod,show γ = Real.sqrt (df*dg)/v from rfl,div_mul_div_comm,← sq,hsq]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    calc
      d*(D*v) = d*D*v := by ring
      _ ≤ (2*(df*dg))*v := mul_le_mul_of_nonneg_right hdg hv.le
      _ = _ := by ring
  · rw [hprod,inv_div]
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    rw [div_pow,hsq]
    apply (div_le_div_iff₀ (by positivity) hd).mpr
    calc
      D^2*d = (d*D)*D := by ring
      _ ≤ (2*(df*dg))*D := mul_le_mul_of_nonneg_right hdg hD.le
      _ = _ := by ring

theorem envelopeDecay_le_separation (v df dg : ℝ) (hv : 0 < v) (hf : 0 < df) (hg : 0 < dg) :
    envelopeDecay v df dg ≤ (df+dg)/(2*v) := by
  unfold envelopeDecay
  rw [show (df+dg)/(2*v) = ((df+dg)/2)/v by ring]
  apply div_le_div_of_nonneg_right _ hv.le
  apply (Real.sqrt_le_left (by positivity)).mpr
  nlinarith [sq_nonneg (df-dg)]

#print axioms mix_product_decay_bounds

end ExtendedHarper
