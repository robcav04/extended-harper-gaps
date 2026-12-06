import ExtendedHarper.PeriodicJacobiTwist

/-! Removing the complex bond phases on one period changes only
the boundary wrap, by a fixed unit-modulus factor. -/

noncomputable section
namespace ExtendedHarper
open scoped Matrix ComplexConjugate

theorem bondGauge_translate (β : ℤ → ℂ) (q : ℕ) (hp : Function.Periodic β (q : ℤ)) (j : ℤ) :
    bondGauge β (j+(q : ℤ)) = bondGauge β (q : ℤ)*bondGauge β j := by
  have hunit (k : ℤ) : bondUnit β (k+(q : ℤ)) = bondUnit β k := by
    unfold bondUnit
    rw [hp k]
  induction j using Int.inductionOn' (b := 0) with
  | zero => simp [bondGauge_zero]
  | succ k _ ih =>
    rw [show k+1+(q : ℤ) = (k+(q : ℤ))+1 by ring,bondGauge_succ,bondGauge_succ β k,
      hunit,ih,mul_assoc]
  | pred k _ ih =>
    have he : ((k-1)+(q : ℤ))+1 = k+(q : ℤ) := by ring
    have ht := bondGauge_succ β (k-1+(q : ℤ))
    have hrec : bondGauge β k = bondGauge β (k-1)*bondUnit β (k-1) := by
      simpa using bondGauge_succ β (k-1)
    rw [he,hunit,ih,hrec] at ht
    have hunit' : bondUnit β (k-1) ≠ 0 := by rw [← norm_ne_zero_iff,bondUnit_norm]; exact one_ne_zero
    apply mul_right_cancel₀ hunit'
    rw [← mul_assoc] at ht
    exact ht.symm

theorem bondGauge_translate_mul (β : ℤ → ℂ) (q : ℕ) (hp : Function.Periodic β (q : ℤ)) (j d : ℤ) :
    bondGauge β (j+d*(q : ℤ)) = (bondGauge β (q : ℤ))^d*bondGauge β j := by
  let g := bondGauge β (q : ℤ)
  have hg : g ≠ 0 := by unfold g; rw [← norm_ne_zero_iff,bondGauge_norm]; exact one_ne_zero
  change bondGauge β (j+d*(q : ℤ)) = g^d*bondGauge β j
  induction d using Int.inductionOn' (b := 0) with
  | zero => simp
  | succ k _ ih =>
    rw [show j+(k+1)*(q : ℤ) = (j+k*(q : ℤ))+(q : ℤ) by ring,
      bondGauge_translate β q hp,ih,zpow_add₀ hg,zpow_one]
    unfold g
    ring
  | pred k _ ih =>
    have hh := bondGauge_translate β q hp (j+(k-1)*(q : ℤ))
    rw [show j+(k-1)*(q : ℤ)+(q : ℤ) = j+k*(q : ℤ) by ring,ih] at hh
    apply mul_left_cancel₀ hg
    rw [← hh]
    have hpow : g * g^(k-1) = g^k := by
      calc
        g * g^(k-1) = g^(1 : ℤ) * g^(k-1) := by rw [zpow_one]
        _ = g^k := by rw [← zpow_add₀ hg,show 1+(k-1) = k by ring]
    rw [← mul_assoc,hpow]

private theorem twistedSequence_bondGauge (q : ℕ) (hq : 0 < q) (β : ℤ → ℂ)
    (hp : Function.Periodic β (q : ℤ)) (w : ℂ) (f : Fin q → ℂ) (j : ℤ) :
    twistedSequence q hq (bondGauge β (q : ℤ)*w) (fun l => bondGauge β (l.val : ℤ)*f l) j =
      bondGauge β j * twistedSequence q hq w f j := by
  unfold twistedSequence
  rw [mul_zpow]
  have hh := bondGauge_translate_mul β q hp ((blockIndex q hq j).val : ℤ) (longitudinalCell q j)
  rw [← longitudinalCell_decompose q hq j] at hh
  rw [hh]
  ring

def complexJacobiTwist (q : ℕ) (hq : 0 < q) (β : ℤ → ℂ) (V : ℤ → ℝ)
    (w : ℂ) : Matrix (Fin q) (Fin q) ℂ :=
  Matrix.diagonal (fun j => (V (j.val : ℤ) : ℂ)) +
    Matrix.diagonal (fun j => β (j.val : ℤ))*twistedCellShift q hq w 1 +
    Matrix.diagonal (fun j => conj (β ((j.val : ℤ)-1)))*twistedCellShift q hq w (-1)

theorem complexJacobiTwist_apply (q : ℕ) (hq : 0 < q) (β : ℤ → ℂ) (V : ℤ → ℝ)
    (w : ℂ) (f : Fin q → ℂ) (j : Fin q) :
    (complexJacobiTwist q hq β V w *ᵥ f) j = (V (j.val : ℤ) : ℂ)*f j +
      β (j.val : ℤ)*twistedSequence q hq w f ((j.val : ℤ)+1) +
      conj (β ((j.val : ℤ)-1))*twistedSequence q hq w f ((j.val : ℤ)-1) := by
  simp only [complexJacobiTwist,Matrix.add_mulVec,Pi.add_apply,← Matrix.mulVec_mulVec,
    Matrix.mulVec_diagonal,twistedCellShift_apply,sub_eq_add_neg]

theorem complexJacobiTwist_det_eq_real (q : ℕ) (hq : 0 < q) (β : ℤ → ℂ) (V : ℤ → ℝ)
    (hp : Function.Periodic β (q : ℤ)) (z w : ℂ) :
    ((z • 1-complexJacobiTwist q hq β V w)).det =
      ((z • 1-realJacobiTwist q hq (fun j => ‖β j‖) V (bondGauge β (q : ℤ)*w))).det := by
  let D : Matrix (Fin q) (Fin q) ℂ := Matrix.diagonal (fun j => bondGauge β (j.val : ℤ))
  let P := complexJacobiTwist q hq β V w
  let R := realJacobiTwist q hq (fun j => ‖β j‖) V (bondGauge β (q : ℤ)*w)
  have hD : D.det ≠ 0 := by
    unfold D
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => by rw [← norm_ne_zero_iff,bondGauge_norm]; exact one_ne_zero
  have h : D*P = R*D := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro f
    funext j
    simp only [Matrix.toLin'_apply,← Matrix.mulVec_mulVec,D,Matrix.mulVec_diagonal,P,R,
      realJacobiTwist_apply,complexJacobiTwist_apply]
    have hf : (Matrix.diagonal (fun j : Fin q => bondGauge β (j.val : ℤ)) *ᵥ f) =
        (fun j => bondGauge β (j.val : ℤ)*f j) := by
      funext j
      exact Matrix.mulVec_diagonal _ _ _
    rw [hf,twistedSequence_bondGauge q hq β hp,twistedSequence_bondGauge q hq β hp]
    simp only [mul_add]
    rw [← mul_assoc,← mul_assoc,← mul_assoc,bondGauge_forward,bondGauge_backward]
    ring
  have he : D*(z • 1-P) = (z • 1-R)*D := by
    simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_one,h]
  have ht := congrArg Matrix.det he
  simp only [Matrix.det_mul] at ht
  change (z • 1-P).det = (z • 1-R).det
  exact mul_left_cancel₀ hD (ht.trans (mul_comm _ _))

#print axioms complexJacobiTwist_det_eq_real

end ExtendedHarper
