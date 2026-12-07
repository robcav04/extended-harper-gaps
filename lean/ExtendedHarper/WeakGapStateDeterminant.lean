import ExtendedHarper.WeakGapCarrier
import ExtendedHarper.WeakGapCarrierLift
import ExtendedHarper.ResponseGrowthScale
import ExtendedHarper.ResponseWaveBasis

/-! Determinant and inverse estimates for the two carrier states of the weak-gap waves
(Appendix A.1). -/

noncomputable section
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate
namespace ExtendedHarper
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℂ

/-- Move from the two reconstructed mixtures at the common offset to
the separately reconstructed mixtures at the complex offsets.
A perturbation bounded by μY keeps the full angular determinant factor. -/
theorem actual_det_from_common (A B : M₂) (Y l μ M D Cs : ℝ)
    (hY : 0 ≤ Y) (hμ : 0 ≤ μ) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hμY : μ*Y ≤ 1)
    (hc : Y*l ≤ ‖B.det‖)
    (hb : ∀ i j, ‖B i j‖ ≤ M)
    (ha : ∀ i j, ‖A i j-B i j‖ ≤ D*μ*Y) :
    Y*(l-2*D*(2*M+D)*μ) ≤ ‖A.det‖ := by
  have hδ : 0 ≤ D*μ*Y := by positivity
  have hd : ‖A.det-B.det‖ ≤ 2*(D*μ*Y)*(2*M+D*μ*Y) :=
    responseBasis_det_perturb A B hδ hb ha
  have hDU : D*μ*Y ≤ D := by
    rw [mul_assoc]
    exact mul_le_of_le_one_right hD hμY
  have hscale : 2*(D*μ*Y)*(2*M+D*μ*Y) ≤ 2*(D*μ*Y)*(2*M+D) :=
    mul_le_mul_of_nonneg_left (add_le_add_right hDU _) (by positivity)
  have htri : ‖B.det‖ ≤ ‖A.det‖+‖A.det-B.det‖ := by
    have ht := norm_sub_le A.det (A.det-B.det)
    rwa [sub_sub_cancel] at ht
  nlinarith only [htri, hc, hd.trans hscale]

/-- The printed inverse estimate follows directly from a lower bound on
the determinant, with no loss of a factor Y in the perturbation. -/
theorem matrix_inverse_from_det (A : M₂) (M D : ℝ)
    (hM : 0 ≤ M) (hD : 0 < D) (ha : D ≤ ‖A.det‖) (hb : ∀ i j, ‖A i j‖ ≤ M) :
    ∃ B : M₂, A*B=1 ∧ B*A=1 ∧ ‖A‖ ≤ 8*M ∧ ‖B‖ ≤ 16*M/D := by
  simpa only [add_zero] using
    responseBasis_uniform_inverse A A (η := 0) (M := M) (D := D)
      le_rfl hD ha hb (fun i j => by rw [sub_self,norm_zero]) (by simpa using (div_nonneg hD.le (by norm_num : (0 : ℝ) ≤ 2)))

/-- The unperturbed determinant of the separate unit carriers at
consecutive sites is exactly twice the sine of their momentum. -/
theorem separate_free_carrier_det_norm (p q ρ τ : ℂ) (k : ℝ)
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hρ : ‖ρ‖ = 1) (hτ : ‖τ‖ = 1) :
    ‖Matrix.det !![p,ρ*q;
      τ*(Reflection.phase k)⁻¹*p, τ*(Reflection.phase k)*ρ*q]‖ = 2*|Real.sin k| := by
  rw [Matrix.det_fin_two]
  change ‖p*(τ*(Reflection.phase k)*ρ*q) -
    (ρ*q)*(τ*(Reflection.phase k)⁻¹*p)‖ = _
  rw [show p*(τ*(Reflection.phase k)*ρ*q) -
    (ρ*q)*(τ*(Reflection.phase k)⁻¹*p) =
      τ*ρ*p*q*(Reflection.phase k-(Reflection.phase k)⁻¹) by ring,
    Reflection.phase_sub_inverse]
  simp only [norm_mul,hτ,hρ,hp,hq,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,one_mul,mul_one]
  norm_num

/-- Perturbative comparison for the separate unmixed carriers. This
error is multiplied by Y only after this estimate has been made. -/
theorem separate_common_det_lower (p q ρ τ a₀ b₀ a₁ b₁ : ℂ) (k η : ℝ)
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hρ : ‖ρ‖ = 1) (hτ : ‖τ‖ = 1)
    (hη : 0 ≤ η) (hη₁ : η ≤ 1)
    (ha₀ : ‖a₀-p‖ ≤ η) (hb₀ : ‖b₀-ρ*q‖ ≤ η)
    (ha₁ : ‖a₁-τ*(Reflection.phase k)⁻¹*p‖ ≤ η)
    (hb₁ : ‖b₁-τ*(Reflection.phase k)*ρ*q‖ ≤ η) :
    2*|Real.sin k|-6*η ≤ ‖a₀*b₁-a₁*b₀‖ := by
  let A : M₂ := !![a₀,b₀;a₁,b₁]
  let B : M₂ := !![p,ρ*q;τ*(Reflection.phase k)⁻¹*p,τ*(Reflection.phase k)*ρ*q]
  have hB (i j : Fin 2) : ‖B i j‖ ≤ 1 := by
    fin_cases i <;> fin_cases j <;>
      simp [B, norm_mul,norm_inv,phase_norm,hp,hq,hρ,hτ]
  have hAB (i j : Fin 2) : ‖A i j-B i j‖ ≤ η := by
    fin_cases i <;> fin_cases j
    · exact ha₀
    · exact hb₀
    · exact ha₁
    · exact hb₁
  have hd := responseBasis_det_perturb A B hη hB hAB
  have hdb : ‖B.det‖ = 2*|Real.sin k| := separate_free_carrier_det_norm _ _ _ _ _ hp hq hρ hτ
  have hda : A.det = a₀*b₁-a₁*b₀ := by
    rw [Matrix.det_fin_two]
    change a₀*b₁-b₀*a₁ = _
    ring
  have htri := norm_sub_le A.det (A.det-B.det)
  rw [sub_sub_cancel,hdb,hda] at htri
  rw [hda] at hd
  nlinarith only [htri,hd,mul_nonneg hη (sub_nonneg.mpr hη₁)]

/-- Keep the common, undamped reconstructed data separate from both
types of perturbation. The difference between physical and common
basis entries is order μY, uniformly at both consecutive sites. -/
theorem basis_common_entry_perturb (A B u v : ℤ → ℂ) (a d τ r₁ r₂ : ℂ)
    (M G J μ Y : ℝ)
    (hM : 0 ≤ M) (hG : 0 ≤ G) (hJ : 0 ≤ J) (hμ : 0 ≤ μ) (hY : 0 ≤ Y)
    (hτ : ‖τ‖ = 1)
    (ha : ‖a⁻¹-τ‖ ≤ J*μ*Y) (hd : ‖d⁻¹-τ‖ ≤ J*μ*Y)
    (hau : ‖a⁻¹‖ ≤ 3) (hdu : ‖d⁻¹‖ ≤ 3)
    (hP₁ : ∀ j, ‖A j+r₁*B j‖ ≤ M) (hP₂ : ∀ j, ‖A j+r₂*B j‖ ≤ M)
    (hu : ∀ j, ‖u j-(A j+r₁*B j)‖ ≤ G*μ*Y) (hv : ∀ j, ‖v j-(A j+r₂*B j)‖ ≤ G*μ*Y)
    (j : ℤ) :
    let P := normalizedResponseBasis u v a d j
    let Q : M₂ := !![A j+r₁*B j,A j+r₂*B j;
      τ*(A (j-1)+r₁*B (j-1)),τ*(A (j-1)+r₂*B (j-1))]
    (∀ i l, ‖Q i l‖ ≤ M) ∧
      (∀ i l, ‖P i l-Q i l‖ ≤ (3*G+J*M)*μ*Y) := by
  intro P Q
  have htop : G*μ*Y ≤ (3*G+J*M)*μ*Y :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hJ hM]) hμ) hY
  have hl (u U f : ℂ) (hf₀ : ‖f-τ‖ ≤ J*μ*Y) (hf₁ : ‖f‖ ≤ 3)
      (hU : ‖U‖ ≤ M) (hu : ‖u-U‖ ≤ G*μ*Y) :
      ‖f*u-τ*U‖ ≤ (3*G+J*M)*μ*Y := by
    rw [show f*u-τ*U = f*(u-U)+(f-τ)*U by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_mul]
    have hf := mul_le_mul hf₁ hu (norm_nonneg _) (by norm_num)
    have ht := mul_le_mul hf₀ hU (norm_nonneg _) (by positivity)
    nlinarith only [hf,ht]
  constructor
  · intro i l
    fin_cases i <;> fin_cases l
    · exact hP₁ j
    · exact hP₂ j
    · change ‖τ*(A (j-1)+r₁*B (j-1))‖ ≤ M
      rw [norm_mul,hτ,one_mul]
      exact hP₁ _
    · change ‖τ*(A (j-1)+r₂*B (j-1))‖ ≤ M
      rw [norm_mul,hτ,one_mul]
      exact hP₂ _
  · intro i l
    fin_cases i <;> fin_cases l
    · exact (hu j).trans htop
    · exact (hv j).trans htop
    · exact hl _ _ _ ha hau (hP₁ _) (hu _)
    · exact hl _ _ _ hd hdu (hP₂ _) (hv _)

/-- Exact two-stage determinant comparison: first remove the mixing
ratios on the common real chart, then bound all changes caused by the
complex offsets and their envelope multipliers. -/
theorem normalized_state_det_from_unmixed (k : ℝ) (ρ τ ε a d : ℂ)
    (A B U V : ℤ → ℂ) (X Y μ η M G J : ℝ) (j : ℤ)
    (hρ : ‖ρ‖ = 1) (hτ : ‖τ‖ = 1) (hε : ‖ε‖ = 1)
    (hY : 0 ≤ Y) (hμ : 0 ≤ μ) (hμY : μ*Y ≤ 1)
    (hη : 0 ≤ η) (hη₁ : η ≤ 1) (hM : 0 ≤ M) (hG : 0 ≤ G) (hJ : 0 ≤ J)
    (hA : ∀ l, ‖A l-Reflection.phase ((l : ℝ)*k)‖ ≤ η)
    (hB : ∀ l, ‖B l-ρ*Reflection.phase (-(l : ℝ)*k)‖ ≤ η)
    (ha : ‖a⁻¹-τ‖ ≤ J*μ*Y) (hd : ‖d⁻¹-τ‖ ≤ J*μ*Y)
    (hau : ‖a⁻¹‖ ≤ 3) (hdu : ‖d⁻¹‖ ≤ 3)
    (hData :
      let rm := ε*((X : ℂ)-Complex.I*Y)
      let rp := ε*((X : ℂ)+Complex.I*Y)
      (∀ j, ‖A j+rm*B j‖ ≤ M) ∧ (∀ j, ‖A j+rp*B j‖ ≤ M) ∧
      (∀ j, ‖U j-(A j+rm*B j)‖ ≤ G*μ*Y) ∧ (∀ j, ‖V j-(A j+rp*B j)‖ ≤ G*μ*Y)) :
    let D := 3*G+J*M
    Y*(4*|Real.sin k|-12*η-2*D*(2*M+D)*μ) ≤
      ‖(normalizedResponseBasis U V a d j).det‖ := by
  intro D
  let rm := ε*((X : ℂ)-Complex.I*Y)
  let rp := ε*((X : ℂ)+Complex.I*Y)
  let p := Reflection.phase ((j : ℝ)*k)
  let q := Reflection.phase (-(j : ℝ)*k)
  let A₀ := A j
  let B₀ := B j
  let A₁ := τ*A (j-1)
  let B₁ := τ*B (j-1)
  let Q : M₂ := !![A j+rm*B j,A j+rp*B j;
    τ*(A (j-1)+rm*B (j-1)),τ*(A (j-1)+rp*B (j-1))]
  have hp : Reflection.phase (((j-1 : ℤ) : ℝ)*k) = (Reflection.phase k)⁻¹*p := by
    rw [Reflection.phase_inv,← Reflection.phase_add]
    congr 1
    push_cast
    ring
  have hq : Reflection.phase (-((j-1 : ℤ) : ℝ)*k) = Reflection.phase k*q := by
    rw [← Reflection.phase_add]
    congr 1
    push_cast
    ring
  have hA₁ : ‖A₁-τ*(Reflection.phase k)⁻¹*p‖ ≤ η := by
    have he : A₁-τ*(Reflection.phase k)⁻¹*p =
        τ*(A (j-1)-Reflection.phase (((j-1 : ℤ) : ℝ)*k)) := by rw [hp]; dsimp [A₁]; ring
    rw [he,norm_mul,hτ,one_mul]
    exact hA _
  have hB₁ : ‖B₁-τ*(Reflection.phase k)*ρ*q‖ ≤ η := by
    have he : B₁-τ*(Reflection.phase k)*ρ*q =
        τ*(B (j-1)-ρ*Reflection.phase (-((j-1 : ℤ) : ℝ)*k)) := by rw [hq]; dsimp [B₁]; ring
    rw [he,norm_mul,hτ,one_mul]
    exact hB _
  have hfree := separate_common_det_lower p q ρ τ A₀ B₀ A₁ B₁ k η
    (phase_norm _) (phase_norm _) hρ hτ hη hη₁ (hA j) (hB j) hA₁ hB₁
  have hQ : ‖Q.det‖ = 2*Y*‖A₀*B₁-A₁*B₀‖ := by
    have hq : Q.det = -Matrix.det !![A₀+rp*B₀,A₀+rm*B₀; A₁+rp*B₁,A₁+rm*B₁] := by
      rw [Matrix.det_fin_two,Matrix.det_fin_two]
      change (A j+rm*B j)*(τ*(A (j-1)+rp*B (j-1)))-
        (A j+rp*B j)*(τ*(A (j-1)+rm*B (j-1))) =
        -((A₀+rp*B₀)*(A₁+rm*B₁)-(A₀+rm*B₀)*(A₁+rp*B₁))
      dsimp [A₀,B₀,A₁,B₁]
      ring
    rw [hq,norm_neg]
    exact carrier_mix_det_norm A₀ A₁ B₀ B₁ ε X Y hε hY
  have hQc : Y*(4*|Real.sin k|-12*η) ≤ ‖Q.det‖ := by
    rw [hQ]
    nlinarith only [mul_le_mul_of_nonneg_left hfree (show 0 ≤ 2*Y by positivity)]
  have hcmp := basis_common_entry_perturb A B U V a d τ rm rp M G J μ Y hM hG hJ hμ hY
    hτ ha hd hau hdu hData.1 hData.2.1 hData.2.2.1 hData.2.2.2 j
  exact actual_det_from_common _ Q Y _ μ M D 0 hY hμ hM (by dsimp [D]; positivity)
    hμY hQc hcmp.1 hcmp.2

theorem precise_envelope_offsets (t μ v Y : ℝ) (hsmall : |μ*Y/v| ≤ 1) :
    let a := complexCarrier (responseOffset t μ v (Y : ℂ) false) 1
    let d := complexCarrier (responseOffset t μ v (Y : ℂ) true) 1
    let b := μ*Y/v
    let τ := Reflection.phase (-t)
    ‖τ‖ = 1 ∧
      ‖a⁻¹-τ‖ ≤ 2*|b| ∧ ‖d⁻¹-τ‖ ≤ 2*|b| := by
  intro a d b τ
  have hTm : responseOffset t μ v (Y : ℂ) false = (t : ℂ)-Complex.I*(b : ℂ) := by
    change (t : ℂ)-Complex.I*(μ : ℂ)*(Y : ℂ)/(v : ℂ) = _
    push_cast [b]
    ring
  have hTp : responseOffset t μ v (Y : ℂ) true = (t : ℂ)+Complex.I*(b : ℂ) := by
    change (t : ℂ)+Complex.I*(μ : ℂ)*(Y : ℂ)/(v : ℂ) = _
    push_cast [b]
    ring
  have he (X : ℂ) : complexCarrier X 1 = Complex.exp (X*Complex.I) := by
    simp [complexCarrier]
  have ha : a⁻¹ = τ*Complex.exp (-(b : ℂ)) := by
    dsimp only [a,τ,Reflection.phase]
    rw [he,hTm,← Complex.exp_neg,← Complex.exp_add]
    congr 1
    rw [Complex.ofReal_neg]
    linear_combination (b : ℂ)*Complex.I_sq
  have hd : d⁻¹ = τ*Complex.exp (b : ℂ) := by
    dsimp only [d,τ,Reflection.phase]
    rw [he,hTp,← Complex.exp_neg,← Complex.exp_add]
    congr 1
    rw [Complex.ofReal_neg]
    linear_combination -(b : ℂ)*Complex.I_sq
  have hτ : ‖τ‖ = 1 := phase_norm _
  have hb : ‖(b : ℂ)‖ ≤ 1 := by simpa only [Complex.norm_real,Real.norm_eq_abs] using hsmall
  refine ⟨hτ,?_,?_⟩
  · rw [ha,← mul_sub_one,norm_mul,hτ,one_mul]
    simpa only [norm_neg,Complex.norm_real,Real.norm_eq_abs] using
      Complex.norm_exp_sub_one_le (by rw [norm_neg];exact hb : ‖-(b : ℂ)‖ ≤ 1)
  · rw [hd,← mul_sub_one,norm_mul,hτ,one_mul]
    simpa only [Complex.norm_real,Real.norm_eq_abs] using Complex.norm_exp_sub_one_le hb

end ExtendedHarper
