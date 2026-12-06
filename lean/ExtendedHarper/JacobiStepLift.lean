import ExtendedHarper.JacobiPrincipalAngle
import ExtendedHarper.JacobiSuspension

/-! An actual lifted DFZ interpolation step. Only the first stage can
cross the horizontal projective line when the current first coordinate
and the two bonds are nonzero. -/

noncomputable section
open Matrix Set Filter Topology
open scoped ComplexConjugate
namespace ExtendedHarper
set_option maxHeartbeats 1500000

private theorem fourier_one_add_periodOne (x y : AddCircle (1 : ℝ)) :
    fourier 1 (x+y) = fourier 1 x * fourier 1 y := by
  simp only [fourier_apply,one_zsmul,AddCircle.toCircle_add,Circle.coe_mul]

private theorem fourier_one_inj_periodOne :
    Function.Injective (fun x : AddCircle (1 : ℝ) => fourier 1 x) := by
  intro x y h
  apply AddCircle.injective_toCircle one_ne_zero
  apply Subtype.ext
  simpa only [fourier_apply,one_zsmul] using h

private theorem realPairComplex_rotate (u : ℝ) (v : Fin 2 → ℝ) :
    realPairComplex ((jacobiAngleRotation u).mulVec v) =
      Complex.exp (((Real.pi/2*u : ℝ) : ℂ)*Complex.I)*realPairComplex v := by
  have h₀ : ((jacobiAngleRotation u).mulVec v) 0 =
      Real.cos (Real.pi/2*u)*(v 0)-Real.sin (Real.pi/2*u)*(v 1) := by
    simp [jacobiAngleRotation,Matrix.mulVec,dotProduct,Fin.sum_univ_two,sub_eq_add_neg]
  have h₁ : ((jacobiAngleRotation u).mulVec v) 1 =
      Real.sin (Real.pi/2*u)*(v 0)+Real.cos (Real.pi/2*u)*(v 1) := by
    simp [jacobiAngleRotation,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  rw [Complex.exp_ofReal_mul_I,realPairComplex,h₀,h₁,realPairComplex]
  push_cast
  ring_nf
  simp [Complex.I_sq]
  ring

private theorem projective_rotate (u : ℝ) (v : Fin 2 → ℝ) :
    realProjectiveValue ((jacobiAngleRotation u).mulVec v) =
      Complex.exp (((Real.pi*u : ℝ) : ℂ)*Complex.I)*realProjectiveValue v := by
  let z : ℂ := ((Real.pi/2*u : ℝ) : ℂ)*Complex.I
  have hz : conj z = -z := by simp only [z,map_mul,Complex.conj_ofReal,Complex.conj_I,mul_neg]
  rw [realProjectiveValue,realPairComplex_rotate]
  change Complex.exp z*realPairComplex v / conj (Complex.exp z*realPairComplex v) = _
  rw [map_mul,← Complex.exp_conj,hz,mul_div_mul_comm,div_eq_mul_inv (Complex.exp z),
    ← Complex.exp_neg,neg_neg,← Complex.exp_add,realProjectiveValue]
  congr 2
  unfold z
  push_cast
  ring

private theorem fourier_principal_rotated (u : ℝ) {v : Fin 2 → ℝ} (hv : v ≠ 0) :
    fourier 1 ((principalProjectiveAngle v+u/2 : ℝ) : AddCircle (1 : ℝ)) =
      realProjectiveValue ((jacobiAngleRotation u).mulVec v) := by
  rw [AddCircle.coe_add,fourier_one_add_periodOne,fourier_principalProjectiveAngle hv,
    projective_rotate,mul_comm]
  congr 1
  rw [fourier_coe_apply]
  congr 1
  push_cast
  ring

private theorem transfer_second_ne_zero {E b p₀ p₁ u : ℝ} {v : Fin 2 → ℝ}
    (hp₁ : 0 < p₁) (hv₀ : v 0 ≠ 0) (hu : u ∈ Icc (1/3 : ℝ) 1) :
    (jacobiSuspensionMatrix E b p₀ p₁ u *ᵥ v) 1 ≠ 0 := by
  unfold jacobiSuspensionMatrix
  split_ifs with h₁ h₂
  · have he : u = 1/3 := le_antisymm h₁ hu.1
    have h : (jacobiAngleRotation (3*u) *ᵥ v) 1 = v 0 := by
      rw [he,show (3 : ℝ)*(1/3)=1 by norm_num]
      norm_num [jacobiAngleRotation,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
    exact h ▸ hv₀
  · have h : (jacobiAngleShear E b (3*u-1) *ᵥ v) 1 = v 0 := by
      simp [jacobiAngleShear,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
    exact h ▸ hv₀
  · let s := 3*u-2
    have hs₀ : 0 < s := by dsimp [s]; linarith [lt_of_not_ge h₂]
    have hs₁ : s ≤ 1 := by dsimp [s]; linarith [hu.2]
    have hp : 0 < (1-s)+s*p₁ := add_pos_of_nonneg_of_pos (sub_nonneg.mpr hs₁) (mul_pos hs₀ hp₁)
    simpa [jacobiAngleBond,Matrix.mulVec,dotProduct,Fin.sum_univ_two,s] using mul_ne_zero hp.ne' hv₀

def jacobiStepLift (E b p₀ p₁ : ℝ) (v : Fin 2 → ℝ) (u : ℝ) : ℝ :=
  if u ≤ 1/3 then principalProjectiveAngle v+(3*u)/2
  else (⌊principalProjectiveAngle v+1/2⌋ : ℝ)+
    principalProjectiveAngle ((jacobiSuspensionMatrix E b p₀ p₁ u).mulVec v)

@[simp] theorem jacobiStepLift_zero (E b p₀ p₁ : ℝ) (v : Fin 2 → ℝ) :
    jacobiStepLift E b p₀ p₁ v 0 = principalProjectiveAngle v := by
  norm_num [jacobiStepLift]

theorem jacobiStepLift_one (E b p₀ p₁ : ℝ) (v : Fin 2 → ℝ) :
    jacobiStepLift E b p₀ p₁ v 1 =
      (⌊principalProjectiveAngle v+1/2⌋ : ℝ) +
        principalProjectiveAngle ((jacobiDFZTransfer E b p₀ p₁).mulVec v) := by
  norm_num [jacobiStepLift]

private theorem jacobiStepLift_seam (E b p₀ p₁ : ℝ) {v : Fin 2 → ℝ} (hv : v ≠ 0) :
    principalProjectiveAngle v+1/2 =
      (⌊principalProjectiveAngle v+1/2⌋ : ℝ)+
        principalProjectiveAngle ((jacobiSuspensionMatrix E b p₀ p₁ (1/3)).mulVec v) := by
  let a := principalProjectiveAngle v+1/2
  let w := (jacobiSuspensionMatrix E b p₀ p₁ (1/3)).mulVec v
  have hw : w = (jacobiAngleRotation 1).mulVec v := by
    simp [w,jacobiSuspensionMatrix]
  have hwn : w ≠ 0 := by
    have hD : (jacobiSuspensionMatrix E b p₀ p₁ (1/3)).det ≠ 0 := by
      rw [jacobiSuspensionMatrix,ite_eq_left le_rfl]
      norm_num [jacobiAngleRotation,Matrix.det_fin_two]
    intro h
    apply hv
    apply Matrix.mulVec_injective_of_det_ne_zero hD
    simpa only [Matrix.mulVec_zero] using h
  have he : (a : AddCircle (1 : ℝ)) = (principalProjectiveAngle w : AddCircle (1 : ℝ)) := by
    apply fourier_one_inj_periodOne
    change fourier 1 (a : AddCircle (1 : ℝ)) = fourier 1 (principalProjectiveAngle w : AddCircle (1 : ℝ))
    rw [fourier_principalProjectiveAngle hwn,hw]
    exact fourier_principal_rotated 1 hv
  have hf : ((Int.fract a : ℝ) : AddCircle (1 : ℝ)) = (a : AddCircle (1 : ℝ)) := by
    rw [Int.fract,AddCircle.coe_sub]
    have hn : (((⌊a⌋ : ℤ) : ℝ) : AddCircle (1 : ℝ)) = 0 :=
      (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨⌊a⌋,by simp⟩
    rw [hn,sub_zero]
  have hI₁ : Int.fract a ∈ Ico (0 : ℝ) (0+1) :=
    ⟨Int.fract_nonneg a,by simpa using Int.fract_lt_one a⟩
  have hI₂ : principalProjectiveAngle w ∈ Ico (0 : ℝ) (0+1) := by
    simpa using principalProjectiveAngle_mem w
  have hF := (AddCircle.coe_eq_coe_iff_of_mem_Ico hI₁ hI₂).mp (hf.trans he)
  change a = _
  rw [← hF,Int.fract]
  ring

theorem jacobiStepLift_continuousOn (E b p₀ p₁ : ℝ) {v : Fin 2 → ℝ}
    (hp₁ : 0 < p₁) (hv₀ : v 0 ≠ 0) :
    ContinuousOn (jacobiStepLift E b p₀ p₁ v) (Icc (0 : ℝ) 1) := by
  have hv : v ≠ 0 := fun h => hv₀ (by rw [h]; rfl)
  have he : Icc (0 : ℝ) 1 = Icc 0 (1/3) ∪ Icc (1/3) 1 := by
    ext x
    simp only [mem_Icc,mem_union]
    constructor
    · intro hx
      by_cases hh : x ≤ 1/3
      · exact Or.inl ⟨hx.1,hh⟩
      · exact Or.inr ⟨le_of_not_ge hh,hx.2⟩
    · rintro (h|h) <;> constructor <;> linarith
  rw [he]
  apply ContinuousOn.union_of_isClosed _ _ isClosed_Icc isClosed_Icc
  · exact (show Continuous (fun u : ℝ => principalProjectiveAngle v+(3*u)/2) by fun_prop).continuousOn.congr
      (fun u hu => by rw [jacobiStepLift,ite_eq_left hu.2])
  · have hM : Continuous (fun u => (jacobiSuspensionMatrix E b p₀ p₁ u *ᵥ v)) :=
      (jacobiSuspensionMatrix_continuous continuous_const continuous_const continuous_const
        continuous_const continuous_id).matrix_mulVec continuous_const
    have hc : ContinuousOn (fun u => (⌊principalProjectiveAngle v+1/2⌋ : ℝ)+
        principalProjectiveAngle ((jacobiSuspensionMatrix E b p₀ p₁ u).mulVec v)) (Icc (1/3 : ℝ) 1) :=
      fun u hu => (continuousAt_const.add ((principalProjectiveAngle_continuousAt
        (transfer_second_ne_zero hp₁ hv₀ hu)).comp (x := u) hM.continuousAt)).continuousWithinAt
    apply hc.congr
    intro u hu
    by_cases hh : u ≤ 1/3
    · have hh' := le_antisymm hh hu.1
      rw [hh',jacobiStepLift,ite_eq_left le_rfl,show (3:ℝ)*(1/3) = 1 by norm_num]
      exact jacobiStepLift_seam E b p₀ p₁ hv
    · rw [jacobiStepLift,ite_eq_right hh]

theorem jacobiStepLift_projects (E b p₀ p₁ : ℝ) {v : Fin 2 → ℝ} {u : ℝ}
    (hp₁ : 0 < p₁) (hv₀ : v 0 ≠ 0) (hu : u ∈ Icc (0 : ℝ) 1) :
    fourier 1 (jacobiStepLift E b p₀ p₁ v u : AddCircle (1 : ℝ)) =
      realProjectiveValue ((jacobiSuspensionMatrix E b p₀ p₁ u).mulVec v) := by
  unfold jacobiStepLift
  split_ifs with h
  · rw [jacobiSuspensionMatrix,ite_eq_left h]
    exact fourier_principal_rotated (3*u) (fun h => hv₀ (by rw [h]; rfl))
  · have hn := transfer_second_ne_zero (E := E) (b := b) (p₀ := p₀) hp₁ hv₀ ⟨le_of_not_ge h,hu.2⟩
    have hw : jacobiSuspensionMatrix E b p₀ p₁ u *ᵥ v ≠ 0 :=
      fun hz => hn (by rw [hz]; rfl)
    rw [AddCircle.coe_add,show (((⌊principalProjectiveAngle v+1/2⌋ : ℤ) : ℝ) : AddCircle (1:ℝ)) = 0 from
      (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨⌊principalProjectiveAngle v+1/2⌋,by simp⟩,zero_add,fourier_principalProjectiveAngle hw]

#print axioms jacobiStepLift_continuousOn
#print axioms jacobiStepLift_projects

theorem realProjectiveValue_eq_iff {u v : Fin 2 → ℝ} (hu : u ≠ 0) (hv : v ≠ 0) :
    realProjectiveValue u = realProjectiveValue v ↔ ∃ c : ℝ, c ≠ 0 ∧ u = c • v := by
  constructor
  · intro he
    have h₁ := realPairComplex_ne_zero hu
    have h₂ := realPairComplex_ne_zero hv
    rw [realProjectiveValue,realProjectiveValue,
      div_eq_div_iff ((map_ne_zero (starRingEnd ℂ)).mpr h₁) ((map_ne_zero (starRingEnd ℂ)).mpr h₂)] at he
    have hi := congrArg Complex.im he
    simp only [Complex.mul_im,Complex.conj_im,Complex.conj_re,realPairComplex_re,realPairComplex_im] at hi
    exact eq_nonzero_smul_of_det_zero hu hv (by linear_combination -hi/2)
  · rintro ⟨c,hc,rfl⟩
    exact realProjectiveValue_smul v hc

theorem principalProjectiveAngle_smul {v : Fin 2 → ℝ} (hv : v ≠ 0) {c : ℝ} (hc : c ≠ 0) :
    principalProjectiveAngle (c • v) = principalProjectiveAngle v := by
  have hu : c • v ≠ 0 := smul_ne_zero hc hv
  apply (AddCircle.coe_eq_coe_iff_of_mem_Ico
    (show principalProjectiveAngle (c • v) ∈ Ico (0 : ℝ) (0+1) from by simpa using principalProjectiveAngle_mem (c • v))
    (show principalProjectiveAngle v ∈ Ico (0 : ℝ) (0+1) from by simpa using principalProjectiveAngle_mem v)).mp
  apply fourier_one_inj_periodOne
  change fourier 1 _ = fourier 1 _
  rw [fourier_principalProjectiveAngle hu,fourier_principalProjectiveAngle hv,realProjectiveValue_smul _ hc]

theorem jacobiSuspensionMatrix_injective {E b p₀ p₁ u : ℝ}
    (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hu : u ≤ 1) :
    Function.Injective (jacobiSuspensionMatrix E b p₀ p₁ u).mulVec := by
  apply Matrix.mulVec_injective_of_det_ne_zero
  rcases hu.lt_or_eq with h|rfl
  · exact (jacobiSuspension_det_pos hp₀.le hp₁.le h).ne'
  · rw [jacobiSuspensionMatrix_one]
    have he : (jacobiDFZTransfer E b p₀ p₁).det = p₀*p₁ := by
      simp [jacobiDFZTransfer,Matrix.det_fin_two]
    rw [he]
    exact mul_ne_zero hp₀.ne' hp₁.ne'

theorem projectiveEquality_iff_after_linear {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : Function.Injective M.mulVec) {u v : Fin 2 → ℝ} (hu : u ≠ 0) (hv : v ≠ 0) :
    realProjectiveValue (M.mulVec u) = realProjectiveValue (M.mulVec v) ↔
      realProjectiveValue u = realProjectiveValue v := by
  have hN (x : Fin 2 → ℝ) (hx : x ≠ 0) : M.mulVec x ≠ 0 := by
    intro h
    apply hx
    apply hM
    simpa only [Matrix.mulVec_zero] using h
  rw [realProjectiveValue_eq_iff (hN u hu) (hN v hv),realProjectiveValue_eq_iff hu hv]
  constructor
  · rintro ⟨c,hc,h⟩
    exact ⟨c,hc,hM (h.trans (Matrix.mulVec_smul _ _ _).symm)⟩
  · rintro ⟨c,hc,rfl⟩
    exact ⟨c,hc,Matrix.mulVec_smul _ _ _⟩

#print axioms projectiveEquality_iff_after_linear
end ExtendedHarper
