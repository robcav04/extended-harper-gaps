import ExtendedHarper.JacobiDirichletLift

/-! The DFZ interpolation lift at a zero node of the Dirichlet solution. -/

noncomputable section
open Matrix Set Filter Topology Finset
open scoped ComplexConjugate
namespace ExtendedHarper
set_option maxHeartbeats 1650000
private theorem zeroLift_fourier_one_add_periodOne (x y : AddCircle (1 : ℝ)) :
    fourier 1 (x+y) = fourier 1 x * fourier 1 y := by
  simp only [fourier_apply,one_zsmul,AddCircle.toCircle_add,Circle.coe_mul]

private theorem zeroLift_fourier_one_inj_periodOne :
    Function.Injective (fun x : AddCircle (1 : ℝ) => fourier 1 x) := by
  intro x y h
  apply AddCircle.injective_toCircle one_ne_zero
  apply Subtype.ext
  simpa only [fourier_apply,one_zsmul] using h

private theorem zeroLift_realPairComplex_rotate (u : ℝ) (v : Fin 2 → ℝ) :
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

private theorem zeroLift_projective_rotate (u : ℝ) (v : Fin 2 → ℝ) :
    realProjectiveValue ((jacobiAngleRotation u).mulVec v) =
      Complex.exp (((Real.pi*u : ℝ) : ℂ)*Complex.I)*realProjectiveValue v := by
  let z : ℂ := ((Real.pi/2*u : ℝ) : ℂ)*Complex.I
  have hz : conj z = -z := by simp only [z,map_mul,Complex.conj_ofReal,Complex.conj_I,mul_neg]
  rw [realProjectiveValue,zeroLift_realPairComplex_rotate]
  change Complex.exp z*realPairComplex v / conj (Complex.exp z*realPairComplex v) = _
  rw [map_mul,← Complex.exp_conj,hz,mul_div_mul_comm,div_eq_mul_inv (Complex.exp z),
    ← Complex.exp_neg,neg_neg,← Complex.exp_add,realProjectiveValue]
  congr 2
  unfold z
  push_cast
  ring

private theorem zeroLift_fourier_principal_rotated (u : ℝ) {v : Fin 2 → ℝ} (hv : v ≠ 0) :
    fourier 1 ((principalProjectiveAngle v+u/2 : ℝ) : AddCircle (1 : ℝ)) =
      realProjectiveValue ((jacobiAngleRotation u).mulVec v) := by
  rw [AddCircle.coe_add,zeroLift_fourier_one_add_periodOne,fourier_principalProjectiveAngle hv,
    zeroLift_projective_rotate,mul_comm]
  congr 1
  rw [fourier_coe_apply]
  congr 1
  push_cast
  ring

theorem principalProjectiveAngle_vertical {v : Fin 2 → ℝ} (hv : v ≠ 0)
    (h₀ : v 0 = 0) : principalProjectiveAngle v = 1 / 2 := by
  have h₁ : v 1 ≠ 0 := by
    intro hy
    apply hv
    funext i
    fin_cases i
    · exact h₀
    · exact hy
  unfold principalProjectiveAngle
  rw [ite_eq_right h₁, Complex.arg_eq_pi_div_two_iff.mpr]
  · field_simp
  · unfold projectiveUpperRep
    split_ifs with h
    · simp [h₀,h]
    · simp [h₀,lt_of_le_of_ne (le_of_not_gt h) (Ne.symm h₁)]

theorem principalProjectiveAngle_half_floor_all {v : Fin 2 → ℝ} (hv : v ≠ 0) :
    ⌊principalProjectiveAngle v + 1/2⌋ =
      if v 0 = 0 ∨ v 0*v 1 < 0 then 1 else 0 := by
  by_cases h₀ : v 0 = 0
  · norm_num [principalProjectiveAngle_vertical hv h₀,h₀]
  · simpa only [h₀,false_or] using principalProjectiveAngle_half_floor h₀

private theorem zeroLift_suspension_vertical_horizontal {E b p₀ p₁ u : ℝ}
    {v : Fin 2 → ℝ} (h₀ : v 0 = 0) (hu : (1/3 : ℝ) < u) :
    (jacobiSuspensionMatrix E b p₀ p₁ u *ᵥ v) 1 = 0 := by
  unfold jacobiSuspensionMatrix
  rw [ite_eq_right hu.not_ge]
  split_ifs <;>
    simp [jacobiAngleShear,jacobiAngleBond,Matrix.mulVec,dotProduct,Fin.sum_univ_two,h₀]

private theorem zeroLift_step_vertical {E b p₀ p₁ u : ℝ} {v : Fin 2 → ℝ}
    (hv : v ≠ 0) (h₀ : v 0 = 0) (hu : (1/3 : ℝ) < u) :
    jacobiStepLift E b p₀ p₁ v u = 1 := by
  unfold jacobiStepLift
  rw [ite_eq_right hu.not_ge,principalProjectiveAngle_vertical hv h₀]
  have hz : principalProjectiveAngle (jacobiSuspensionMatrix E b p₀ p₁ u *ᵥ v) = 0 :=
    ite_eq_left (zeroLift_suspension_vertical_horizontal h₀ hu)
  rw [hz]
  norm_num

theorem jacobiStepLift_continuousOn_all (E b p₀ p₁ : ℝ) {v : Fin 2 → ℝ}
    (hp₁ : 0 < p₁) (hv : v ≠ 0) :
    ContinuousOn (jacobiStepLift E b p₀ p₁ v) (Icc (0 : ℝ) 1) := by
  by_cases h₀ : v 0 = 0
  · have hc : Continuous (fun u : ℝ => min (1/2 + (3*u)/2) 1) := by fun_prop
    apply hc.continuousOn.congr
    intro u _
    change jacobiStepLift E b p₀ p₁ v u = min (1/2 + (3*u)/2) 1
    by_cases h : u ≤ 1/3
    · rw [jacobiStepLift,ite_eq_left h,principalProjectiveAngle_vertical hv h₀,min_eq_left]
      linarith
    · rw [zeroLift_step_vertical hv h₀ (lt_of_not_ge h),min_eq_right]
      linarith
  · exact jacobiStepLift_continuousOn E b p₀ p₁ hp₁ h₀

theorem jacobiStepLift_projects_all (E b p₀ p₁ : ℝ) {v : Fin 2 → ℝ} {u : ℝ}
    (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hv : v ≠ 0) (hu : u ∈ Icc (0 : ℝ) 1) :
    fourier 1 (jacobiStepLift E b p₀ p₁ v u : AddCircle (1 : ℝ)) =
      realProjectiveValue ((jacobiSuspensionMatrix E b p₀ p₁ u).mulVec v) := by
  by_cases h₀ : v 0 = 0
  · by_cases h : u ≤ 1/3
    · rw [jacobiStepLift,ite_eq_left h,jacobiSuspensionMatrix,ite_eq_left h]
      exact zeroLift_fourier_principal_rotated (3*u) hv
    · have h' : (1/3 : ℝ) < u := lt_of_not_ge h
      let w := (jacobiSuspensionMatrix E b p₀ p₁ u).mulVec v
      have hw : w ≠ 0 := by
        intro hz
        apply hv
        apply jacobiSuspensionMatrix_injective hp₀ hp₁ hu.2
        simpa only [Matrix.mulVec_zero] using hz
      have hw₁ : w 1 = 0 := zeroLift_suspension_vertical_horizontal h₀ h'
      rw [zeroLift_step_vertical hv h₀ h']
      change _ = realProjectiveValue w
      rw [← fourier_principalProjectiveAngle hw, principalProjectiveAngle, ite_eq_left hw₁]
      congr 1
      exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨1,by simp⟩
  · exact jacobiStepLift_projects E b p₀ p₁ hp₁ h₀ hu

theorem dirichletPair_ne_zero (a b : ℤ → ℝ) (E : ℝ)
    (ha : ∀ j, 0 < a j) (n : ℕ) : dirichletPair a b E n ≠ 0 := by
  induction n with
  | zero =>
      intro h
      have h₀ := congrFun h 0
      change (1 : ℝ) = 0 at h₀
      exact one_ne_zero h₀
  | succ n ih =>
      intro h
      apply ih
      have hp := dirichletPair_transfer a b E (fun j => (ha j).ne') n
      rw [show n+1 = n.succ from rfl,h,smul_zero] at hp
      apply jacobiSuspensionMatrix_injective (ha ((n : ℤ)-1)) (ha n) le_rfl
      simpa only [Matrix.mulVec_zero,jacobiSuspensionMatrix_one] using hp

theorem dirichletPair_next_first_ne_zero (a b : ℤ → ℝ) (E : ℝ)
    (ha : ∀ j, 0 < a j) (n : ℕ) (h : dirichletPair a b E n 0 = 0) :
    dirichletPair a b E (n+1) 0 ≠ 0 := by
  intro h'
  apply dirichletPair_ne_zero a b E ha (n+1)
  funext i
  fin_cases i
  · exact h'
  · simpa [dirichletPair] using h

theorem dirichletLiftStep_join_all (a b : ℤ → ℝ) (E : ℝ) (ha : ∀ j, 0 < a j)
    (n : ℕ) :
    dirichletLiftStep a b E n 1 = dirichletLiftStep a b E (n+1) 0 := by
  have hv : dirichletPair a b E (n+1) ≠ 0 := dirichletPair_ne_zero a b E ha (n+1)
  unfold dirichletLiftStep
  rw [jacobiStepLift_one,jacobiStepLift_zero,dirichletPair_transfer a b E (fun j => (ha j).ne'),
    principalProjectiveAngle_smul hv (ha n).ne']
  rw [dirichletLiftOffset,dirichletLiftOffset,Finset.sum_range_succ,Int.cast_add]
  ring

theorem dirichletLiftStep_continuousOn_all (a b : ℤ → ℝ) (E : ℝ) (ha : ∀ j, 0 < a j)
    (n : ℕ) : ContinuousOn (dirichletLiftStep a b E n) (Icc (0 : ℝ) 1) :=
  continuousOn_const.add (jacobiStepLift_continuousOn_all _ _ _ _ (ha n)
    (dirichletPair_ne_zero a b E ha n))

theorem dirichletLiftStep_projects_all (a b : ℤ → ℝ) (E : ℝ) (ha : ∀ j, 0 < a j)
    (n : ℕ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    fourier 1 (dirichletLiftStep a b E n u : AddCircle (1 : ℝ)) =
      realProjectiveValue ((jacobiSuspensionMatrix E (b n) (a ((n : ℤ)-1)) (a n) u).mulVec
        (dirichletPair a b E n)) := by
  have hi : (((dirichletLiftOffset a b E n : ℤ) : ℝ) : AddCircle (1 : ℝ)) = 0 :=
    (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨dirichletLiftOffset a b E n,by simp⟩
  rw [dirichletLiftStep,AddCircle.coe_add,hi,zero_add,jacobiStepLift_projects_all _ _ _ _ (ha ((n : ℤ)-1)) (ha n)
    (dirichletPair_ne_zero a b E ha n) hu]

theorem dirichletGlobalLift_on_strip_all (a b : ℤ → ℝ) (E : ℝ) (ha : ∀ j, 0 < a j)
    (n : ℕ) (u : ℝ) (hu : u ∈ Icc (n : ℝ) ((n : ℝ)+1)) :
    dirichletGlobalLift a b E u = dirichletLiftStep a b E n (u-n) := by
  by_cases hu₁ : u < (n : ℝ)+1
  · have hn := (Nat.floor_eq_iff (show 0 ≤ u from (Nat.cast_nonneg n).trans hu.1)).mpr ⟨hu.1,hu₁⟩
    rw [dirichletGlobalLift,hn]
  · have he : u = (n : ℝ)+1 := le_antisymm hu.2 (le_of_not_gt hu₁)
    rw [he,dirichletGlobalLift,← Nat.cast_succ,Nat.floor_natCast,sub_self,Nat.cast_succ,
      show (n : ℝ)+1-n = 1 by ring,dirichletLiftStep_join_all a b E ha]

theorem dirichletGlobalLift_continuousOn_all (a b : ℤ → ℝ) (E : ℝ) (ha : ∀ j, 0 < a j) :
    ContinuousOn (dirichletGlobalLift a b E) (Ici 0) := by
  let S := fun n : ℕ => Icc (n : ℝ) ((n : ℝ)+1)
  have hS (n : ℕ) : IsClosed (S n) := isClosed_Icc
  have hC (n : ℕ) : ContinuousOn (dirichletGlobalLift a b E) (S n) := by
    have hc := (dirichletLiftStep_continuousOn_all a b E ha n).comp
      (continuous_id.sub continuous_const).continuousOn
      (show MapsTo (fun u : ℝ => u-(n : ℝ)) (S n) (Icc 0 1) from by
        intro u hu
        exact ⟨sub_nonneg.mpr hu.1,by linarith [hu.2]⟩)
    exact hc.congr (dirichletGlobalLift_on_strip_all a b E ha n)
  intro u hu
  let n := ⌊u⌋₊
  have h₀ : (n : ℝ) ≤ u := Nat.floor_le hu
  have h₁ : u < (n : ℝ)+1 := Nat.lt_floor_add_one u
  have hun : u ∈ S n := ⟨h₀,h₁.le⟩
  by_cases hn : n = 0
  · have hsub : S n ∈ 𝓝[Ici 0] u := by
      rw [hn]
      have hmem : ∀ᶠ v in 𝓝[Ici 0] u, v ∈ Ici (0 : ℝ) := self_mem_nhdsWithin
      have hup : ∀ᶠ v in 𝓝[Ici 0] u, v ∈ Iio (1 : ℝ) :=
        nhdsWithin_le_nhds (Iio_mem_nhds (by simpa [hn] using h₁))
      filter_upwards [hmem,hup] with v hv hv'
      exact ⟨by simpa using hv,by simpa using (show v < 1 from hv').le⟩
    exact (hC n u hun).mono_of_mem_nhdsWithin hsub
  · have hpred : ((n-1 : ℕ) : ℝ) = (n : ℝ)-1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]
    have hsub : S (n-1) ∪ S n ∈ 𝓝 u := by
      refine mem_of_superset (Ioo_mem_nhds (show (n : ℝ)-1 < u by linarith) h₁) ?_
      intro v hv
      by_cases hv₀ : v ≤ (n : ℝ)
      · left
        change v ∈ Icc ((n-1 : ℕ) : ℝ) (((n-1 : ℕ) : ℝ)+1)
        rw [hpred]
        exact ⟨hv.1.le,by linarith⟩
      · exact Or.inr ⟨le_of_not_ge hv₀,hv.2.le⟩
    exact (((hC (n-1)).union_of_isClosed (hC n) (hS _) (hS _)) u (Or.inr hun)).continuousAt hsub
      |>.continuousWithinAt


#print axioms jacobiStepLift_continuousOn_all
#print axioms jacobiStepLift_projects_all
#print axioms principalProjectiveAngle_half_floor_all
#print axioms dirichletPair_next_first_ne_zero
#print axioms dirichletGlobalLift_continuousOn_all
#print axioms dirichletLiftStep_projects_all

end ExtendedHarper
