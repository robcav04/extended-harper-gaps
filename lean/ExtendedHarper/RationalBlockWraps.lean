import ExtendedHarper.RationalBlockSymmetries

/-! Translation and rephasing of the finite ring, used to isolate the
two whole-period winding variables. -/

noncomputable section

namespace ExtendedHarper

theorem blockIndex_add_compatible (q : ℕ) (hq : 0 < q) (j d : ℤ) :
    blockIndex q hq (((blockIndex q hq j).val : ℤ)+d) = blockIndex q hq (j+d) := by
  obtain ⟨k,hk⟩ := (blockIndex_eq_cast_iff q hq j (blockIndex q hq j)).mp rfl
  conv_rhs => rw [show j+d = (((blockIndex q hq j).val : ℤ)+d)+k*(q : ℤ) by linear_combination hk]
  rw [blockIndex_add_period]

def blockSiteShift (q : ℕ) (hq : 0 < q) (d : ℤ) : Equiv.Perm (Fin q) where
  toFun j := blockIndex q hq ((j.val : ℤ)+d)
  invFun j := blockIndex q hq ((j.val : ℤ)-d)
  left_inv j := by
    change blockIndex q hq (((blockIndex q hq ((j.val : ℤ)+d)).val : ℤ)+(-d)) = j
    rw [blockIndex_add_compatible,add_assoc,add_neg_cancel,add_zero,blockIndex_cast]
  right_inv j := by
    change blockIndex q hq (((blockIndex q hq ((j.val : ℤ)+(-d))).val : ℤ)+d) = j
    rw [blockIndex_add_compatible,add_assoc,neg_add_cancel,add_zero,blockIndex_cast]

theorem blockHopPhase_site_reduce (p : ℤ) (q : ℕ) (hq : 0 < q) (θ φ : ℝ) (j : ℤ) (v : Site) :
    blockHopPhase (rationalFlux p q) θ φ ((blockIndex q hq j).val : ℤ) v =
      blockHopPhase (rationalFlux p q) θ φ j v := by
  obtain ⟨k,hk⟩ := (blockIndex_eq_cast_iff q hq j (blockIndex q hq j)).mp rfl
  conv_rhs => rw [hk]
  rw [blockHopPhase_periodic_multiple p q hq.ne']

theorem rationalBlockHop_shift_transverse (p : ℤ) (q : ℕ) (hq : 0 < q) (θ φ : ℝ) (v : Site) :
    (rationalBlockHop p q hq θ φ v).submatrix (blockSiteShift q hq 1) (blockSiteShift q hq 1) =
      rationalBlockHop p q hq θ (φ+2*Real.pi*rationalFlux p q) v := by
  ext j l
  let e := blockSiteShift q hq 1
  unfold rationalBlockHop
  change (if blockIndex q hq (((e j).val : ℤ)+v.1) = e l then
      blockHopPhase (rationalFlux p q) θ φ ((e j).val : ℤ) v else 0) = _
  have hc : e (blockIndex q hq ((j.val : ℤ)+v.1)) =
      blockIndex q hq (((e j).val : ℤ)+v.1) := by
    change blockIndex q hq (((blockIndex q hq ((j.val : ℤ)+v.1)).val : ℤ)+1) =
      blockIndex q hq (((blockIndex q hq ((j.val : ℤ)+1)).val : ℤ)+v.1)
    rw [blockIndex_add_compatible,blockIndex_add_compatible]
    congr 1
    ring
  have hi : (blockIndex q hq (((e j).val : ℤ)+v.1) = e l) ↔
      blockIndex q hq ((j.val : ℤ)+v.1) = l := by
    rw [← hc,e.injective.eq_iff]
  have he : blockHopPhase (rationalFlux p q) θ φ ((e j).val : ℤ) v =
      blockHopPhase (rationalFlux p q) θ (φ+2*Real.pi*rationalFlux p q) (j.val : ℤ) v := by
    change blockHopPhase (rationalFlux p q) θ φ ((blockIndex q hq ((j.val : ℤ)+1)).val : ℤ) v = _
    rw [blockHopPhase_site_reduce]
    unfold blockHopPhase
    congr 1
    push_cast
    ring
  by_cases h : blockIndex q hq ((j.val : ℤ)+v.1) = l
  · rw [ite_eq_left h,ite_eq_left (hi.mpr h),he]
  · rw [ite_eq_right h,ite_eq_right (mt hi.mp h)]

/-- Translation of the ring implements the transverse phase advance. -/
theorem rationalMagneticBlock_shift_transverse (p : ℤ) (q : ℕ) (hq : 0 < q) (θ φ : ℝ)
    (t : Hoppings) :
    (rationalMagneticBlock p q hq θ φ t).submatrix (blockSiteShift q hq 1) (blockSiteShift q hq 1) =
      rationalMagneticBlock p q hq θ (φ+2*Real.pi*rationalFlux p q) t := by
  ext j l
  have he (v : Site) :
      rationalBlockHop p q hq θ φ v (blockSiteShift q hq 1 j) (blockSiteShift q hq 1 l) =
        rationalBlockHop p q hq θ (φ+2*Real.pi*rationalFlux p q) v j l :=
    congrArg (fun M : Matrix (Fin q) (Fin q) ℂ => M j l) (rationalBlockHop_shift_transverse p q hq θ φ v)
  simp only [Matrix.submatrix_apply,rationalMagneticBlock,rationalBlockPair,Matrix.add_apply,
    Matrix.smul_apply,he]

#print axioms rationalMagneticBlock_shift_transverse

def horizontalWrapStep (q : ℕ) : ℝ := 2*Real.pi/(q : ℝ)

def blockRephase (q : ℕ) (j : Fin q) : ℂ :=
  Reflection.phase (-((j.val : ℝ)*horizontalWrapStep q))

def phaseReindexedBlock (q : ℕ) (M : Matrix (Fin q) (Fin q) ℂ) : Matrix (Fin q) (Fin q) ℂ :=
  fun j l => blockRephase q j * M j l * (blockRephase q l)⁻¹

theorem rationalBlockHop_shift_longitudinal (p : ℤ) (q : ℕ) (hq : 0 < q) (θ φ : ℝ) (v : Site) :
    rationalBlockHop p q hq (θ+horizontalWrapStep q) φ v =
      phaseReindexedBlock q (rationalBlockHop p q hq θ φ v) := by
  ext j l
  unfold rationalBlockHop phaseReindexedBlock
  dsimp only
  by_cases h : blockIndex q hq ((j.val : ℤ)+v.1) = l
  · rw [ite_eq_left h,ite_eq_left h]
    obtain ⟨d,hd⟩ := (blockIndex_eq_cast_iff q hq _ _).mp h
    have hh : (v.1 : ℝ)=(l.val : ℝ)-(j.val : ℝ)+(d : ℝ)*(q : ℝ) := by
      have hh' : v.1=(l.val : ℤ)-(j.val : ℤ)+d*(q : ℤ) := by linarith only [hd]
      exact_mod_cast hh'
    have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    unfold blockRephase blockHopPhase
    rw [Reflection.phase_inv,← Reflection.phase_add,← Reflection.phase_add]
    simp only [Int.cast_natCast]
    have h := Reflection.phase_int_twopi d
    rw [show (v.1 : ℝ)*(θ+horizontalWrapStep q)+(v.2 : ℝ)*
          (φ+(2*(j.val : ℝ)+(v.1 : ℝ))*Real.pi*rationalFlux p q) =
        -((j.val : ℝ)*horizontalWrapStep q) +
          ((v.1 : ℝ)*θ+(v.2 : ℝ)*(φ+(2*(j.val : ℝ)+(v.1 : ℝ))*Real.pi*rationalFlux p q)) +
          -(-((l.val : ℝ)*horizontalWrapStep q)) + (d : ℝ)*(2*Real.pi) by
      unfold horizontalWrapStep
      field_simp
      linear_combination (2*Real.pi)*hh]
    rw [Reflection.phase_add,h,mul_one]
  · rw [ite_eq_right h,ite_eq_right h,mul_zero,zero_mul]

/-- Shifting the longitudinal phase by 2π/q only rephases the sites. -/
theorem rationalMagneticBlock_shift_longitudinal (p : ℤ) (q : ℕ) (hq : 0 < q) (θ φ : ℝ)
    (t : Hoppings) :
    rationalMagneticBlock p q hq (θ+horizontalWrapStep q) φ t =
      phaseReindexedBlock q (rationalMagneticBlock p q hq θ φ t) := by
  ext j l
  have he (v : Site) :
      rationalBlockHop p q hq (θ+horizontalWrapStep q) φ v j l =
        blockRephase q j * rationalBlockHop p q hq θ φ v j l * (blockRephase q l)⁻¹ :=
    congrArg (fun M : Matrix (Fin q) (Fin q) ℂ => M j l) (rationalBlockHop_shift_longitudinal p q hq θ φ v)
  simp only [phaseReindexedBlock,rationalMagneticBlock,rationalBlockPair,Matrix.add_apply,
    Matrix.smul_apply,smul_eq_mul,he]
  ring

open scoped Matrix

def rationalCharacteristic (p : ℤ) (q : ℕ) (hq : 0 < q) (θ φ : ℝ)
    (t : Hoppings) (z : ℂ) : ℂ :=
  Matrix.det ((z : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ)-rationalMagneticBlock p q hq θ φ t)

theorem rationalCharacteristic_shift_transverse (p : ℤ) (q : ℕ) (hq : 0 < q)
    (θ φ : ℝ) (t : Hoppings) (z : ℂ) :
    rationalCharacteristic p q hq θ (φ+2*Real.pi*rationalFlux p q) t z =
      rationalCharacteristic p q hq θ φ t z := by
  unfold rationalCharacteristic
  let e := blockSiteShift q hq 1
  have hM : (z • (1 : Matrix (Fin q) (Fin q) ℂ)-rationalMagneticBlock p q hq θ φ t).submatrix e e =
      z • 1-rationalMagneticBlock p q hq θ (φ+2*Real.pi*rationalFlux p q) t := by
    ext j l
    have h :=
      congrArg (fun M : Matrix (Fin q) (Fin q) ℂ => M j l) (rationalMagneticBlock_shift_transverse p q hq θ φ t)
    change rationalMagneticBlock p q hq θ φ t (e j) (e l) = _ at h
    simp only [Matrix.submatrix_apply,Matrix.sub_apply,Matrix.smul_apply,h,Matrix.one_apply,e.injective.eq_iff]
  rw [← hM,Matrix.det_submatrix_equiv_self]

theorem phaseReindexedBlock_det (q : ℕ) (M : Matrix (Fin q) (Fin q) ℂ) :
    Matrix.det (phaseReindexedBlock q M) = Matrix.det M := by
  let d := blockRephase q
  have hd (j : Fin q) : d j ≠ 0 := by unfold d blockRephase Reflection.phase; exact Complex.exp_ne_zero _
  have hM : phaseReindexedBlock q M = Matrix.diagonal d * M * Matrix.diagonal (fun j => (d j)⁻¹) := by
    ext i j
    simp only [phaseReindexedBlock,Matrix.mul_diagonal,Matrix.diagonal_mul]
    rfl
  rw [hM,Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,Matrix.det_diagonal]
  rw [mul_right_comm,← Finset.prod_mul_distrib]
  simp [hd]

/-- The Hamiltonian's characteristic Laurent function is invariant
under both whole-period wrap symmetries. -/
theorem rationalCharacteristic_shift_longitudinal (p : ℤ) (q : ℕ) (hq : 0 < q)
    (θ φ : ℝ) (t : Hoppings) (z : ℂ) :
    rationalCharacteristic p q hq (θ+horizontalWrapStep q) φ t z =
      rationalCharacteristic p q hq θ φ t z := by
  unfold rationalCharacteristic
  rw [rationalMagneticBlock_shift_longitudinal]
  let M := rationalMagneticBlock p q hq θ φ t
  have hM : z • (1 : Matrix (Fin q) (Fin q) ℂ)-phaseReindexedBlock q M =
      phaseReindexedBlock q (z • (1 : Matrix (Fin q) (Fin q) ℂ)-M) := by
    ext i j
    simp only [phaseReindexedBlock,Matrix.sub_apply,Matrix.smul_apply]
    by_cases hij : i = j
    · subst j
      have hi : blockRephase q i ≠ 0 := by unfold blockRephase Reflection.phase; exact Complex.exp_ne_zero _
      field_simp
    · simp [hij]
  rw [hM,phaseReindexedBlock_det]

#print axioms rationalCharacteristic_shift_transverse
#print axioms rationalCharacteristic_shift_longitudinal

end ExtendedHarper
