import ExtendedHarper.JacobiOperator
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-! The norm-continuous Jacobi family and its longitudinal covariance
under rotation by (2π α), as used in §2.2. -/

noncomputable section

namespace ExtendedHarper

open Set
open scoped ComplexConjugate

private def bareLongitudinalHop (α : ℝ) (v : Site) : RowOperator :=
  weightedRowShift v.1 (fun j => intMagneticPhase α (landauExponent v (j,0))) 1
    (by norm_num) (fun _ => (intMagneticPhase_norm _ _).le)

private def phasedLongitudinalHop (α : ℝ) (v : Site) (φ : AddCircle PhasePeriod) : RowOperator :=
  (fourier v.2 φ) • bareLongitudinalHop α v

def phasedLongitudinalPair (α r : ℝ) (v : Site) (φ : AddCircle PhasePeriod) : RowOperator :=
  (r : ℂ) • (phasedLongitudinalHop α v φ + phasedLongitudinalHop α (-v) φ)

theorem phasedLongitudinalPair_apply (α r : ℝ) (v : Site) (φ : AddCircle PhasePeriod)
    (f : Row) (j : ℤ) :
    phasedLongitudinalPair α r v φ f j = (r : ℂ) *
      (eastwardWeight α j v φ * f (j+v.1) + eastwardWeight α j (-v) φ * f (j-v.1)) := by
  have hh (q : Site) : phasedLongitudinalHop α q φ f j =
      eastwardWeight α j q φ * f (j+q.1) := by
    change fourier q.2 φ * bareLongitudinalHop α q f j = _
    unfold bareLongitudinalHop eastwardWeight
    rw [weightedRowShift_apply, mul_left_comm, ← mul_assoc]
  simp only [phasedLongitudinalPair, add_apply, smul_apply, lp.coeFn_add, lp.coeFn_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, hh, Prod.fst_neg, sub_eq_add_neg]

theorem phasedLongitudinalPair_continuous (α r : ℝ) (v : Site) :
    Continuous (phasedLongitudinalPair α r v) := by
  have hs (q : Site) : Continuous (phasedLongitudinalHop α q) :=
    (fourier q.2).continuous.smul continuous_const
  unfold phasedLongitudinalPair
  exact (continuous_const (y := (r : ℂ))).smul ((hs v).add (hs (-v)))

private theorem row_eq_phased_pairs (α : ℝ) (t : Hoppings) (φ : AddCircle PhasePeriod) :
    eastwardJacobiOperator α t φ =
      phasedLongitudinalPair α t.east (1,0) φ + phasedLongitudinalPair α t.north (0,1) φ +
      phasedLongitudinalPair α t.southeast (1,-1) φ + phasedLongitudinalPair α t.northeast (1,1) φ := by
  ext f j
  rw [eastwardJacobiOperator_apply]
  have hh (v : Site) : phasedLongitudinalHop α v φ f j =
      eastwardWeight α j v φ * f (j+v.1) := by
    change fourier v.2 φ * bareLongitudinalHop α v f j = _
    unfold bareLongitudinalHop eastwardWeight
    rw [weightedRowShift_apply, mul_left_comm, ← mul_assoc]
  simp only [phasedLongitudinalPair, add_apply, smul_apply, lp.coeFn_add, lp.coeFn_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, hh]
  rw [show j + (-(1,0) : Site).1 = j-1 from rfl,
    show j + (-(1,-1) : Site).1 = j-1 from rfl,
    show j + (-(1,1) : Site).1 = j-1 from rfl,
    show j + (-(0,1) : Site).1 = j from by simp]
  -- Rearrange each conjugate pair exactly as in the pointwise Fourier formula.
  simp only [jacobiRowAction, eastwardBond, eastwardSiteEnergy, eastwardWeight_neg,
    eastwardWeight_east, add_zero, sub_zero, map_one, one_mul, map_add, map_mul,
    Complex.conj_ofReal, Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hreal (q : ℂ) : q + conj q = 2 * (q.re : ℂ) := by
    simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat] using Complex.add_conj q
  linear_combination -((t.north : ℂ) * f j) * hreal (eastwardWeight α j (0,1) φ)

theorem eastwardJacobiOperator_continuous (α : ℝ) (t : Hoppings) :
    Continuous (fun φ => eastwardJacobiOperator α t φ) := by
  simp_rw [row_eq_phased_pairs]
  have hs (v : Site) : Continuous (phasedLongitudinalHop α v) :=
    (fourier v.2).continuous.smul continuous_const
  have hp (r : ℝ) (v : Site) : Continuous (phasedLongitudinalPair α r v) := by
    unfold phasedLongitudinalPair
    exact (continuous_const (y := (r : ℂ))).smul ((hs v).add (hs (-v)))
  exact (((hp _ _).add (hp _ _)).add (hp _ _)).add (hp _ _)

/-- The phase rotation associated with translating longitudinally by (m). -/
def longitudinalRotation (α : ℝ) (m : ℤ) : AddCircle PhasePeriod :=
  (2 * Real.pi * α * (m : ℝ) : ℝ)

theorem longitudinalRotation_add (α : ℝ) (j k : ℤ) :
    longitudinalRotation α (j+k) = longitudinalRotation α j+longitudinalRotation α k := by
  unfold longitudinalRotation
  rw [← QuotientAddGroup.mk_add]
  congr 1
  push_cast
  ring

theorem longitudinalRotation_int_smul (α : ℝ) (j : ℤ) :
    j • longitudinalRotation α 1 = longitudinalRotation α j := by
  unfold longitudinalRotation
  rw [← QuotientAddGroup.mk_zsmul]
  congr 1
  push_cast
  rw [zsmul_eq_mul]
  ring

theorem longitudinalRotation_nat_smul (α : ℝ) (j : ℕ) :
    j • longitudinalRotation α 1 = longitudinalRotation α (j : ℤ) := by
  simpa only [Int.cast_natCast,natCast_zsmul] using longitudinalRotation_int_smul α (j : ℤ)

private theorem fourier_longitudinalRotation (α : ℝ) (m l : ℤ) :
    fourier l (longitudinalRotation α m) = intMagneticPhase α (2*m*l) := by
  unfold longitudinalRotation
  rw [fourier_coe_apply, intMagneticPhase]
  apply congrArg Complex.exp
  simp only [PhasePeriod, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_intCast]
  push_cast
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp [hp]

theorem eastwardWeight_rotate (α : ℝ) (j m : ℤ) (v : Site) (φ : AddCircle PhasePeriod) :
    eastwardWeight α j v (φ + longitudinalRotation α m) = eastwardWeight α (j+m) v φ := by
  unfold eastwardWeight
  have hφ : fourier v.2 (φ + longitudinalRotation α m) =
      fourier v.2 φ * fourier v.2 (longitudinalRotation α m) := by
    simp only [fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul]
  have hi : landauExponent v (j+m,0) = landauExponent v (j,0) + 2*m*v.2 := by
    simp only [landauExponent]
    ring
  rw [hφ, fourier_longitudinalRotation, hi, intMagneticPhase_add]
  ring

private theorem eastwardBond_rotate (α : ℝ) (t : Hoppings) (φ : AddCircle PhasePeriod) (j m : ℤ) :
    eastwardBond α t (φ + longitudinalRotation α m) j = eastwardBond α t φ (j+m) := by
  simp only [eastwardBond, eastwardWeight_rotate]

theorem eastwardSiteEnergy_rotate (α : ℝ) (t : Hoppings)
    (φ : AddCircle PhasePeriod) (j m : ℤ) :
    eastwardSiteEnergy α t (φ + longitudinalRotation α m) j = eastwardSiteEnergy α t φ (j+m) := by
  simp only [eastwardSiteEnergy, eastwardWeight_rotate]

/-- Longitudinal shift (z_j mapsto z_{j+m}). -/
def longitudinalShift (m : ℤ) : RowOperator :=
  weightedRowShift m (fun _ => 1) 1 (by norm_num) (by simp)

@[simp] theorem longitudinalShift_apply (m : ℤ) (f : Row) (j : ℤ) :
    longitudinalShift m f j = f (j+m) := by simp [longitudinalShift]

theorem longitudinalShift_inverse (m : ℤ) :
    longitudinalShift m * longitudinalShift (-m) = 1 := by
  ext f j
  change longitudinalShift m (longitudinalShift (-m) f) j = f j
  simp

theorem longitudinalShift_unit (m : ℤ) : IsUnit (longitudinalShift m) :=
  Units.isUnit ⟨longitudinalShift m, longitudinalShift (-m), longitudinalShift_inverse m,
    by simpa only [neg_neg] using longitudinalShift_inverse (-m)⟩

theorem eastwardJacobiOperator_rotate (α : ℝ) (t : Hoppings) (φ : AddCircle PhasePeriod) (m : ℤ) :
    eastwardJacobiOperator α t (φ + longitudinalRotation α m) * longitudinalShift m =
      longitudinalShift m * eastwardJacobiOperator α t φ := by
  ext f j
  change eastwardJacobiOperator α t (φ + longitudinalRotation α m) (longitudinalShift m f) j =
    longitudinalShift m (eastwardJacobiOperator α t φ f) j
  simp only [longitudinalShift_apply, eastwardJacobiOperator_apply, jacobiRowAction,
    eastwardBond_rotate, eastwardSiteEnergy_rotate]
  rw [show j-1+m = j+m-1 by ring, show j+1+m = j+m+1 by ring]


private theorem spectrum_family_rotate (α : ℝ) (J : AddCircle PhasePeriod → RowOperator)
    (hrot : ∀ φ m, J (φ + longitudinalRotation α m) * longitudinalShift m =
      longitudinalShift m * J φ) (φ : AddCircle PhasePeriod) (m : ℤ) :
    spectrum ℂ (J (φ + longitudinalRotation α m)) =
      spectrum ℂ (J φ) := by
  obtain ⟨u, hu⟩ := longitudinalShift_unit m
  have h := hrot φ m
  rw [← hu] at h
  have h' := congrArg (fun A : RowOperator => A * (↑u⁻¹ : RowOperator)) h
  simp only [mul_assoc, Units.mul_inv, mul_one] at h'
  rw [h', ← mul_assoc, spectrum.units_conjugate]

private theorem denseRange_longitudinalRotation (α : ℝ) (hα : Irrational α) :
    DenseRange (longitudinalRotation α) := by
  have hp : 2 * Real.pi ≠ 0 := by positivity
  have h : Irrational ((2 * Real.pi * α) / PhasePeriod) := by
    convert hα using 1
    change (2 * Real.pi * α) / (2 * Real.pi) = α
    field_simp
  have hd := AddCircle.denseRange_zsmul_coe_iff.mpr h
  convert hd using 1
  ext m
  unfold longitudinalRotation
  rw [← QuotientAddGroup.mk_zsmul]
  congr 1
  rw [zsmul_eq_mul]
  ring

/-- Irrational longitudinal rotation has dense orbits. The spectra along
each orbit agree by translation, and closedness of spectral membership
for the norm-continuous family extends that equality to all phases. -/
theorem spectrum_family_eq_of_irrational (α : ℝ) (hα : Irrational α)
    (J : AddCircle PhasePeriod → RowOperator) (hJ : Continuous J)
    (hrot : ∀ φ m, J (φ + longitudinalRotation α m) * longitudinalShift m =
      longitudinalShift m * J φ) (φ ψ : AddCircle PhasePeriod) :
    spectrum ℂ (J φ) = spectrum ℂ (J ψ) := by
  have hsub (a b : AddCircle PhasePeriod) :
      spectrum ℂ (J a) ⊆ spectrum ℂ (J b) := by
    intro e he
    let S := {x | e ∈ spectrum ℂ (J x)}
    have hc : IsClosed S := by
      have hcont : Continuous (fun x => (algebraMap ℂ RowOperator e) - J x) :=
        continuous_const.sub hJ
      exact nonunits.isClosed.preimage hcont
    have hs : Set.range (fun m => a + longitudinalRotation α m) ⊆ S := by
      rintro x ⟨m,rfl⟩
      change e ∈ spectrum ℂ (J (a+longitudinalRotation α m))
      rwa [spectrum_family_rotate α J hrot]
    have hsur : Function.Surjective (fun x : AddCircle PhasePeriod => a + x) :=
      fun y => ⟨y-a, by abel⟩
    have hd := hsur.denseRange.comp (denseRange_longitudinalRotation α hα)
      (continuous_const.add continuous_id)
    have ht : closure (Set.range (fun m => a + longitudinalRotation α m)) ⊆ S :=
      hc.closure_subset_iff.mpr hs
    change DenseRange (fun m => a + longitudinalRotation α m) at hd
    rw [hd.closure_range] at ht
    exact ht (mem_univ b)
  exact le_antisymm (hsub φ ψ) (hsub ψ φ)

theorem spectrum_eastwardJacobi_eq_of_irrational (α : ℝ) (hα : Irrational α) (t : Hoppings)
    (φ ψ : AddCircle PhasePeriod) :
    spectrum ℂ (eastwardJacobiOperator α t φ) = spectrum ℂ (eastwardJacobiOperator α t ψ) :=
  spectrum_family_eq_of_irrational α hα _ (eastwardJacobiOperator_continuous α t)
    (eastwardJacobiOperator_rotate α t) φ ψ

#print axioms spectrum_eastwardJacobi_eq_of_irrational

#print axioms eastwardJacobiOperator_continuous
#print axioms eastwardJacobiOperator_rotate

end ExtendedHarper
