import ExtendedHarper.RationalBlochSpectrum
import ExtendedHarper.RationalBandBound

/-! The rational plane spectrum consists exactly of energies where
some distributed-wrap magnetic block determinant vanishes. -/

noncomputable section
namespace ExtendedHarper
open Filter MeasureTheory

theorem rationalRow_spectrum_iff (p : ℤ) (q : ℕ) (hq : 0 < q) (φ : ℝ)
    (t : Hoppings) (E : ℝ) :
    (E : ℂ) ∈ spectrum ℂ (eastwardJacobiOperator (rationalFlux p q) t (φ : AddCircle PhasePeriod)) ↔
      ∃ θ : ℝ, rationalCharacteristic p q hq θ φ t (E : ℂ) = 0 := by
  let J := eastwardJacobiOperator (rationalFlux p q) t (φ : AddCircle PhasePeriod)
  let A : RowOperator := (E : ℂ) • 1-J
  let M (ψ : AddCircle PhasePeriod) : Matrix (Fin q) (Fin q) ℂ :=
    (E : ℂ) • 1-boundaryCircleBlock p q hq ψ φ t
  have h := (rationalRow_BlochIntertwines p q hq φ t).residual E
  have hA : IsSelfAdjoint A := by
    have hE : IsSelfAdjoint ((E : ℂ) • (1 : RowOperator)) :=
      (show IsSelfAdjoint (E : ℂ) from Complex.conj_ofReal E).smul (by simp)
    have hJ : IsSelfAdjoint J := eastwardJacobiOperator_selfAdjoint _ _ _
    rw [ContinuousLinearMap.isSelfAdjoint_iff'] at hE hJ ⊢
    unfold A
    rw [map_sub, hE, hJ]
  have hM : Continuous M := continuous_const.sub (continuous_boundaryCircleBlock p q hq φ t)
  have hdet (θ : ℝ) : (M (((q : ℝ)*θ : ℝ) : AddCircle PhasePeriod)).det =
      rationalCharacteristic p q hq θ φ t (E : ℂ) := by
    unfold M
    rw [boundaryCircleBlock_real,rationalBoundaryBlock_residual_det]
  change ¬ IsUnit A ↔ _
  constructor
  · intro hnu
    by_contra! hnonzero
    apply hnu (isUnit_of_bloch_det_nonzero hA hM h _)
    intro ψ
    obtain ⟨r,rfl⟩ := QuotientAddGroup.mk_surjective ψ
    have he : (q : ℝ)*(r/q) = r := by
      have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
      field_simp
    have hh := hdet (r/q)
    rw [he] at hh
    exact hh.symm ▸ hnonzero (r/q)
  · rintro ⟨θ,hθ⟩
    apply not_isUnit_of_bloch_det_zero hM h ((((q : ℝ)*θ : ℝ) : AddCircle PhasePeriod)) _ ((hdet θ).trans hθ)
    unfold M
    rw [boundaryCircleBlock_real]
    exact (Matrix.isHermitian_one.smul (k := (E : ℂ)) (Complex.conj_ofReal E)).sub
      (rationalBoundaryBlock_isHermitian p q hq ((q : ℝ)*θ) φ t)

theorem eastward_transverseActsBy_all (α : ℝ) (t : Hoppings) :
    TransverseActsBy (landauHamiltonian α t) (eastwardJacobiOperator α t) := by
  intro x
  filter_upwards [ae_all_iff.mpr (transverse_jacobi_row α t x)] with φ h
  intro f hf j
  rw [h j,eastwardJacobiOperator_apply]
  exact congrArg (fun g => jacobiRowAction α t φ g j) (funext hf)

theorem rationalPlane_spectrum_iff (p : ℤ) (q : ℕ) (hq : 0 < q) (t : Hoppings) (E : ℝ) :
    (E : ℂ) ∈ spectrum ℂ (hamiltonian (rationalFlux p q) t) ↔
      ∃ θ φ : ℝ, rationalCharacteristic p q hq θ φ t (E : ℂ) = 0 := by
  let α := rationalFlux p q
  let L := landauHamiltonian α t
  let J := eastwardJacobiOperator α t
  rw [← spectrum_eq_of_landauGauge_intertwines α _ _ (landauGauge_intertwines_H α t)]
  have hL := selfAdjoint_of_landauGauge_intertwines α L _ (hamiltonian_selfAdjoint α t)
    (landauGauge_intertwines_H α t)
  have hJ := eastwardJacobiOperator_continuous α t
  have hJs := eastwardJacobiOperator_selfAdjoint α t
  have hLJ := eastward_transverseActsBy_all α t
  constructor
  · intro hE
    by_contra! hn
    apply not_mem_spectrum_of_fibre_resolvents L J hL hJ hLJ E _ hE
    intro ψ
    obtain ⟨φ,rfl⟩ := QuotientAddGroup.mk_surjective ψ
    intro hr
    obtain ⟨θ,hθ⟩ := (rationalRow_spectrum_iff p q hq φ t E).1 hr
    exact hn θ φ hθ
  · rintro ⟨θ,φ,hθ⟩
    exact mem_spectrum_of_fibre_spectral L J hJ hJs hLJ E (φ : AddCircle PhasePeriod)
      ((rationalRow_spectrum_iff p q hq φ t E).2 ⟨θ,hθ⟩)

theorem rationalCharacteristic_norm_le_on_plane_spectrum (p : ℤ) (q : ℕ) (hq : 0 < q)
    (hpq : Int.gcd (q : ℤ) p = 1) {C D x y s : ℝ} (hC : 0 < C) (hD : |D| ≤ C)
    (hx : |x| ≤ C+D) (hy : |y| ≤ C+D) (hs : s ∈ Set.Icc 0 1) (E θ φ : ℝ)
    (hE : (E : ℂ) ∈ spectrum ℂ (hamiltonian (rationalFlux p q) (restoringHops C D x y s))) :
    ‖rationalCharacteristic p q hq θ φ (restoringHops C D x y s) (E : ℂ)‖ ≤ 24*C^q := by
  obtain ⟨θ₀,φ₀,hzero⟩ := (rationalPlane_spectrum_iff p q hq _ E).1 hE
  exact rationalCharacteristic_norm_le_on_block_zero p q hq hpq hC hD hx hy hs E θ φ θ₀ φ₀ hzero

#print axioms rationalPlane_spectrum_iff
#print axioms rationalCharacteristic_norm_le_on_plane_spectrum

end ExtendedHarper
