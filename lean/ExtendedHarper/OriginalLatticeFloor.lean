import ExtendedHarper.IrrationalFloor
import ExtendedHarper.RestoringSymmetries

/-! Transfer the restoring-path spectral floor back to the original lattice
as in the last sentence of the proof in §4.2. In the degenerate case the
vertical log prescription genuinely attains minus infinity at the atom. -/

noncomputable section
open Set MeasureTheory Filter Topology
namespace ExtendedHarper

local instance : Nontrivial PlaneOperator := ⟨⟨0,1,by
  intro he
  have hu := congrArg (fun A : PlaneOperator => A (lp.single 2 (0 : Site) 1) 0) he
  simp only [zero_apply,one_apply_eq_self,lp.coeFn_zero,Pi.zero_apply,lp.single_apply_self] at hu
  exact zero_ne_one hu⟩⟩

private theorem originalFloor_spectrum_transfer (α : ℝ) (t u : Hoppings)
    (hμ : siteEnergyMeasure (hamiltonian α t) (hamiltonian_selfAdjoint α t) =
      siteEnergyMeasure (hamiltonian α u) (hamiltonian_selfAdjoint α u)) :
    realSpectrum (hamiltonian α t) ⊆ realSpectrum (hamiltonian α u) := by
  intro E hE hnot
  have hclosed : IsClosed (realSpectrum (hamiltonian α u)) :=
    (spectrum.isClosed _).preimage Complex.continuous_ofReal
  have hcomp : E ∈ (realSpectrum (hamiltonian α u))ᶜ := fun he => he hnot
  obtain ⟨δ,hδ,hsub⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl E hcomp
  have hpos := siteEnergyMeasure_Ioo_pos α t E (E-δ) (E+δ)
    (by linarith) (by linarith) hE
  rw [hμ, siteEnergyMeasure, Measure.map_apply continuous_subtype_val.measurable measurableSet_Ioo] at hpos
  have hempty : Subtype.val ⁻¹' Ioo (E-δ) (E+δ) =
      (∅ : Set (spectrum ℝ (hamiltonian α u))) := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro e he
    change E-δ < (e : ℝ) ∧ (e : ℝ) < E+δ at he
    apply hsub (Metric.mem_ball.mpr _)
    · rw [realSpectrum_eq_real_algebraSpectrum _ (hamiltonian_selfAdjoint α u)]
      exact e.property
    · rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [he.1,he.2]
  rw [hempty,measure_empty] at hpos
  exact (lt_irrefl (0 : ENNReal)) hpos

theorem originalFloor_realSpectrum_eq_of_siteEnergyMeasure_eq (α : ℝ) (t u : Hoppings)
    (hμ : siteEnergyMeasure (hamiltonian α t) (hamiltonian_selfAdjoint α t) =
      siteEnergyMeasure (hamiltonian α u) (hamiltonian_selfAdjoint α u)) :
    realSpectrum (hamiltonian α t) = realSpectrum (hamiltonian α u) :=
  Set.Subset.antisymm (originalFloor_spectrum_transfer α t u hμ)
    (originalFloor_spectrum_transfer α u t hμ.symm)

/-- The site spectral probability at the zero operator is exactly the atom at 0. -/
theorem originalFloor_zero_siteEnergyMeasure (hH : IsSelfAdjoint (0 : PlaneOperator)) :
    siteEnergyMeasure 0 hH = Measure.dirac (0 : ℝ) := by
  ext s hs
  rw [siteEnergyMeasure,Measure.map_apply continuous_subtype_val.measurable hs,Measure.dirac_apply' _ hs]
  have hz (e : spectrum ℝ (0 : PlaneOperator)) : (e : ℝ) = 0 := by
    simpa only [spectrum.zero_eq, mem_singleton_iff] using e.property
  by_cases h : (0 : ℝ) ∈ s
  · have hh : Subtype.val ⁻¹' s = (Set.univ : Set (spectrum ℝ (0 : PlaneOperator))) := by
      ext e
      simp [hz e,h]
    simp [hh,h]
  · have hh : Subtype.val ⁻¹' s = (∅ : Set (spectrum ℝ (0 : PlaneOperator))) := by
      ext e
      simp [hz e,h]
    simp [hh,h]

/-- The actual real-energy vertical prescription at the atom, not Lean's real log at 0. -/
theorem originalFloor_logPotential_dirac_zero :
    siteLogPotential (Measure.dirac (0 : ℝ)) 0 = ⊥ := by
  apply le_antisymm _ bot_le
  by_contra! hn
  obtain ⟨b,_,hb⟩ := EReal.lt_iff_exists_real_btwn.mp hn
  have hh := verticalHeight_tendsto.eventually (Iio_mem_nhds (Real.exp_pos b))
  obtain ⟨n,hn'⟩ := hh.exists
  have hle : siteLogPotential (Measure.dirac (0 : ℝ)) 0 ≤ (b : EReal) := by
    apply (iInf_le _ n).trans
    apply EReal.coe_le_coe_iff.mpr
    unfold siteLogPotentialOffReal
    rw [integral_dirac]
    have himg : ‖verticalEnergy 0 n - (↑(0 : ℝ) : ℂ)‖ = verticalHeight n := by
      simp [verticalEnergy, Complex.norm_real, abs_of_pos (verticalHeight_pos n)]
    rw [himg]
    exact (Real.log_le_iff_le_exp (verticalHeight_pos n)).2 (le_of_lt hn')
  exact hb.not_ge hle

/-- Extended-real convention for the spectral floor, including C=0. -/
def originalFloor_extendedLog (C : ℝ) : EReal :=
  if C = 0 then ⊥ else (Real.log C : EReal)

/-- Both bounds of the manuscript's §4.2 theorem for the original hopping
strengths, using the endpoint of Proposition 2.1 (including (H=0)). -/
theorem irrationalOriginalLattice_floor (α : ℝ) (hα : Irrational α) (t : Hoppings) (E : ℝ) :
    let H := hamiltonian α t
    let U := siteLogPotential (siteEnergyMeasure H (hamiltonian_selfAdjoint α t)) E
    originalFloor_extendedLog (restoringC t) ≤ U ∧
      ((E : ℂ) ∈ spectrum ℂ H → U = originalFloor_extendedLog (restoringC t)) := by
  dsimp only
  by_cases hn : t.east ≠ 0 ∨ t.north ≠ 0 ∨ t.southeast ≠ 0 ∨ t.northeast ≠ 0
  · have hC := restoringC_pos t hn
    obtain ⟨x,y,hx,hy,_,_,hμ⟩ := restoring_endpoint t
    let u := restoringHops (restoringC t) (restoringD t) x y 1
    have hspec := originalFloor_realSpectrum_eq_of_siteEnergyMeasure_eq α t u (hμ α)
    have h₁ : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_refl 1⟩
    have hfloor := irrationalPlane_floor hα hC (restoringC_ge_abs t)
      ((restoringC_add_D t).symm ▸ hx) ((restoringC_add_D t).symm ▸ hy) h₁ E
    rw [hμ α,originalFloor_extendedLog,ite_eq_right hC.ne']
    exact ⟨hfloor.1,fun hE => hfloor.2 (show E ∈ realSpectrum (hamiltonian α u) from hspec ▸ hE)⟩
  · push Not at hn
    have ht : t = ⟨0,0,0,0⟩ := by
      cases t
      simp_all
    subst t
    have hC0 : restoringC (⟨0,0,0,0⟩ : Hoppings) = 0 := by simp [restoringC,magnitude]
    have hH0 : hamiltonian α ⟨0,0,0,0⟩ = 0 := by
      ext f p
      rw [hamiltonian_apply]
      simp
    generalize hamiltonian_selfAdjoint α (⟨0,0,0,0⟩ : Hoppings) = hH
    rw [hC0,originalFloor_extendedLog,ite_eq_left rfl]
    refine ⟨bot_le,?_⟩
    revert hH
    rw [hH0]
    intro hH hE
    rw [spectrum.zero_eq] at hE
    have hE0 : E = 0 := Complex.ofReal_injective (by simpa using hE)
    rw [hE0,originalFloor_zero_siteEnergyMeasure,originalFloor_logPotential_dirac_zero]

/-- Full statement of “Value on the spectrum” in manuscript §4.2:
the restoring-path bounds and their original-lattice counterparts. -/
theorem irrationalLattice_valueOnSpectrum (α : ℝ) (hα : Irrational α) :
    (∀ {C D x y s : ℝ}, 0 < C → |D| ≤ C → |x| ≤ C+D → |y| ≤ C+D →
      s ∈ Icc 0 1 → ∀ E : ℝ,
        let t := restoringHops C D x y s
        let H := hamiltonian α t
        let U := siteLogPotential (siteEnergyMeasure H (hamiltonian_selfAdjoint α t)) E
        (Real.log C : EReal) ≤ U ∧ ((E : ℂ) ∈ spectrum ℂ H → U = (Real.log C : EReal))) ∧
    (∀ (t : Hoppings) (E : ℝ),
      let H := hamiltonian α t
      let U := siteLogPotential (siteEnergyMeasure H (hamiltonian_selfAdjoint α t)) E
      originalFloor_extendedLog (restoringC t) ≤ U ∧
        ((E : ℂ) ∈ spectrum ℂ H → U = originalFloor_extendedLog (restoringC t))) :=
  ⟨fun hC hD hx hy hs E => irrationalPlane_floor hα hC hD hx hy hs E,
    irrationalOriginalLattice_floor α hα⟩

#print axioms originalFloor_realSpectrum_eq_of_siteEnergyMeasure_eq
#print axioms originalFloor_zero_siteEnergyMeasure
#print axioms originalFloor_logPotential_dirac_zero
#print axioms irrationalOriginalLattice_floor
#print axioms irrationalLattice_valueOnSpectrum
end ExtendedHarper
