import ExtendedHarper.RationalCellFourier

/-! The longitudinal Bloch transform of the actual eastward directed
row shifts, prior to rephasing the finite cell. -/

noncomputable section
namespace ExtendedHarper
open MeasureTheory Filter
open scoped Matrix

def rationalRowHop (p : ℤ) (q : ℕ) (_hq : 0 < q) (φ : ℝ) (v : Site) : RowOperator :=
  weightedRowShift v.1 (fun j => eastwardWeight (rationalFlux p q) j v (φ : AddCircle PhasePeriod))
    1 zero_le_one (fun j => le_of_eq (eastwardWeight_norm _ j _ _))

private theorem rationalRowHop_point (p : ℤ) (q : ℕ) (hq : 0 < q) (φ : ℝ) (v : Site) (a : ℤ) :
    rationalRowHop p q hq φ v (lp.single 2 a (1 : ℂ)) =
      eastwardWeight (rationalFlux p q) (a-v.1) v (φ : AddCircle PhasePeriod) •
        lp.single 2 (a-v.1) (1 : ℂ) := by
  classical
  ext j
  change eastwardWeight (rationalFlux p q) j v (φ : AddCircle PhasePeriod) *
     (lp.single 2 a (1 : ℂ) : Row) (j+v.1) =
     eastwardWeight (rationalFlux p q) (a-v.1) v (φ : AddCircle PhasePeriod) *
       (lp.single 2 (a-v.1) (1 : ℂ) : Row) j
  by_cases h : j = a-v.1
  · subst j
    simp
  · have hn : j+v.1 ≠ a := by omega
    simp only [lp.single_apply_ne (E := fun _ : ℤ => ℂ) 2 a _ hn,
      lp.single_apply_ne (E := fun _ : ℤ => ℂ) 2 (a-v.1) _ h,mul_zero]

private theorem rationalRowHop_phase_reduce (p : ℤ) (q : ℕ) (hq : 0 < q) (φ : ℝ) (v : Site) (n : ℤ) :
    eastwardWeight (rationalFlux p q) n v (φ : AddCircle PhasePeriod) =
      eastwardWeight (rationalFlux p q) ((blockIndex q hq n).val : ℤ) v (φ : AddCircle PhasePeriod) := by
  have he (k : ℤ) :
      blockHopPhase (rationalFlux p q) 0 φ k v =
        eastwardWeight (rationalFlux p q) k v (φ : AddCircle PhasePeriod) := by
    simpa [Reflection.phase] using blockHopPhase_eq_eastward (rationalFlux p q) 0 φ k v
  rw [← he,← he,blockHopPhase_site_reduce]

private theorem longitudinalBloch_hop_point (p : ℤ) (q : ℕ) (hq : 0 < q) (φ : ℝ) (v : Site)
    (n : ℤ) (j : Fin q) :
    longitudinalBloch hq (rationalRowHop p q hq φ v (lp.single 2 n (1 : ℂ))) j =
      eastwardWeight (rationalFlux p q) (j.val : ℤ) v (φ : AddCircle PhasePeriod) •
        characterMul (longitudinalCell q ((j.val : ℤ)+v.1))
          (longitudinalBloch hq (lp.single 2 n (1 : ℂ)) (blockIndex q hq ((j.val : ℤ)+v.1))) := by
  classical
  let e := rationalCellEquiv q hq
  let b := (e (n-v.1)).1
  let k := (e (n-v.1)).2
  let d := longitudinalCell q ((k.val : ℤ)+v.1)
  let l := blockIndex q hq ((k.val : ℤ)+v.1)
  have hb : e.symm (b,k) = n-v.1 := e.symm_apply_apply (n-v.1)
  have he₁ : e n = (b+d,l) := by
    have hx := rationalCellEquiv_shift q hq b k v.1
    change e (e.symm (b,k)+v.1) = (b+d,l) at hx
    rwa [hb,sub_add_cancel] at hx
  have he₂ : e.symm (b+d,l) = n := by rw [← he₁,e.symm_apply_apply]
  rw [rationalRowHop_point,map_smul]
  have hB := longitudinalBloch_point hq b k
  have hA := longitudinalBloch_point hq (b+d) l
  change longitudinalBloch hq (lp.single 2 (e.symm (b,k)) (1 : ℂ)) = _ at hB
  change longitudinalBloch hq (lp.single 2 (e.symm (b+d,l)) (1 : ℂ)) = _ at hA
  rw [hb] at hB
  rw [he₂] at hA
  rw [hB,hA]
  by_cases hj : j = k
  · subst j
    rw [show blockIndex q hq ((k.val : ℤ)+v.1) = l from rfl]
    simp only [lp.coeFn_smul,Pi.smul_apply,lp.single_apply_self]
    change (eastwardWeight (rationalFlux p q) (n-v.1) v (φ : AddCircle PhasePeriod) •
      (@fourierLp PhasePeriod phasePeriod_pos 2 _ (-b))) =
      eastwardWeight (rationalFlux p q) (k.val : ℤ) v (φ : AddCircle PhasePeriod) •
        characterMul d (@fourierLp PhasePeriod phasePeriod_pos 2 _ (-(b+d)))
    rw [characterMul_fourier,show d+(-(b+d)) = -b by ring,
      rationalRowHop_phase_reduce p q hq φ v (n-v.1)]
    rfl
  · have hn : blockIndex q hq ((j.val : ℤ)+v.1) ≠ l := by
      intro he
      apply hj
      apply (blockSiteShift q hq v.1).injective
      exact he
    simp only [lp.coeFn_smul,Pi.smul_apply,lp.single_apply_ne (E := fun _ : Fin q => PhaseFibre)
      2 k _ hj,lp.single_apply_ne (E := fun _ : Fin q => PhaseFibre) 2 l _ hn,smul_zero,map_zero]

theorem longitudinalBloch_hop (p : ℤ) (q : ℕ) (hq : 0 < q) (φ : ℝ) (v : Site)
    (f : Row) (j : Fin q) :
    longitudinalBloch hq (rationalRowHop p q hq φ v f) j =
      eastwardWeight (rationalFlux p q) (j.val : ℤ) v (φ : AddCircle PhasePeriod) •
        characterMul (longitudinalCell q ((j.val : ℤ)+v.1))
          (longitudinalBloch hq f (blockIndex q hq ((j.val : ℤ)+v.1))) := by
  let U := (longitudinalBloch hq).toLinearIsometry.toContinuousLinearMap
  let ev (j : Fin q) := lp.evalCLM ℂ (fun _ : Fin q => PhaseFibre) 2 j
  let A : Row →L[ℂ] PhaseFibre := (ev j).comp (U.comp (rationalRowHop p q hq φ v))
  let B : Row →L[ℂ] PhaseFibre := eastwardWeight (rationalFlux p q) (j.val : ℤ) v (φ : AddCircle PhasePeriod) •
    (characterMul (longitudinalCell q ((j.val : ℤ)+v.1))).comp
      ((ev (blockIndex q hq ((j.val : ℤ)+v.1))).comp U)
  suffices h : A = B from congrArg (fun V : Row →L[ℂ] PhaseFibre => V f) h
  apply lp.ext_continuousLinearMap (by norm_num)
  intro n
  apply ContinuousLinearMap.ext
  intro z
  change A (lp.single 2 n z) = B (lp.single 2 n z)
  have hz : (lp.single 2 n z : Row) = z • lp.single 2 n (1 : ℂ) := by
    rw [← lp.single_smul,smul_eq_mul,mul_one]
  rw [hz,map_smul,map_smul]
  congr 1
  exact longitudinalBloch_hop_point p q hq φ v n j

#print axioms longitudinalBloch_hop

end ExtendedHarper
