import ExtendedHarper.RationalCellWrap

/-! The ordinary Bloch transform of the actual longitudinal row,
using the same Fourier synthesis sign as the transverse transform. -/

noncomputable section
namespace ExtendedHarper
open Set Filter MeasureTheory
open scoped InnerProductSpace

abbrev BlochRows (q : ℕ) := lp (fun _ : Fin q => PhaseFibre) 2

private def cellPoint {q : ℕ} (hq : 0 < q) (j : Fin q) (k : ℤ) : ℂ →ₗᵢ[ℂ] Row where
  __ := (lp.singleContinuousLinearMap ℂ (fun _ : ℤ => ℂ) 2
    ((rationalCellEquiv q hq).symm (-k,j))).toLinearMap
  norm_map' z := by
    change ‖(lp.single 2 ((rationalCellEquiv q hq).symm (-k,j)) z : Row)‖ = ‖z‖
    exact lp.norm_single (E := fun _ : ℤ => ℂ) (p := 2) (by norm_num) _ z

private theorem cellPoint_orthogonal {q : ℕ} (hq : 0 < q) (j : Fin q) :
    OrthogonalFamily ℂ (fun _ : ℤ => ℂ) (cellPoint hq j) := by
  classical
  intro k l hkl z w
  let e := rationalCellEquiv q hq
  change inner ℂ (lp.single 2 (e.symm (-k,j)) z : Row) (lp.single 2 (e.symm (-l,j)) w) = 0
  rw [lp.inner_single_left,lp.single_apply_ne (E := fun _ : ℤ => ℂ) 2 (e.symm (-l,j)) w
    (fun h => hkl (neg_injective (congrArg Prod.fst (e.symm.injective h))))]
  simp

private def insertCellCoeffs {q : ℕ} (hq : 0 < q) (j : Fin q) : TransverseCoeffs →ₗᵢ[ℂ] Row :=
  (cellPoint_orthogonal hq j).linearIsometry

private theorem insertCellCoeffs_zero_off {q : ℕ} (hq : 0 < q) (j : Fin q) (x : TransverseCoeffs)
    (p : ℤ) (hp : blockIndex q hq p ≠ j) : insertCellCoeffs hq j x p = 0 := by
  let e := rationalCellEquiv q hq
  let ev := lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 p
  have h := ((cellPoint_orthogonal hq j).hasSum_linearIsometry x).map ev ev.continuous
  change HasSum (fun k => (lp.single 2 (e.symm (-k,j)) (x k) : Row) p)
    (insertCellCoeffs hq j x p) at h
  have hz (k : ℤ) : (lp.single 2 (e.symm (-k,j)) (x k) : Row) p = 0 := by
    apply lp.single_apply_ne
    intro he
    have hh := congrArg (fun n => (e n).2) he
    rw [e.apply_symm_apply] at hh
    exact hp hh
  rw [show (fun k => (lp.single 2 (e.symm (-k,j)) (x k) : Row) p) = (fun _ => (0 : ℂ))
    from funext hz] at h
  exact h.unique (by simp)

private def cellFourierBasis : HilbertBasis ℤ ℂ PhaseFibre :=
  @fourierBasis PhasePeriod phasePeriod_pos

private def insertBlochSite {q : ℕ} (hq : 0 < q) (j : Fin q) : PhaseFibre →ₗᵢ[ℂ] Row :=
  (insertCellCoeffs hq j).comp cellFourierBasis.repr.toLinearIsometry

private theorem insertBlochSite_orthogonal {q : ℕ} (hq : 0 < q) :
    OrthogonalFamily ℂ (fun _ : Fin q => PhaseFibre) (insertBlochSite hq) := by
  intro j l hjl f g
  rw [lp.inner_eq_tsum]
  have hzero (p : ℤ) : inner ℂ (insertBlochSite hq j f p) (insertBlochSite hq l g p) = 0 := by
    by_cases h : blockIndex q hq p = j
    · have hl : blockIndex q hq p ≠ l := h ▸ hjl
      change inner ℂ (insertCellCoeffs hq j (cellFourierBasis.repr f) p)
        (insertCellCoeffs hq l (cellFourierBasis.repr g) p) = 0
      rw [insertCellCoeffs_zero_off _ _ _ _ hl,inner_zero_right]
    · change inner ℂ (insertCellCoeffs hq j (cellFourierBasis.repr f) p)
        (insertCellCoeffs hq l (cellFourierBasis.repr g) p) = 0
      rw [insertCellCoeffs_zero_off _ _ _ _ h,inner_zero_left]
  simp_rw [hzero]
  simp

private theorem insertBlochSite_basis {q : ℕ} (hq : 0 < q) (j : Fin q) (k : ℤ) :
    insertBlochSite hq j (cellFourierBasis k) = lp.single 2 ((rationalCellEquiv q hq).symm (-k,j)) (1 : ℂ) := by
  classical
  change insertCellCoeffs hq j (cellFourierBasis.repr (cellFourierBasis k)) = _
  rw [cellFourierBasis.repr_self]
  exact (cellPoint_orthogonal hq j).linearIsometry_apply_single (i := k) 1

private theorem insertBlochSite_hilbertSum {q : ℕ} (hq : 0 < q) :
    IsHilbertSum ℂ (fun _ : Fin q => PhaseFibre) (insertBlochSite hq) := by
  apply IsHilbertSum.mk (insertBlochSite_orthogonal hq)
  intro f _
  let S := ⨆ j, LinearMap.range (insertBlochSite hq j).toLinearMap
  change f ∈ S.topologicalClosure
  have h : HasSum (fun p : ℤ => (lp.single 2 p (f p) : Row)) f :=
    lp.hasSum_single (by norm_num) f
  apply mem_closure_of_tendsto h
  apply Eventually.of_forall
  intro s
  apply Submodule.sum_mem
  intro p _
  let e := rationalCellEquiv q hq
  have he := e.symm_apply_apply p
  have hb : (lp.single 2 p (1 : ℂ) : Row) ∈ S := by
    apply (le_iSup (fun j => LinearMap.range (insertBlochSite hq j).toLinearMap) (e p).2)
    refine ⟨cellFourierBasis (-(e p).1), ?_⟩
    change insertBlochSite hq (e p).2 (cellFourierBasis (-(e p).1)) = _
    rw [insertBlochSite_basis,neg_neg,Prod.eta,he]
  have hh := S.smul_mem (f p) hb
  rw [← lp.single_smul,smul_eq_mul,mul_one] at hh
  exact hh

def longitudinalBloch {q : ℕ} (hq : 0 < q) : Row ≃ₗᵢ[ℂ] BlochRows q :=
  (insertBlochSite_hilbertSum hq).linearIsometryEquiv

theorem longitudinalBloch_point {q : ℕ} (hq : 0 < q) (a : ℤ) (j : Fin q) :
    longitudinalBloch hq (lp.single 2 ((rationalCellEquiv q hq).symm (a,j)) (1 : ℂ)) =
      lp.single 2 j (@fourierLp PhasePeriod phasePeriod_pos 2 _ (-a)) := by
  apply (longitudinalBloch hq).symm.injective
  rw [LinearIsometryEquiv.symm_apply_apply]
  change _ = (insertBlochSite_hilbertSum hq).linearIsometryEquiv.symm _
  rw [(insertBlochSite_hilbertSum hq).linearIsometryEquiv_symm_apply_single]
  have hk : @fourierLp PhasePeriod phasePeriod_pos 2 _ (-a) = cellFourierBasis (-a) :=
    (congrFun (@coe_fourierBasis PhasePeriod phasePeriod_pos) (-a)).symm
  rw [hk,insertBlochSite_basis,neg_neg]

#print axioms longitudinalBloch_point
end ExtendedHarper
