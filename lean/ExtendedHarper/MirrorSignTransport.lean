import ExtendedHarper.GapPersistence
import ExtendedHarper.StandingWaveMidpointAsymptotic

/-! §6.1: the nonzero real response of the phase-zero southeast Jacobi operator keeps
its weak-coupling sign along the gap at the same filling. -/

noncomputable section
open Filter Topology Set
open scoped InnerProductSpace
namespace ExtendedHarper
set_option maxHeartbeats 1400000

theorem diagonalJacobiOperator_continuous_hoppings {X : Type*} [TopologicalSpace X]
    (α : ℝ) (t : X → Hoppings) (φ : AddCircle PhasePeriod)
    (ha : Continuous (fun x => (t x).east)) (hb : Continuous (fun x => (t x).north))
    (hc : Continuous (fun x => (t x).southeast)) (hd : Continuous (fun x => (t x).northeast)) :
    Continuous (fun x => diagonalJacobiOperator α (t x) φ) := by
  simp_rw [diagonalRow_eq_phasedPairs,phasedLongitudinalPair]
  exact ((((Complex.continuous_ofReal.comp ha).smul continuous_const).add
    ((Complex.continuous_ofReal.comp hb).smul continuous_const)).add
    ((Complex.continuous_ofReal.comp hc).smul continuous_const)).add
    ((Complex.continuous_ofReal.comp hd).smul continuous_const)

theorem restoringMidpointGreen_continuousAt {X : Type*} [TopologicalSpace X]
    (α : ℝ) {t : X → Hoppings} {E : X → ℝ} {z : X}
    (ht : ContinuousAt (fun x => diagonalJacobiOperator α (t x) 0) z)
    (hE : ContinuousAt E z) (hg : (E z : ℂ) ∉ spectrum ℂ (diagonalJacobiOperator α (t z) 0)) :
    ContinuousAt (fun x => restoringMidpointGreen α (t x) (E x)) z := by
  let A : X → RowOperator := fun x => algebraMap ℂ RowOperator (E x : ℂ) - diagonalJacobiOperator α (t x) 0
  have ha : ContinuousAt A z :=
    ((continuous_algebraMap ℂ RowOperator).continuousAt.comp
      (Complex.continuous_ofReal.continuousAt.comp hE)).sub ht
  have hi : ContinuousAt Ring.inverse (A z) :=
    (contDiffAt_ringInverse ℂ (n := 1) (spectrum.notMem_iff.mp hg).unit).continuousAt
  have hr := (ContinuousLinearMap.apply ℂ Row rowOrigin).continuous.continuousAt.comp (hi.comp ha)
  exact continuousAt_const.inner hr

theorem restoringMidpointGreen_re_ne_zero (α : ℝ) (t : Hoppings) {e : ℝ}
    (hg : (e : ℂ) ∉ spectrum ℂ (diagonalJacobiOperator α t 0)) :
    (restoringMidpointGreen α t e).re ≠ 0 := by
  let J := diagonalJacobiOperator α t 0
  let R := resolvent J (e : ℂ)
  have hs : IsSelfAdjoint R := by
    apply IsSelfAdjoint.ringInverse
    rw [Algebra.algebraMap_eq_smul_one]
    exact ((show IsSelfAdjoint (e : ℂ) by simp [isSelfAdjoint_iff]).smul
      (IsSelfAdjoint.one RowOperator)).sub (diagonalJacobiOperator_selfAdjoint α t 0)
  have ha := ContinuousLinearMap.isSelfAdjoint_iff'.mp hs
  have he := ContinuousLinearMap.adjoint_inner_right R rowOrigin rowOrigin
  rw [ha] at he
  have hc : (starRingEnd ℂ) (inner ℂ rowOrigin (R rowOrigin)) =
      inner ℂ rowOrigin (R rowOrigin) := by rw [inner_conj_symm,he]
  have him := congrArg Complex.im hc
  change -(restoringMidpointGreen α t e).im = (restoringMidpointGreen α t e).im at him
  intro hr
  have hz : restoringMidpointGreen α t e = 0 := Complex.ext (by simpa using hr) (by simp; linarith)
  exact diagonalJacobi_origin_resolvent_ne_zero α t (e : ℂ) hg hz

end ExtendedHarper
