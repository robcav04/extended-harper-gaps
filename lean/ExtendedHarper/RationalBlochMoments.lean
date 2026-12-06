import ExtendedHarper.RationalBlochMatrix
import ExtendedHarper.JacobiMoments

/-! The origin law is the average of the normalized finite trace:
translate the source, absorb the transverse phase advance in Haar
measure, and then average the q site probabilities. -/

noncomputable section
namespace ExtendedHarper
open MeasureTheory Filter
open scoped Matrix InnerProductSpace

local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)
set_option maxHeartbeats 750000

def boundaryTorusHop (p : ℤ) (q : ℕ) (hq : 0 < q) (v : Site)
    (ψ φ : AddCircle PhasePeriod) : Matrix (Fin q) (Fin q) ℂ :=
  fun j l => if blockIndex q hq ((j.val : ℤ)+v.1) = l then
    fourier (longitudinalCell q ((j.val : ℤ)+v.1)) ψ *
      eastwardWeight (rationalFlux p q) (j.val : ℤ) v φ else 0

def boundaryTorusPair (p : ℤ) (q : ℕ) (hq : 0 < q) (v : Site)
    (r : ℝ) (ψ φ : AddCircle PhasePeriod) : Matrix (Fin q) (Fin q) ℂ :=
  (r : ℂ) • (boundaryTorusHop p q hq v ψ φ+boundaryTorusHop p q hq (-v) ψ φ)

def boundaryTorusBlock (p : ℤ) (q : ℕ) (hq : 0 < q) (t : Hoppings)
    (ψ φ : AddCircle PhasePeriod) : Matrix (Fin q) (Fin q) ℂ :=
  boundaryTorusPair p q hq (1,0) t.east ψ φ +
    boundaryTorusPair p q hq (0,1) t.north ψ φ +
    boundaryTorusPair p q hq (1,-1) t.southeast ψ φ +
    boundaryTorusPair p q hq (1,1) t.northeast ψ φ

theorem boundaryTorusBlock_real (p : ℤ) (q : ℕ) (hq : 0 < q) (t : Hoppings)
    (ψ : AddCircle PhasePeriod) (φ : ℝ) :
    boundaryTorusBlock p q hq t ψ (φ : AddCircle PhasePeriod) =
      boundaryCircleBlock p q hq ψ φ t := rfl

theorem continuous_boundaryTorusHop (p : ℤ) (q : ℕ) (hq : 0 < q) (v : Site) :
    Continuous (fun z : AddCircle PhasePeriod × AddCircle PhasePeriod => boundaryTorusHop p q hq v z.1 z.2) := by
  apply continuous_pi
  intro j
  apply continuous_pi
  intro l
  unfold boundaryTorusHop
  split_ifs
  · unfold eastwardWeight
    exact ((fourier _).continuous.comp continuous_fst).mul
      (continuous_const.mul ((fourier _).continuous.comp continuous_snd))
  · exact continuous_const

theorem continuous_boundaryTorusBlock (p : ℤ) (q : ℕ) (hq : 0 < q) (t : Hoppings) :
    Continuous (fun z : AddCircle PhasePeriod × AddCircle PhasePeriod => boundaryTorusBlock p q hq t z.1 z.2) := by
  have h (v : Site) (r : ℝ) :
      Continuous (fun z : AddCircle PhasePeriod × AddCircle PhasePeriod => boundaryTorusPair p q hq v r z.1 z.2) :=
    (continuous_const (y := (r : ℂ))).smul ((continuous_boundaryTorusHop p q hq _).add
      (continuous_boundaryTorusHop p q hq _))
  exact (((h _ _).add (h _ _)).add (h _ _)).add (h _ _)

private def cellSiteVector (q : ℕ) (j : Fin q) : Row :=
  lp.single 2 (j.val : ℤ) 1

private theorem longitudinalBloch_cellSiteVector (q : ℕ) (hq : 0 < q) (j : Fin q) :
    longitudinalBloch hq (cellSiteVector q j) =
      lp.single 2 j (@fourierLp PhasePeriod phasePeriod_pos 2 _ 0) := by
  have h := longitudinalBloch_point hq 0 j
  simpa [rationalCellEquiv,cellSiteVector] using h

theorem rationalRow_pow_site_eq_bloch_mean (p : ℤ) (q : ℕ) (hq : 0 < q) (t : Hoppings)
    (n : ℕ) (φ : AddCircle PhasePeriod) (j : Fin q) :
    ((eastwardJacobiOperator (rationalFlux p q) t φ)^n) (lp.single 2 (j.val : ℤ) (1 : ℂ)) (j.val : ℤ) =
      ∫ ψ : AddCircle PhasePeriod, (boundaryTorusBlock p q hq t ψ φ ^ n) j j ∂μ₀ := by
  classical
  let A := eastwardJacobiOperator (rationalFlux p q) t φ
  let f := cellSiteVector q j
  have h : BlochIntertwines hq A (fun ψ => boundaryTorusBlock p q hq t ψ φ) := by
    obtain ⟨r,rfl⟩ := QuotientAddGroup.mk_surjective φ
    exact rationalRow_BlochIntertwines p q hq r t
  have hin : inner ℂ f ((A^n) f) = ((A^n) f) (j.val : ℤ) := by simp [f,cellSiteVector,lp.inner_single_left]
  change ((A^n) f) (j.val : ℤ) = _
  rw [← hin,← (longitudinalBloch hq).inner_map_map]
  unfold f
  rw [longitudinalBloch_cellSiteVector,lp.inner_single_left,MeasureTheory.L2.inner_def]
  have hka (l : Fin q) :
      ⇑(longitudinalBloch hq (cellSiteVector q j) l) =ᵐ[μ₀] fun _ => (Pi.single j (1 : ℂ) : Fin q → ℂ) l := by
    rw [longitudinalBloch_cellSiteVector]
    by_cases hl : l = j
    · subst l
      rw [lp.single_apply_self,Pi.single_eq_same]
      filter_upwards [@coeFn_fourierLp PhasePeriod phasePeriod_pos 2 _ 0] with ψ hψ
      rw [hψ,fourier_zero]
    · rw [lp.single_apply_ne (E := fun _ : Fin q => PhaseFibre) 2 j _ hl,
        Pi.single_eq_of_ne hl]
      exact Lp.coeFn_zero _ _ _
  apply integral_congr_ae
  filter_upwards [@coeFn_fourierLp PhasePeriod phasePeriod_pos 2 _ 0,
    (h.pow n) (cellSiteVector q j) j,ae_all_iff.mpr hka] with ψ hψ ha hk
  rw [hψ,fourier_zero,ha,show (fun l => longitudinalBloch hq (cellSiteVector q j) l ψ) =
    (Pi.single j (1 : ℂ) : Fin q → ℂ) from funext hk]
  simp [Matrix.mulVec_single]

theorem longitudinalShift_pow_intertwine (α : ℝ) (t : Hoppings)
    (φ : AddCircle PhasePeriod) (m : ℤ) (n : ℕ) :
    eastwardJacobiOperator α t (φ+longitudinalRotation α m)^n * longitudinalShift m =
      longitudinalShift m * eastwardJacobiOperator α t φ ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',pow_succ',mul_assoc,ih,← mul_assoc,eastwardJacobiOperator_rotate,mul_assoc]

theorem rationalRow_source_mean (α : ℝ) (t : Hoppings) (n : ℕ) (m : ℤ) :
    (∫ φ : AddCircle PhasePeriod, ((eastwardJacobiOperator α t φ)^n)
      (lp.single 2 m (1 : ℂ)) m ∂μ₀) =
      ∫ φ : AddCircle PhasePeriod, ((eastwardJacobiOperator α t φ)^n) rowOrigin 0 ∂μ₀ := by
  have hshift : longitudinalShift m (lp.single 2 m (1 : ℂ)) = rowOrigin := by
    ext j
    rw [longitudinalShift_apply]
    by_cases h : j = 0
    · subst j
      simp [rowOrigin]
    · have hn : j+m ≠ m := by omega
      simp only [rowOrigin,lp.single_apply_ne (E := fun _ : ℤ => ℂ) 2 m _ hn,
        lp.single_apply_ne (E := fun _ : ℤ => ℂ) 2 0 _ h]
  have he (φ : AddCircle PhasePeriod) :
      (eastwardJacobiOperator α t (φ+longitudinalRotation α m)^n) rowOrigin 0 =
        ((eastwardJacobiOperator α t φ)^n) (lp.single 2 m (1 : ℂ)) m := by
    have h := congrArg (fun B : RowOperator => B (lp.single 2 m (1 : ℂ)) 0)
      (longitudinalShift_pow_intertwine α t φ m n)
    change ((eastwardJacobiOperator α t (φ+longitudinalRotation α m))^n)
      (longitudinalShift m (lp.single 2 m (1 : ℂ))) 0 =
      longitudinalShift m (((eastwardJacobiOperator α t φ)^n) (lp.single 2 m (1 : ℂ))) 0 at h
    simpa only [hshift,longitudinalShift_apply,zero_add] using h
  simp_rw [← he]
  exact integral_add_right_eq_self (μ := μ₀)
    (fun φ => ((eastwardJacobiOperator α t φ)^n) rowOrigin 0) (longitudinalRotation α m)

theorem rationalPlane_pow_eq_bloch_trace_mean (p : ℤ) (q : ℕ) (hq : 0 < q)
    (t : Hoppings) (n : ℕ) :
    (q : ℂ)*originTrace ((hamiltonian (rationalFlux p q) t)^n) =
      ∫ φ : AddCircle PhasePeriod, ∫ ψ : AddCircle PhasePeriod,
        Matrix.trace (boundaryTorusBlock p q hq t ψ φ ^ n) ∂μ₀ ∂μ₀ := by
  classical
  let M (φ ψ : AddCircle PhasePeriod) := boundaryTorusBlock p q hq t ψ φ ^ n
  have hc : Continuous (fun z : AddCircle PhasePeriod × AddCircle PhasePeriod => M z.1 z.2) :=
    ((continuous_boundaryTorusBlock p q hq t).comp (continuous_snd.prodMk continuous_fst)).pow n
  have hrow (j : Fin q) : Continuous (fun H : Matrix (Fin q) (Fin q) ℂ => H j) :=
    continuous_apply j
  have hcol (j : Fin q) : Continuous (fun H : Fin q → ℂ => H j) :=
    continuous_apply j
  have hc' (j : Fin q) : Continuous (fun z : AddCircle PhasePeriod × AddCircle PhasePeriod =>
      M z.1 z.2 j j) := (hcol j).comp ((hrow j).comp hc)
  have hi (φ : AddCircle PhasePeriod) (j : Fin q) : Integrable (fun ψ => M φ ψ j j) μ₀ := by
    have hp : Continuous (fun ψ : AddCircle PhasePeriod => (φ,ψ)) := by fun_prop
    exact ((hc' j).comp hp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hInt (j : Fin q) :
      Integrable (fun φ => ∫ ψ : AddCircle PhasePeriod, M φ ψ j j ∂μ₀) μ₀ := by
    exact ((hc' j).integrable_of_hasCompactSupport (μ := (μ₀).prod (μ₀))
      (HasCompactSupport.of_compactSpace _)).integral_prod_left
  change (q : ℂ)*_ = ∫ φ, ∫ ψ, Matrix.trace (M φ ψ) ∂μ₀ ∂μ₀
  simp only [Matrix.trace,Matrix.diag]
  have he (φ : AddCircle PhasePeriod) :
      (∫ ψ, ∑ j : Fin q, M φ ψ j j ∂μ₀) = ∑ j : Fin q, ∫ ψ, M φ ψ j j ∂μ₀ :=
    integral_finsetSum _ (fun j _ => hi φ j)
  simp_rw [he]
  rw [integral_finsetSum _ (fun j _ => hInt j)]
  have hEq (j : Fin q) :
      (∫ φ, ∫ ψ, M φ ψ j j ∂μ₀ ∂μ₀) = originTrace ((hamiltonian (rationalFlux p q) t)^n) := by
    calc
      _ = ∫ φ : AddCircle PhasePeriod, ((eastwardJacobiOperator (rationalFlux p q) t φ)^n)
          (lp.single 2 (j.val : ℤ) (1 : ℂ)) (j.val : ℤ) ∂μ₀ :=
        integral_congr_ae (Eventually.of_forall fun φ =>
          (rationalRow_pow_site_eq_bloch_mean p q hq t n φ j).symm)
      _ = _ := by rw [rationalRow_source_mean,originTrace_pow_eq_phase_mean]
  simp_rw [hEq]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

#print axioms rationalPlane_pow_eq_bloch_trace_mean

end ExtendedHarper
