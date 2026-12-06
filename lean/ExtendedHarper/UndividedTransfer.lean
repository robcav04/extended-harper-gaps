import ExtendedHarper.RationalEastBounds
import Mathlib.Analysis.Analytic.Constructions

/-! The analytic undivided transfer of §4.2, including the continuous
squared bond at a cut and the exact weighted-amplitude recurrence. -/

noncomputable section
namespace ExtendedHarper
open scoped Matrix

def complexBond (C D x s α : ℝ) (t : ℂ) : ℂ :=
  (s*x : ℝ) + C*Complex.exp (-(t+(Real.pi*α : ℝ))*Complex.I) +
    (s^2*D : ℝ)*Complex.exp ((t+(Real.pi*α : ℝ))*Complex.I)

def complexBondReverse (C D x s α : ℝ) (t : ℂ) : ℂ :=
  (s*x : ℝ) + C*Complex.exp ((t+(Real.pi*α : ℝ))*Complex.I) +
    (s^2*D : ℝ)*Complex.exp (-(t+(Real.pi*α : ℝ))*Complex.I)

def squaredAnalyticBond (C D x s α : ℝ) (t : ℂ) : ℂ :=
  complexBond C D x s α t * complexBondReverse C D x s α t

def undividedJacobiTransfer (C D x y s α : ℝ) (z t : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![z-2*(s*y : ℝ)*Complex.cos t,-1; squaredAnalyticBond C D x s α t,0]

theorem complexBond_eq_circuit (C D x s α t : ℝ) :
    complexBond C D x s α (t : ℂ) = eastCircuitBond C D x s (t+Real.pi*α) := by
  unfold complexBond eastCircuitBond Reflection.phase
  simp [Complex.ofReal_add,Complex.ofReal_neg]

theorem complexBondReverse_eq_star (C D x s α t : ℝ) :
    complexBondReverse C D x s α (t : ℂ) = (starRingEnd ℂ) (complexBond C D x s α (t : ℂ)) := by
  unfold complexBondReverse complexBond
  simp only [map_add,map_mul,← Complex.exp_conj,Complex.conj_ofReal,map_neg,Complex.conj_I]
  ring_nf

theorem squaredAnalyticBond_eq_norm (C D x s α t : ℝ) :
    squaredAnalyticBond C D x s α (t : ℂ) = ((‖complexBond C D x s α (t : ℂ)‖^2 : ℝ) : ℂ) := by
  rw [squaredAnalyticBond,complexBondReverse_eq_star,Complex.mul_conj,Complex.sq_norm]

theorem undividedJacobiTransfer_det (C D x y s α : ℝ) (z t : ℂ) :
    (undividedJacobiTransfer C D x y s α z t).det = squaredAnalyticBond C D x s α t := by
  simp [undividedJacobiTransfer,Matrix.det_fin_two]

theorem undividedJacobiTransfer_entire (C D x y s α : ℝ) (z : ℂ) (i j : Fin 2) :
    AnalyticOnNhd ℂ (fun t => undividedJacobiTransfer C D x y s α z t i j) Set.univ := by
  intro t _
  fin_cases i <;> fin_cases j
  · change AnalyticAt ℂ (fun w : ℂ => z-2*(s*y : ℝ)*Complex.cos w) t
    fun_prop
  · change AnalyticAt ℂ (fun _ : ℂ => (-1 : ℂ)) t
    fun_prop
  · change AnalyticAt ℂ (squaredAnalyticBond C D x s α) t
    unfold squaredAnalyticBond complexBond complexBondReverse
    fun_prop
  · change AnalyticAt ℂ (fun _ : ℂ => (0 : ℂ)) t
    fun_prop

theorem complexBond_exists_ne_zero {C D x s α : ℝ} (hC : 0 < C) :
    ∃ t : ℝ, complexBond C D x s α (t : ℂ) ≠ 0 := by
  by_contra! h
  have h₀ := h (-Real.pi*α)
  have h₁ := h (Real.pi-Real.pi*α)
  have h₂ := h (Real.pi/2-Real.pi*α)
  simp only [complexBond_eq_circuit,neg_mul,neg_add_cancel,sub_add_cancel] at h₀ h₁ h₂
  have hφ₀ : Reflection.phase 0 = 1 := by simp [Reflection.phase]
  have hφπ : Reflection.phase Real.pi = -1 := by
    unfold Reflection.phase
    rw [Complex.exp_ofReal_mul_I]
    simp
  have hφhalf : Reflection.phase (Real.pi/2) = Complex.I := by
    unfold Reflection.phase
    rw [Complex.exp_ofReal_mul_I]
    simp
  have hφnπ : Reflection.phase (-Real.pi) = -1 := by rw [← Reflection.phase_inv,hφπ]; simp
  have hφnhalf : Reflection.phase (-(Real.pi/2)) = -Complex.I := by
    rw [← Reflection.phase_inv,hφhalf,Complex.inv_I]
  simp only [eastCircuitBond,neg_zero,hφ₀,mul_one] at h₀
  simp only [eastCircuitBond,hφπ,hφnπ,mul_neg,mul_one] at h₁
  simp only [eastCircuitBond,hφhalf,hφnhalf,mul_neg] at h₂
  have hr₀ := congrArg Complex.re h₀
  have hr₁ := congrArg Complex.re h₁
  have hi₂ := congrArg Complex.im h₂
  simp [Complex.mul_im] at hr₀ hr₁ hi₂
  linarith

theorem undividedJacobiTransfer_det_not_identically_zero {C D x y s α : ℝ} (hC : 0 < C) (z : ℂ) :
    ∃ t : ℝ, (undividedJacobiTransfer C D x y s α z (t : ℂ)).det ≠ 0 := by
  obtain ⟨t,ht⟩ := complexBond_exists_ne_zero (D := D) (x := x) (s := s) (α := α) hC
  refine ⟨t,?_⟩
  rw [undividedJacobiTransfer_det,squaredAnalyticBond_eq_norm]
  exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr ht)

/-- At a noncut bond the transfer advances the pair
(u_j,r(t-2πα)u_{j-1}); before division it supplies the factor r(t). -/
theorem undividedJacobiTransfer_advances
    (C D x y s α t : ℝ) (z uPrev u uNext : ℂ) (rPrev : ℝ)
    (h : (‖complexBond C D x s α (t : ℂ)‖ : ℂ)*uNext + (rPrev : ℂ)*uPrev +
      2*(s*y : ℝ)*Complex.cos (t : ℂ)*u = z*u) :
    undividedJacobiTransfer C D x y s α z (t : ℂ) *ᵥ ![u,(rPrev : ℂ)*uPrev] =
      (‖complexBond C D x s α (t : ℂ)‖ : ℂ) •
        ![uNext,(‖complexBond C D x s α (t : ℂ)‖ : ℂ)*u] := by
  funext i
  fin_cases i <;> simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  · change (z-2*(s*y : ℝ)*Complex.cos (t : ℂ))*u + (-1 : ℂ)*((rPrev : ℂ)*uPrev) =
      (‖complexBond C D x s α (t : ℂ)‖ : ℂ)*uNext
    linear_combination -h
  · change squaredAnalyticBond C D x s α (t : ℂ)*u + 0*((rPrev : ℂ)*uPrev) =
      (‖complexBond C D x s α (t : ℂ)‖ : ℂ)*
        ((‖complexBond C D x s α (t : ℂ)‖ : ℂ)*u)
    rw [squaredAnalyticBond_eq_norm,Complex.ofReal_pow]
    ring

#print axioms undividedJacobiTransfer_entire
#print axioms undividedJacobiTransfer_det_not_identically_zero
#print axioms undividedJacobiTransfer_advances

end ExtendedHarper
