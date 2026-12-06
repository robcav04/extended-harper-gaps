import ExtendedHarper.JacobiRealRow
import Mathlib.Topology.Piecewise

/-! The three specific interpolating matrices of DFZ (3.5), including
their algebra at phases with a zero bond. -/

noncomputable section
open Matrix Set Topology
namespace ExtendedHarper
set_option maxHeartbeats 1500000

def jacobiAngleRotation (u : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos (Real.pi/2*u), -Real.sin (Real.pi/2*u);
     Real.sin (Real.pi/2*u), Real.cos (Real.pi/2*u)]

def jacobiAngleShear (E b u : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![u*(E-b), -1; 1, 0]

def jacobiAngleBond (E b p₀ p₁ u : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![E-b, -((1-u)+u*p₀); (1-u)+u*p₁, 0]

def jacobiSuspensionMatrix (E b p₀ p₁ t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  if t ≤ 1/3 then jacobiAngleRotation (3*t)
  else if t ≤ 2/3 then jacobiAngleShear E b (3*t-1)
  else jacobiAngleBond E b p₀ p₁ (3*t-2)

def jacobiDFZTransfer (E b p₀ p₁ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![E-b, -p₀; p₁, 0]

@[simp] theorem jacobiSuspensionMatrix_zero (E b p₀ p₁ : ℝ) :
    jacobiSuspensionMatrix E b p₀ p₁ 0 = 1 := by
  rw [jacobiSuspensionMatrix, ite_eq_left (by norm_num)]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [jacobiAngleRotation]

@[simp] theorem jacobiSuspensionMatrix_one (E b p₀ p₁ : ℝ) :
    jacobiSuspensionMatrix E b p₀ p₁ 1 = jacobiDFZTransfer E b p₀ p₁ := by
  rw [jacobiSuspensionMatrix,ite_eq_right (by norm_num),ite_eq_right (by norm_num)]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [jacobiAngleBond,jacobiDFZTransfer]

private theorem rotate_shear_join (E b : ℝ) :
    jacobiAngleRotation 1 = jacobiAngleShear E b 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [jacobiAngleRotation,jacobiAngleShear]

private theorem shear_bond_join (E b p₀ p₁ : ℝ) :
    jacobiAngleShear E b 1 = jacobiAngleBond E b p₀ p₁ 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [jacobiAngleShear,jacobiAngleBond]

theorem jacobiSuspensionMatrix_continuous {X : Type*} [TopologicalSpace X]
    {E b p₀ p₁ t : X → ℝ} (hE : Continuous E) (hb : Continuous b)
    (hp₀ : Continuous p₀) (hp₁ : Continuous p₁) (ht : Continuous t) :
    Continuous (fun x => jacobiSuspensionMatrix (E x) (b x) (p₀ x) (p₁ x) (t x)) := by
  have hrotation : Continuous (fun x => jacobiAngleRotation (3*t x)) := by
    apply continuous_pi _ 
    intro i
    apply continuous_pi _
    intro j
    fin_cases i <;> fin_cases j <;> simp [jacobiAngleRotation] <;> fun_prop
  have hshear : Continuous (fun x => jacobiAngleShear (E x) (b x) (3*t x-1)) := by
    apply continuous_pi _
    intro i
    apply continuous_pi _
    intro j
    fin_cases i <;> fin_cases j <;> simp [jacobiAngleShear] <;> fun_prop
  have hbond : Continuous (fun x => jacobiAngleBond (E x) (b x) (p₀ x) (p₁ x) (3*t x-2)) := by
    apply continuous_pi _
    intro i
    apply continuous_pi _
    intro j
    fin_cases i <;> fin_cases j <;> simp [jacobiAngleBond] <;> fun_prop
  have hb₂ : Continuous (fun x => if t x ≤ 2/3 then jacobiAngleShear (E x) (b x) (3*t x-1)
      else jacobiAngleBond (E x) (b x) (p₀ x) (p₁ x) (3*t x-2)) := by
    apply Continuous.if_le hshear hbond ht continuous_const
    intro x hx
    rw [hx,show (3:ℝ)*(2/3)-1 = 1 by norm_num,show (3:ℝ)*(2/3)-2 = 0 by norm_num]
    exact shear_bond_join .. 
  unfold jacobiSuspensionMatrix
  apply Continuous.if_le hrotation hb₂ ht continuous_const
  intro x hx
  rw [hx,ite_eq_left (by norm_num),show (3:ℝ)*(1/3) = 1 by norm_num,
    sub_self]
  exact rotate_shear_join ..

theorem jacobiSuspension_det_pos {E b p₀ p₁ t : ℝ} (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁) (ht : t < 1) :
    0 < (jacobiSuspensionMatrix E b p₀ p₁ t).det := by
  unfold jacobiSuspensionMatrix
  split_ifs with h₁ h₂
  · rw [Matrix.det_fin_two]
    change 0 < Real.cos (Real.pi/2*(3*t))*Real.cos (Real.pi/2*(3*t)) -
      (-Real.sin (Real.pi/2*(3*t)))*Real.sin (Real.pi/2*(3*t))
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi/2*(3*t))]
  · norm_num [jacobiAngleShear,Matrix.det_fin_two]
  · have hu₀ : 0 ≤ 3*t-2 := by linarith [lt_of_not_ge h₂]
    have hu₁ : 0 < 1-(3*t-2) := by linarith
    have hb₀ := add_pos_of_pos_of_nonneg hu₁ (mul_nonneg hu₀ hp₀)
    have hb₁ := add_pos_of_pos_of_nonneg hu₁ (mul_nonneg hu₀ hp₁)
    rw [Matrix.det_fin_two]
    change 0 < (E-b)*0 - (-((1-(3*t-2))+(3*t-2)*p₀))*((1-(3*t-2))+(3*t-2)*p₁)
    rw [mul_zero,neg_mul,zero_sub,neg_neg]
    exact mul_pos hb₀ hb₁

theorem jacobiDFZTransfer_recurrence (E b p₀ p₁ u v w : ℝ)
    (h : p₀*v+b*u+p₁*w = E*u) :
    (jacobiDFZTransfer E b p₀ p₁).mulVec ![u,v] = p₁ • ![w,u] := by
  ext i
  fin_cases i <;> simp [jacobiDFZTransfer,Matrix.mulVec, dotProduct,Fin.sum_univ_two]
  linear_combination -h

private def jacobiEndShearInverse (E b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![0,1; -1,E-b]

theorem jacobiAngleBond_upperTriangular (E b p₀ p₁ u : ℝ) :
    jacobiAngleBond E b p₀ p₁ u * jacobiEndShearInverse E b =
      !![(1-u)+u*p₀, (E-b)*(1-((1-u)+u*p₀)); 0, (1-u)+u*p₁] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [jacobiAngleBond,jacobiEndShearInverse,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

#print axioms jacobiSuspensionMatrix_continuous
#print axioms jacobiSuspension_det_pos
#print axioms jacobiAngleBond_upperTriangular
end ExtendedHarper
