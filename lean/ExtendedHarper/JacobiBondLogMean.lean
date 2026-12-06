import ExtendedHarper.UndividedTransfer
import ExtendedHarper.RationalCircleMeans

/-! Jensen's normalization of the Jacobi bond, including roots on
the unit circle. This is the `log C` subtracted in §§4.2 and 5. -/

noncomputable section
namespace ExtendedHarper
open Real Polynomial Metric
open scoped Real

private def bondBinomial (u : ℂ) : ℂ[X] := 1+Polynomial.C u*Polynomial.X

private theorem bondBinomial_ne_zero (u : ℂ) : bondBinomial u ≠ 0 := by
  intro h
  have hh := congrArg (fun Q : ℂ[X] => Q.eval 0) h
  simp [bondBinomial] at hh

private theorem bondBinomial_logMahler (u : ℂ) (hu : ‖u‖ ≤ 1) :
    (bondBinomial u).logMahlerMeasure = 0 := by
  rw [Polynomial.logMahlerMeasure_def]
  have he : circleAverage (fun w => Real.log ‖(bondBinomial u).eval w‖) 0 1 =
      circleAverage ((fun w => Real.log ‖(Polynomial.X+Polynomial.C u).eval w‖) ·⁻¹) 0 1 := by
    apply circleAverage_congr_sphere
    intro w hw
    have hn : ‖w‖ = 1 := by simpa [Metric.mem_sphere,dist_zero_right] using hw
    have h : w ≠ 0 := by rw [← norm_ne_zero_iff,hn]; exact one_ne_zero
    change Real.log ‖(bondBinomial u).eval w‖ = Real.log ‖(Polynomial.X+Polynomial.C u).eval w⁻¹‖
    rw [show (bondBinomial u).eval w = w*(Polynomial.X+Polynomial.C u).eval w⁻¹ by
      simp only [bondBinomial,eval_add,eval_one,eval_mul,eval_C,eval_X,mul_add,mul_inv_cancel₀ h]
      rw [mul_comm w u],Complex.norm_mul,hn,one_mul]
  rw [he]
  refine (circleAverage_zero_one_congr_inv (f := fun w =>
    Real.log ‖(Polynomial.X+Polynomial.C u).eval w‖)).trans ?_
  change (Polynomial.X+Polynomial.C u).logMahlerMeasure = 0
  rw [Polynomial.logMahlerMeasure_X_add_C]
  exact (Real.posLog_eq_zero_iff _).mpr (by simpa [abs_of_nonneg (norm_nonneg u)] using hu)

theorem restoring_root_exists (C D X : ℝ) :
    ∃ u v : ℂ, u+v=(X : ℂ) ∧ u*v=((C*D : ℝ) : ℂ) := by
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq ((X : ℂ)^2-4*(C : ℂ)*D) zero_lt_two
  refine ⟨((X : ℂ)+r)/2,((X : ℂ)-r)/2,by ring,?_⟩
  push_cast
  linear_combination -hr/4

theorem jacobi_bond_log_mean {C D x s : ℝ} (α : ℝ) (hC : 0 < C)
    (hD : |D| ≤ C) (hx : |x| ≤ C+D) (hs : s ∈ Set.Icc 0 1) :
    (2*Real.pi)⁻¹*(∫ t in 0..2*Real.pi, Real.log ‖complexBond C D x s α (t : ℂ)‖) = Real.log C := by
  obtain ⟨u,v,hsum,hprod⟩ := restoring_root_exists C D x
  obtain ⟨hu,hv⟩ := restoring_root_norm_le hC hD hx hsum hprod
  let a : ℂ := (s : ℂ)*u/C
  let b : ℂ := (s : ℂ)*v/C
  let Q : ℂ[X] := Polynomial.C (C : ℂ)*(bondBinomial a*bondBinomial b)
  have hC' : (C : ℂ) ≠ 0 := by exact_mod_cast hC.ne'
  have hnorm (u : ℂ) (hu : ‖u‖ ≤ C) : ‖(s : ℂ)*u/C‖ ≤ 1 := by
    simp only [norm_div,Complex.norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hC,
      abs_of_nonneg hs.1,div_le_one hC]
    calc
      _ ≤ 1*‖u‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)
      _ ≤ C := by simpa using hu
  have hQ : Q.logMahlerMeasure = Real.log C := by
    unfold Q
    rw [Polynomial.logMahlerMeasure_C_mul hC' (mul_ne_zero (bondBinomial_ne_zero _) (bondBinomial_ne_zero _)),
      Polynomial.logMahlerMeasure_mul_eq_add_logMahlerMeasure
        (mul_ne_zero (bondBinomial_ne_zero _) (bondBinomial_ne_zero _)),
      bondBinomial_logMahler a (hnorm u hu),bondBinomial_logMahler b (hnorm v hv)]
    simp [Real.norm_eq_abs,abs_of_pos hC]
  rw [← hQ,Polynomial.logMahlerMeasure_def,Real.circleAverage_eq_integral_add (Real.pi*α)]
  simp only [smul_eq_mul]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  let r := t+Real.pi*α
  have hφ : circleMap 0 1 r = Reflection.phase r := by simp [circleMap,Reflection.phase,mul_comm]
  change Real.log ‖complexBond C D x s α (t : ℂ)‖ =
    Real.log ‖Q.eval (circleMap 0 1 r)‖
  rw [hφ,complexBond_eq_circuit,eastCircuitBond_factor hC u v hsum hprod]
  have he :
      (C : ℂ)*Reflection.phase (-r)*(1+(s : ℂ)*u/C*Reflection.phase r) *
          (1+(s : ℂ)*v/C*Reflection.phase r) =
        Reflection.phase (-r)*Q.eval (Reflection.phase r) := by
    simp only [Q,bondBinomial,eval_mul,eval_C,eval_add,eval_one,eval_X,a,b]
    ring
  change Real.log ‖_‖ = _
  rw [he,Complex.norm_mul,phase_norm,one_mul]

#print axioms jacobi_bond_log_mean

end ExtendedHarper
