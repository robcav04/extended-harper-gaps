import ExtendedHarper.RationalWindingPeriods
import Mathlib.Analysis.Polynomial.MahlerMeasure

/-! The single-circle Jensen steps used twice in the rational
determinant bound, with the monomial clearing the Laurent denominator. -/

noncomputable section
namespace ExtendedHarper
open Polynomial Metric Real

def windingQuadratic (a b c : ℂ) : ℂ[X] :=
  monomial 0 a + monomial 1 b + monomial 2 c

def windingLaurent (a b c w : ℂ) : ℂ :=
  a*w⁻¹+b+c*w

theorem windingQuadratic_coeff_zero (a b c : ℂ) : (windingQuadratic a b c).coeff 0 = a := by
  simp [windingQuadratic,Polynomial.coeff_monomial]

theorem windingQuadratic_coeff_two (a b c : ℂ) : (windingQuadratic a b c).coeff 2 = c := by
  simp [windingQuadratic,Polynomial.coeff_monomial]

theorem windingQuadratic_natDegree_le (a b c : ℂ) : (windingQuadratic a b c).natDegree ≤ 2 := by
  unfold windingQuadratic
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (Polynomial.natDegree_monomial_le _).trans (by omega)
    · exact (Polynomial.natDegree_monomial_le _).trans (by omega)
  · exact Polynomial.natDegree_monomial_le _

theorem windingQuadratic_norm (a b c w : ℂ) (hw : ‖w‖ = 1) :
    ‖(windingQuadratic a b c).eval w‖ = ‖windingLaurent a b c w‖ := by
  have h : w ≠ 0 := fun he => by simp [he] at hw
  have he : (windingQuadratic a b c).eval w = w * windingLaurent a b c w := by
    simp only [windingQuadratic,windingLaurent,eval_add,eval_monomial,pow_zero,pow_one,mul_one]
    field_simp
  rw [he,Complex.norm_mul,hw,one_mul]

theorem windingLaurent_circleAverage (a b c : ℂ) :
    circleAverage (fun w => Real.log ‖windingLaurent a b c w‖) 0 1 =
      (windingQuadratic a b c).logMahlerMeasure := by
  rw [Polynomial.logMahlerMeasure_def]
  apply circleAverage_congr_sphere
  intro w hw
  have hw' : ‖w‖ = 1 := by simpa [Metric.mem_sphere,dist_zero_right] using hw
  exact congrArg Real.log (windingQuadratic_norm a b c w hw').symm

theorem windingLaurent_jensen_high (a b c : ℂ) (hc : c ≠ 0) :
    Real.log ‖c‖ ≤ circleAverage (fun w => Real.log ‖windingLaurent a b c w‖) 0 1 := by
  rw [windingLaurent_circleAverage,Polynomial.logMahlerMeasure_eq_log_MahlerMeasure]
  apply Real.log_le_log (norm_pos_iff.mpr hc)
  have hdeg : (windingQuadratic a b c).natDegree = 2 :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (windingQuadratic_natDegree_le a b c)
      (by simpa [windingQuadratic_coeff_two])
  have hlc : (windingQuadratic a b c).leadingCoeff = c := by
    rw [← Polynomial.coeff_natDegree,hdeg,windingQuadratic_coeff_two]
  simpa only [hlc] using Polynomial.leadingCoeff_le_mahlerMeasure (windingQuadratic a b c)

theorem windingLaurent_jensen_low (a b c : ℂ) (ha : a ≠ 0) :
    Real.log ‖a‖ ≤ circleAverage (fun w => Real.log ‖windingLaurent a b c w‖) 0 1 := by
  rw [windingLaurent_circleAverage,Polynomial.logMahlerMeasure_eq_log_MahlerMeasure]
  apply Real.log_le_log (norm_pos_iff.mpr ha)
  simpa only [windingQuadratic_coeff_zero,Nat.choose_zero_right,Nat.cast_one,one_mul] using
    Polynomial.norm_coeff_le_choose_mul_mahlerMeasure 0 (windingQuadratic a b c)

#print axioms windingLaurent_jensen_high
#print axioms windingLaurent_jensen_low

end ExtendedHarper
