import ExtendedHarper.CocycleOneStep
import Mathlib.Analysis.Fourier.AddCircle

/-! Fejér averaging along a rotation is the composition of forward and
backward orbit means. Its Fourier multiplier is the squared modulus of
a geometric mean, including rational resonances. -/

noncomputable section
namespace ExtendedHarper
open MeasureTheory Set
open scoped ComplexConjugate
local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)
local instance : Fact (0 < PhasePeriod) := phasePeriod_pos
set_option maxHeartbeats 800000

abbrev PhaseCircle := AddCircle PhasePeriod

def orbitMean (f : PhaseCircle → ℂ) (ω : PhaseCircle) (R : ℕ) (x : PhaseCircle) : ℂ :=
  ((R : ℂ)⁻¹) * ∑ j ∈ Finset.range R, f (x+j • ω)

def orbitFejer (f : PhaseCircle → ℂ) (ω : PhaseCircle) (R : ℕ) : PhaseCircle → ℂ :=
  orbitMean (orbitMean f ω R) (-ω) R

def orbitGeometric (z : ℂ) (R : ℕ) : ℂ := ((R : ℂ)⁻¹) * ∑ j ∈ Finset.range R, z^j

theorem fourier_add_phase (m : ℤ) (a b : PhaseCircle) :
    fourier m (a+b) = fourier m a*fourier m b := by
  rw [fourier_apply,fourier_apply,fourier_apply,smul_add,AddCircle.toCircle_add,Circle.coe_mul]

theorem fourier_nsmul_phase (m : ℤ) (ω : PhaseCircle) (j : ℕ) :
    fourier m (j • ω) = (fourier m ω)^j := by
  induction j with
  | zero => simp
  | succ j ih => rw [succ_nsmul,fourier_add_phase,ih,pow_succ]

theorem fourier_neg_phase (m : ℤ) (a : PhaseCircle) :
    fourier m (-a) = conj (fourier m a) := by
  simpa only [fourier_apply,smul_neg,fourier_neg']

theorem fourier_norm_phase (m : ℤ) (x : PhaseCircle) : ‖fourier m x‖ = 1 := by
  rw [fourier_apply, Circle.norm_coe]

theorem fourierCoeff_shift_phase (f : PhaseCircle → ℂ) (ω : PhaseCircle) (m : ℤ) :
    fourierCoeff (fun x => f (x+ω)) m = fourier m ω * fourierCoeff f m := by
  let h (x : PhaseCircle) := fourier (-m) x * f x
  unfold fourierCoeff
  simp only [smul_eq_mul]
  have hh (x : PhaseCircle) : fourier (-m) x * f (x+ω) = fourier m ω * h (x+ω) := by
    have hw : fourier (-m) ω * fourier m ω = 1 := by
      rw [← fourier_add,neg_add_cancel]
      simp
    simp only [h,fourier_add_phase]
    calc
      _ = (fourier m ω * fourier (-m) ω)*(fourier (-m) x*f (x+ω)) := by
        rw [mul_comm (fourier m ω),hw,one_mul]
      _ = _ := by ring
  simp_rw [hh]
  rw [integral_const_mul,integral_add_right_eq_self (μ := μ₀) h]

theorem orbitMean_integrable {f : PhaseCircle → ℂ} (hf : Integrable f μ₀)
    (ω : PhaseCircle) (R : ℕ) : Integrable (orbitMean f ω R) μ₀ := by
  apply Integrable.const_mul _ _
  apply integrable_finsetSum
  intro j _
  exact (measurePreserving_add_right μ₀ (j • ω)).integrable_comp_of_integrable hf

theorem fourierCoeff_orbitMean {f : PhaseCircle → ℂ} (hf : Integrable f μ₀)
    (ω : PhaseCircle) (R : ℕ) (m : ℤ) :
    fourierCoeff (orbitMean f ω R) m = orbitGeometric (fourier m ω) R * fourierCoeff f m := by
  let g (j : ℕ) (x : PhaseCircle) := f (x+j • ω)
  have hgf (j : ℕ) : Integrable (g j) μ₀ :=
    (measurePreserving_add_right μ₀ (j • ω)).integrable_comp_of_integrable hf
  have hsum := fourierCoeff.sum (Finset.range R) g (fun j _ => hgf j)
  have he : orbitMean f ω R = fun x => ((R : ℂ)⁻¹) * (∑ j ∈ Finset.range R, g j) x := by
    funext x
    simp [orbitMean,g,Finset.sum_apply]
  rw [he,fourierCoeff.const_mul,hsum,Finset.sum_apply,orbitGeometric,mul_assoc,Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [show g j = (fun x => f (x+j • ω)) by rfl,fourierCoeff_shift_phase,fourier_nsmul_phase]

private theorem orbitGeometric_conj (z : ℂ) (R : ℕ) :
    orbitGeometric (conj z) R = conj (orbitGeometric z R) := by
  simp [orbitGeometric, map_mul, map_inv₀, map_sum, map_pow]

theorem fourierCoeff_orbitFejer {f : PhaseCircle → ℂ} (hf : Integrable f μ₀)
    (ω : PhaseCircle) (R : ℕ) (m : ℤ) :
    fourierCoeff (orbitFejer f ω R) m =
      (‖orbitGeometric (fourier m ω) R‖^2 : ℝ) • fourierCoeff f m := by
  rw [orbitFejer,fourierCoeff_orbitMean (orbitMean_integrable hf ω R),
    fourierCoeff_orbitMean hf,fourier_neg_phase,orbitGeometric_conj,← mul_assoc,
    mul_comm (conj (orbitGeometric (fourier m ω) R)),Complex.mul_conj,Complex.real_smul]
  simp only [Complex.sq_norm]

theorem orbitGeometric_norm_le_one {z : ℂ} (hz : ‖z‖ = 1) {R : ℕ} (hR : 0 < R) :
    ‖orbitGeometric z R‖ ≤ 1 := by
  have hR' : 0 < (R : ℝ) := Nat.cast_pos.mpr hR
  unfold orbitGeometric
  rw [norm_mul,norm_inv,Complex.norm_natCast]
  apply (inv_mul_le_iff₀ hR').mpr
  rw [mul_one]
  calc
    _ ≤ ∑ j ∈ Finset.range R, ‖z^j‖ := norm_sum_le _ _
    _ = _ := by simp [norm_pow,hz]

theorem orbitGeometric_small_divisor_bound {z : ℂ} (hz : ‖z‖ = 1) {R : ℕ} (hR : 0 < R)
    (h : z ≠ 1) : ‖orbitGeometric z R‖ ≤ 2/((R : ℝ)*‖z-1‖) := by
  have hR' : 0 < (R : ℝ) := Nat.cast_pos.mpr hR
  have hpos : 0 < ‖z-1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  have hs : ‖∑ j ∈ Finset.range R, z^j‖*‖z-1‖ ≤ 2 := by
    rw [← norm_mul,geom_sum_mul]
    exact (norm_sub_le _ _).trans_eq (by simp [norm_pow,hz]; norm_num)
  rw [orbitGeometric,norm_mul,norm_inv,Complex.norm_natCast,div_mul_eq_div_div]
  apply (le_div_iff₀ hpos).mpr
  calc
    _ = (R : ℝ)⁻¹*(‖∑ j ∈ Finset.range R, z^j‖*‖z-1‖) := by ring
    _ ≤ (R : ℝ)⁻¹*2 := mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hR'.le)
    _ = _ := by ring

#print axioms fourierCoeff_orbitFejer
#print axioms orbitGeometric_small_divisor_bound

theorem orbitMean_continuous {f : PhaseCircle → ℂ} (hf : Continuous f)
    (ω : PhaseCircle) (R : ℕ) : Continuous (orbitMean f ω R) :=
  continuous_const.mul (continuous_finsetSum _ (fun _ _ => hf.comp (continuous_id.add continuous_const)))

theorem orbitFejer_continuous {f : PhaseCircle → ℂ} (hf : Continuous f)
    (ω : PhaseCircle) (R : ℕ) : Continuous (orbitFejer f ω R) :=
  orbitMean_continuous (orbitMean_continuous hf _ _) _ _

theorem fourierCoeff_orbitFejer_norm_le {f : PhaseCircle → ℂ} (hf : Integrable f μ₀)
    (ω : PhaseCircle) {R : ℕ} (hR : 0 < R) (m : ℤ) :
    ‖fourierCoeff (orbitFejer f ω R) m‖ ≤ ‖fourierCoeff f m‖ := by
  rw [fourierCoeff_orbitFejer hf,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  have h := orbitGeometric_norm_le_one (fourier_norm_phase m ω) hR
  exact mul_le_of_le_one_left (norm_nonneg _) (by nlinarith [norm_nonneg (orbitGeometric (fourier m ω) R)])

theorem fourierCoeff_orbitFejer_zero {f : PhaseCircle → ℂ} (hf : Integrable f μ₀)
    (ω : PhaseCircle) {R : ℕ} (hR : 0 < R) :
    fourierCoeff (orbitFejer f ω R) 0 = fourierCoeff f 0 := by
  have hR' : (R : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hR.ne'
  rw [fourierCoeff_orbitFejer hf,fourier_zero]
  simp [orbitGeometric,Finset.sum_const,nsmul_eq_mul,hR']

theorem orbitMean_variation {f : PhaseCircle → ℂ} (ω x : PhaseCircle)
    {R : ℕ} (hR : 0 < R) {E : ℝ}
    (h : ∀ j < R, ‖f (x+j • ω)-f x‖ ≤ E) :
    ‖orbitMean f ω R x-f x‖ ≤ E := by
  have hR' : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  have hRc : (R : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hR.ne'
  have hEq : orbitMean f ω R x-f x =
      (R : ℂ)⁻¹ * ∑ j ∈ Finset.range R, (f (x+j • ω)-f x) := by
    simp only [orbitMean,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_sub]
    rw [← mul_assoc (R : ℂ)⁻¹ (R : ℂ),inv_mul_cancel₀ hRc,one_mul]
  rw [hEq,norm_mul,norm_inv,Complex.norm_natCast]
  apply (inv_mul_le_iff₀ hR').mpr
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun j hj => h j (Finset.mem_range.mp hj))).trans_eq
    (by simp [nsmul_eq_mul,mul_comm]))

theorem orbitFejer_variation {f : PhaseCircle → ℂ} (ω x : PhaseCircle)
    {R : ℕ} (hR : 0 < R) {E : ℝ}
    (hp : ∀ y : PhaseCircle, ∀ j < R, ‖f (y+j • ω)-f y‖ ≤ E)
    (hn : ∀ j < R, ‖f (x+j • (-ω))-f x‖ ≤ E) :
    ‖orbitFejer f ω R x-f x‖ ≤ 2*E := by
  have hR' : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  have hRc : (R : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hR.ne'
  let g := orbitMean f ω R
  have hg (y : PhaseCircle) : ‖g y-f y‖ ≤ E := orbitMean_variation ω y hR (hp y)
  have hb : ‖orbitMean g (-ω) R x-orbitMean f (-ω) R x‖ ≤ E := by
    simp only [orbitMean,← mul_sub,← Finset.sum_sub_distrib,norm_mul,norm_inv,Complex.norm_natCast]
    apply (inv_mul_le_iff₀ hR').mpr
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun j _ => hg (x+j • (-ω)))).trans_eq
      (by simp [nsmul_eq_mul,mul_comm]))
  change ‖orbitMean g (-ω) R x-f x‖ ≤ _
  rw [show orbitMean g (-ω) R x-f x =
      (orbitMean g (-ω) R x-orbitMean f (-ω) R x)+(orbitMean f (-ω) R x-f x) by ring]
  exact (norm_add_le _ _).trans ((add_le_add hb (orbitMean_variation (-ω) x hR hn)).trans_eq (by ring))

#print axioms orbitFejer_variation
end ExtendedHarper
