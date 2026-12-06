import ExtendedHarper.ForwardResponse
import ExtendedHarper.ReflectionPairs

/-! The two-path cancellation and the binomial factors printed in §3.2. -/

noncomputable section
namespace ExtendedHarper

private theorem weakExample_phase_int_pi (R : ℤ) :
    Reflection.phase (R * Real.pi) = (-1 : ℂ)^R := by
  unfold Reflection.phase
  push_cast
  rw [mul_assoc, Complex.exp_int_mul, Complex.exp_pi_mul_I]

/-- The literal detuning at the sole intermediate harmonic when h=2. -/
theorem weakReflection_two_detuning (w : ℝ) (R : ℤ) (C : ℝ) :
    rowFreeEnergy w R 2 C 0-rowFreeEnergy w R 2 C 1 =
      -4*(-1 : ℝ)^R*C*(Real.sin w)^2 := by
  unfold rowFreeEnergy harmonicMomentum
  norm_num
  rw [show (R:ℝ)*Real.pi + -(2*w) = (R:ℝ)*Real.pi-2*w by ring]
  rw [Real.cos_int_mul_pi_sub, Real.cos_int_mul_pi, Real.cos_two_mul']
  linear_combination 2*C*(-1 : ℝ)^R * (Real.sin_sq_add_cos_sq w)

/-- The single-single and double forward paths at the printed free energy. -/
theorem weakReflection_two_paths (w : ℝ) (R : ℤ) (C D x y : ℝ) :
    forwardAmplitudeAtEnergy w R 2 C D x y (rowFreeEnergy w R 2 C 0) =
      ((y : ℂ)+(-1 : ℂ)^R*x*Reflection.phase (-w))*
        ((y : ℂ)+(-1 : ℂ)^R*x*Reflection.phase w) /
        ((-4*(-1 : ℝ)^R*C*(Real.sin w)^2 : ℝ) : ℂ) + (-1 : ℂ)^R*D := by
  have h0 : harmonicMomentum w R 2 0 + w = R * Real.pi + (-w) := by
    unfold harmonicMomentum
    push_cast
    ring
  have h1 : harmonicMomentum w R 2 1 + w = R * Real.pi + w := by
    unfold harmonicMomentum
    push_cast
    ring
  have h2 : harmonicMomentum w R 2 0 + 2*w = R * Real.pi := by
    unfold harmonicMomentum
    push_cast
    ring
  unfold forwardAmplitudeAtEnergy
  norm_num [Reflection.forwardWalkWeight, harmonicSingle, harmonicDouble, harmonicDetuning]
  rw [h0,h1,h2,Reflection.phase_add,Reflection.phase_add,weakExample_phase_int_pi,
    ← Complex.ofReal_sub,weakReflection_two_detuning]
  push_cast
  ring

/-- For the printed parameters the two components are nonzero and cancel. -/
theorem weakReflection_two_nonzero_cancel (w : ℝ) (R : ℤ) (hw : Real.sin w ≠ 0) :
    let y := 2*|Real.sin w|
    let E := rowFreeEnergy w R 2 1 0
    let S := harmonicSingle w R 2 0 y 1 0 * harmonicSingle w R 2 0 y 1 1 /
      harmonicDetuning w R 2 1 E 1
    let T := harmonicDouble w R 2 1 1 0
    S ≠ 0 ∧ T ≠ 0 ∧ S + T = 0 ∧ forwardAmplitudeAtEnergy w R 2 1 1 0 y E = 0 := by
  dsimp only
  have h2 : harmonicMomentum w R 2 0 + 2*w = R * Real.pi := by
    unfold harmonicMomentum
    push_cast
    ring
  have hpow : ((-1 : ℂ)^R)^2 = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm R _, zpow_mul]
    norm_num
  have hε : (-1 : ℂ)^R ≠ 0 := zpow_ne_zero _ (by norm_num)
  have hd : harmonicDouble w R 2 1 1 0 = (-1 : ℂ)^R := by
    norm_num [harmonicDouble,h2,weakExample_phase_int_pi]
  have hs : harmonicSingle w R 2 0 (2*|Real.sin w|) 1 0 *
      harmonicSingle w R 2 0 (2*|Real.sin w|) 1 1 /
      harmonicDetuning w R 2 1 (rowFreeEnergy w R 2 1 0) 1 = -((-1 : ℂ)^R) := by
    norm_num [harmonicSingle,harmonicDetuning]
    rw [← Complex.ofReal_sub,weakReflection_two_detuning]
    push_cast
    have hc : (↑(Real.sin w) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw
    have ha : (↑|Real.sin w| : ℂ)^2 = (↑(Real.sin w) : ℂ)^2 := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, sq_abs]
    rw [show (2 : ℂ)*↑|Real.sin w| *(2*↑|Real.sin w|) = 4*(↑|Real.sin w| : ℂ)^2 by ring,ha, ← Complex.ofReal_sin]
    field_simp [hε,hc]
    ring_nf
    rw [hpow]
  rw [hs,hd]
  refine ⟨neg_ne_zero.mpr hε,hε,neg_add_cancel _,?_⟩
  rw [weakReflection_two_paths]
  norm_num
  have h := hs
  norm_num [harmonicSingle,harmonicDetuning] at h
  rw [← Complex.ofReal_sub,weakReflection_two_detuning] at h
  norm_num at h
  rw [h,neg_add_cancel]

/-- Irrational flux gives the nonzero sine required by the two-path example. -/
theorem weakReflection_two_nonzero_cancel_at_flux (α : ℝ) (hα : Irrational α) (R : ℤ) :
    let w := Real.pi*α
    let y := 2*|Real.sin w|
    let E := rowFreeEnergy w R 2 1 0
    let S := harmonicSingle w R 2 0 y 1 0 * harmonicSingle w R 2 0 y 1 1 /
      harmonicDetuning w R 2 1 E 1
    let T := harmonicDouble w R 2 1 1 0
    S ≠ 0 ∧ T ≠ 0 ∧ S + T = 0 ∧ forwardAmplitudeAtEnergy w R 2 1 1 0 y E = 0 := by
  apply weakReflection_two_nonzero_cancel
  intro h
  obtain ⟨n,hn⟩ := Real.sin_eq_zero_iff.mp h
  have hαn : α = (n : ℝ) := by
    apply mul_left_cancel₀ Real.pi_ne_zero
    linear_combination -hn
  exact ((irrational_iff_ne_rational α).mp hα n 1 one_ne_zero) (by simpa using hαn)

/-- Putting the two literal paths over the detuning gives the printed mark. -/
theorem weakReflection_two_common_numerator (w : ℝ) (R : ℤ) (C D x y : ℝ) :
    harmonicSingle w R 2 x y 1 0 * harmonicSingle w R 2 x y 1 1 +
      harmonicDouble w R 2 D 1 0 * harmonicDetuning w R 2 C (rowFreeEnergy w R 2 C 0) 1 =
      (Reflection.restoredMark x y (C*D) (R*Real.pi+w) : ℂ) := by
  have h0 : harmonicMomentum w R 2 0 + w = R * Real.pi + (-w) := by
    unfold harmonicMomentum
    push_cast
    ring
  have h1 : harmonicMomentum w R 2 1 + w = R * Real.pi + w := by
    unfold harmonicMomentum
    push_cast
    ring
  have h2 : harmonicMomentum w R 2 0 + 2*w = R * Real.pi := by
    unfold harmonicMomentum
    push_cast
    ring
  have hpow : ((-1 : ℂ)^R)^2 = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm R _, zpow_mul]
    norm_num
  have hi := Reflection.phase_inv w
  have hz : Reflection.phase (-w) * Reflection.phase w = 1 := by
    rw [← Reflection.phase_add]
    simp [Reflection.phase]
  have hplus : Reflection.phase (-w) + Reflection.phase w = 2*(Real.cos w : ℂ) := by
    rw [← hi,add_comm]
    exact Reflection.phase_add_inverse w
  norm_num [harmonicSingle,harmonicDouble,harmonicDetuning]
  rw [h0,h1,h2,Reflection.phase_add,Reflection.phase_add,weakExample_phase_int_pi,
    ← Complex.ofReal_sub,weakReflection_two_detuning,Reflection.restoredMark,Real.cos_add,
    Real.sin_add,Real.cos_int_mul_pi,Real.sin_int_mul_pi]
  push_cast
  simp only [zero_mul,sub_zero,zero_add]
  let ε := (-1 : ℂ)^R
  calc
    _ = (y : ℂ)^2 + (x : ℂ)^2 * ε^2 * (Reflection.phase (-w) * Reflection.phase w) +
        (x : ℂ)*y*ε*(Reflection.phase (-w) + Reflection.phase w) -
        4*ε^2*C*D*(Real.sin w : ℂ)^2 := by rw [← Complex.ofReal_sin]; dsimp [ε]; ring
    _ = _ := by rw [hz,hplus]; dsimp [ε]; rw [← Complex.ofReal_cos,← Complex.ofReal_sin]; ring_nf; rw [hpow]; ring

/-- The two printed binomial factors with r₊+r₋=y and r₊r₋=uv. -/
theorem weakReflection_two_binomials (y u v z rp rm : ℂ)
    (hs : rp+rm=y) (hp : rp*rm=u*v)
    (hz : z ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) :
    y+u*z+v/z = (v/z)*(1+u*z/rp)*(1+u*z/rm) := by
  have hrp : rp ≠ 0 := fun h => mul_ne_zero hu hv (by rw [← hp,h,zero_mul])
  have hrm : rm ≠ 0 := fun h => mul_ne_zero hu hv (by rw [← hp,h,mul_zero])
  field_simp
  rw [← hs]
  linear_combination (z * (rp+rm+u*z))*hp

/-- The equal axial crossings have the printed geometric phase. -/
theorem weakReflection_equal_crossings (w : ℝ) (R : ℤ) (h : ℕ) (x s : ℝ) (j : ℕ) :
    harmonicSingle w R h x x s (j : ℤ) =
      (s : ℂ)*x*(1 + Reflection.phase (harmonicMomentum w R h 0+w) * Reflection.phase (2*w)^j) := by
  have hj : harmonicMomentum w R h (j : ℤ)+w =
      (harmonicMomentum w R h 0+w)+(j : ℝ)*(2*w) := by
    unfold harmonicMomentum
    push_cast
    ring
  rw [harmonicSingle,hj,Reflection.phase_add,← Reflection.phase_pow]
  ring

/-- A cyclic gauge with both axial hops advancing one site. -/
def weakAxialCutEast (f : ℤ → ℂ) (j : ℤ) : ℂ := f (j+1)

def weakAxialCutNorth (α : ℝ) (f : ℤ → ℂ) (j : ℤ) : ℂ :=
  -Reflection.phase ((2*Real.pi*α)*j) * f (j+1)

theorem weakAxialCut_east_north (α : ℝ) (f : ℤ → ℂ) (j : ℤ) :
    weakAxialCutEast (weakAxialCutNorth α f) j =
      Reflection.phase (2*Real.pi*α) * weakAxialCutNorth α (weakAxialCutEast f) j := by
  unfold weakAxialCutEast weakAxialCutNorth
  push_cast
  rw [mul_add,mul_one,Reflection.phase_add]
  ring

theorem weakAxialCut_bond (α : ℝ) (f : ℤ → ℂ) (j : ℤ) :
    weakAxialCutEast f j + weakAxialCutNorth α f j =
      (1 - Reflection.phase ((2*Real.pi*α)*j)) * f (j+1) := by
  unfold weakAxialCutEast weakAxialCutNorth
  ring

theorem weakAxialCut_at_zero (α : ℝ) (f : ℤ → ℂ) :
    weakAxialCutEast f 0 + weakAxialCutNorth α f 0 = 0 := by
  rw [weakAxialCut_bond]
  simp [Reflection.phase]

open scoped Function

private theorem weakAxialCutEast_iterate (n : ℕ) (f : ℤ → ℂ) (j : ℤ) :
    (weakAxialCutEast^[n]) f j = f (j+n) := by
  induction n generalizing j with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',weakAxialCutEast,ih]
    congr 1
    omega

private theorem weakAxialCutNorth_iterate (α : ℝ) (n : ℕ) (f : ℤ → ℂ) (j : ℤ) :
    ((weakAxialCutNorth α)^[n]) f j =
      Reflection.phase ((n : ℝ)*Real.pi+Real.pi*α*n*(2*(j : ℝ)+n-1)) * f (j+n) := by
  induction n generalizing j with
  | zero => simp [Reflection.phase]
  | succ n ih =>
    rw [Function.iterate_succ_apply',weakAxialCutNorth,ih]
    have hm : -Reflection.phase ((2*Real.pi*α)*j) =
        Reflection.phase (Real.pi+(2*Real.pi*α)*j) := by
      rw [Reflection.phase_add,show Reflection.phase Real.pi = (-1 : ℂ) by
        simpa using weakExample_phase_int_pi 1,neg_one_mul]
    rw [hm,← mul_assoc,← Reflection.phase_add]
    congr 2
    · push_cast
      ring
    · omega

private theorem weakAxialCut_wrap_odd (p : ℤ) (q : ℕ)
    (hpq : Int.gcd (q : ℤ) p = 1) : Odd ((q : ℤ)+p*((q : ℤ)-1)) := by
  rcases Int.even_or_odd (q : ℤ) with ⟨k,hk⟩ | ⟨k,hk⟩
  · have hp : Odd p := by
      rcases Int.even_or_odd p with ⟨l,hl⟩ | ho
      · have hh : (2 : ℤ) ∣ (Int.gcd (q : ℤ) p : ℤ) :=
          Int.dvd_coe_gcd ⟨k,by omega⟩ ⟨l,by omega⟩
        rw [hpq] at hh
        norm_num at hh
      · exact ho
    rcases hp with ⟨l,hl⟩
    use k + l*((q : ℤ)-1) + k - 1
    calc
      (q : ℤ)+p*((q : ℤ)-1) =
          (q : ℤ)+ (2*l+1)*((q : ℤ)-1) := by rw [show p=2*l+1 by omega]
      _ = _ := by rw [show (q : ℤ)=2*k by omega]; ring
  · use k+p*k
    rw [show (q : ℤ)=2*k+1 by omega]
    ring

/-- On q-periodic sequences, the cyclic gauge indeed has wraps (1,-1). -/
theorem weakAxialCut_wraps (p : ℤ) (q : ℕ) (hq : 0 < q)
    (hpq : Int.gcd (q : ℤ) p = 1) (f : ℤ → ℂ)
    (hf : ∀ j, f (j+q) = f j) (j : ℤ) :
    (weakAxialCutEast^[q]) f j = f j ∧
      ((weakAxialCutNorth ((p : ℝ)/q))^[q]) f j = -(f j) := by
  rw [weakAxialCutEast_iterate,weakAxialCutNorth_iterate,hf]
  refine ⟨rfl,?_⟩
  have hq' : (q : ℝ) ≠ 0 := by positivity
  have he : (q : ℝ)*Real.pi+Real.pi*((p : ℝ)/q)*q*(2*(j : ℝ)+q-1) =
      (((q : ℤ)+p*((q : ℤ)-1) : ℤ) : ℝ)*Real.pi + ((p*j : ℤ) : ℝ)*(2*Real.pi) := by
    push_cast
    field_simp
    ring
  rw [he,Reflection.phase_add,Reflection.phase_int_twopi,mul_one,weakExample_phase_int_pi,
    (weakAxialCut_wrap_odd p q hpq).neg_zpow,one_zpow,neg_one_mul]

/-- Both hops preserve q-periodic sequences at the stated rational field. -/
theorem weakAxialCut_preserves_periodicity (p : ℤ) (q : ℕ) (hq : 0 < q) (f : ℤ → ℂ)
    (hf : ∀ j, f (j+q) = f j) (j : ℤ) :
    weakAxialCutEast f (j+q) = weakAxialCutEast f j ∧
      weakAxialCutNorth ((p : ℝ)/q) f (j+q) = weakAxialCutNorth ((p : ℝ)/q) f j := by
  have hej : j+(q : ℤ)+1 = j+1+q := by ring
  constructor
  · simp [weakAxialCutEast,hej,hf]
  · unfold weakAxialCutNorth
    rw [hej,hf]
    push_cast
    have hq' : (q : ℝ) ≠ 0 := by positivity
    rw [show 2*Real.pi*((p : ℝ)/q)*((j : ℝ)+q) =
        2*Real.pi*((p : ℝ)/q)*(j : ℝ)+(p : ℝ)*(2*Real.pi) by field_simp,
      Reflection.phase_add,Reflection.phase_int_twopi,mul_one]

#print axioms weakReflection_two_paths
#print axioms weakReflection_two_nonzero_cancel
#print axioms weakReflection_two_nonzero_cancel_at_flux
#print axioms weakReflection_two_common_numerator
#print axioms weakReflection_two_binomials
#print axioms weakReflection_equal_crossings
#print axioms weakAxialCut_at_zero
#print axioms weakAxialCut_wraps
#print axioms weakAxialCut_preserves_periodicity

end ExtendedHarper
