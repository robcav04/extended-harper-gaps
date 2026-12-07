import ExtendedHarper.IrrationalReflection

/-! The factor reflection of Lemma 3.1, Step 1: conjugating one binomial factor of the
bond preserves its modulus; this holds for a nonreal root and at a zero of the bond. -/

noncomputable section

namespace ExtendedHarper
open scoped ComplexConjugate

def reflectedConstant (C s : ℝ) (u v : ℂ) : ℂ :=
  (C : ℂ) + (s : ℂ)^2 * u * conj v / (C : ℂ)

def reflectedBond (C s : ℝ) (u v ζ : ℂ) : ℂ :=
  reflectedConstant C s u v + (s : ℂ) * u * ζ + (s : ℂ) * conj v * conj ζ

theorem originalBond_factor (C D x s : ℝ) {u v ζ : ℂ} (hC : C ≠ 0)
    (hx : u + v = (x : ℂ)) (hprod : u * v = ((C * D : ℝ) : ℂ)) :
    (C : ℂ) + (s : ℂ) * (x : ℂ) * ζ + ((s^2 * D : ℝ) : ℂ) * ζ^2 =
      (C : ℂ) * (1 + (s : ℂ) * u * ζ / (C : ℂ)) *
        (1 + (s : ℂ) * v * ζ / (C : ℂ)) := by
  have hc : (C : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hC
  push_cast at hprod ⊢
  rw [← hx]
  field_simp
  linear_combination -((s : ℂ)^2 * ζ^2) * hprod

theorem reflectedBond_factor (C s : ℝ) (u v ζ : ℂ) (hC : C ≠ 0)
    (hζ : ‖ζ‖ = 1) :
    reflectedBond C s u v ζ =
      (C : ℂ) * (1 + (s : ℂ) * u * ζ / (C : ℂ)) *
        conj (1 + (s : ℂ) * v * ζ / (C : ℂ)) := by
  have hc : (C : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hC
  have hu : ζ * conj ζ = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ]
    norm_num
  unfold reflectedBond reflectedConstant
  simp only [map_add, map_one, map_div₀, map_mul, Complex.conj_ofReal]
  field_simp
  linear_combination -((s : ℂ)^2 * u * conj v) * hu

theorem norm_reflectedBond_eq (C D x s : ℝ) {u v ζ : ℂ} (hC : C ≠ 0)
    (hζ : ‖ζ‖ = 1) (hx : u + v = (x : ℂ)) (hprod : u * v = ((C * D : ℝ) : ℂ)) :
    ‖reflectedBond C s u v ζ‖ =
      ‖(C : ℂ) + (s : ℂ) * (x : ℂ) * ζ + ((s^2 * D : ℝ) : ℂ) * ζ^2‖ := by
  rw [reflectedBond_factor C s u v ζ hC hζ,
    originalBond_factor C D x s hC hx hprod]
  simp only [norm_mul, Complex.norm_conj]

end ExtendedHarper
