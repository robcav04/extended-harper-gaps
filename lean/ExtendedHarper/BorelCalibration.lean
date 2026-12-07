import ExtendedHarper.BorelCalculus

/-! The bounded Borel calculus agrees with the continuous calculus on continuous
functions. -/

noncomputable section
namespace ExtendedHarper
open Set Filter Topology MeasureTheory
open scoped ContinuousFunctionalCalculus

/-- The bounded Borel construction extends the continuous real calculus. -/
theorem borelRealCFC_eq_cfcHom (α : ℝ) (t : Hoppings)
    (f : C(spectrum ℝ (hamiltonian α t), ℝ))
    (M : ℝ) (hM : 0 ≤ M) (hfb : ∀ x, |f x| ≤ M) :
    borelRealCFC α t f f.continuous.measurable M hM hfb =
      cfcHom (hamiltonian_selfAdjoint α t) f := by
  exact borelRealCFC_eq_of_strong α t f f.continuous.measurable M hM hfb
    (fun _ => f) (cfcHom (hamiltonian_selfAdjoint α t) f) M
    (fun _ => hfb) (by simp) (fun _ => tendsto_const_nhds)

/-- For a globally bounded continuous function, the named complex Borel
calculus agrees with the continuous calculus on its real and imaginary parts. -/
theorem borelCFC_eq_continuous_parts (α : ℝ) (t : Hoppings)
    (Φ : ℝ → ℂ) (hΦ : Continuous Φ) (M : ℝ) (hM : 0 ≤ M) (hb : ∀ x, ‖Φ x‖ ≤ M) :
    let re : C(spectrum ℝ (hamiltonian α t), ℝ) :=
      ⟨fun x => (Φ x).re, Complex.continuous_re.comp (hΦ.comp continuous_subtype_val)⟩
    let im : C(spectrum ℝ (hamiltonian α t), ℝ) :=
      ⟨fun x => (Φ x).im, Complex.continuous_im.comp (hΦ.comp continuous_subtype_val)⟩
    borelCFC α t Φ hΦ.measurable M hM hb =
      cfcHom (hamiltonian_selfAdjoint α t) re +
      Complex.I • cfcHom (hamiltonian_selfAdjoint α t) im := by
  intro re im
  change borelRealCFC α t re _ M hM _ +
      Complex.I • borelRealCFC α t im _ M hM _ = _
  rw [borelRealCFC_eq_cfcHom, borelRealCFC_eq_cfcHom]

end ExtendedHarper
