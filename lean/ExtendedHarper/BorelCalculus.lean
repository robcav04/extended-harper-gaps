import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import ExtendedHarper.BorelReal
import ExtendedHarper.BorelUnique

/-! The bounded Borel functional calculus of `H` used in (2.1), built from strong limits
of the continuous calculus. -/

noncomputable section
namespace ExtendedHarper
open Set Filter Topology MeasureTheory
open scoped ContinuousFunctionalCalculus

/-- The chosen strong limit of continuous approximations of a bounded real
Borel function. The choice of approximants will not affect the operator. -/
def borelRealCFC (α : ℝ) (t : Hoppings)
    (f : spectrum ℝ (hamiltonian α t) → ℝ) (hf : Measurable f)
    (M : ℝ) (hM : 0 ≤ M) (hfb : ∀ x, |f x| ≤ M) : PlaneOperator :=
  (borel_real_operator α t f hf M hM hfb).choose_spec.choose

theorem borelRealCFC_spec (α : ℝ) (t : Hoppings)
    (f : spectrum ℝ (hamiltonian α t) → ℝ) (hf : Measurable f)
    (M : ℝ) (hM : 0 ≤ M) (hfb : ∀ x, |f x| ≤ M) :
    let H := hamiltonian α t
    let hH := hamiltonian_selfAdjoint α t
    let B := borelRealCFC α t f hf M hM hfb
    ∃ g : ℕ → C(spectrum ℝ H, ℝ),
      (∀ n x, |g n x| ≤ M) ∧
      (∀ n, (∫ x, (f x - g n x)^2 ∂siteMeasure H hH) ≤ (1/2 : ℝ)^n) ∧
      ‖B‖ ≤ M ∧
      (∀ v : Plane, Tendsto (fun n => cfcHom hH (g n) v) atTop (𝓝 (B v))) ∧
      (∀ p : Site, Commute B (magneticHop (-α) (-p))) ∧
      ∀ p : Site, inner ℂ (siteVector p) (B (siteVector p)) =
        ((∫ x, f x ∂siteMeasure H hH : ℝ) : ℂ) := by
  dsimp only
  let h := borel_real_operator α t f hf M hM hfb
  exact ⟨h.choose, h.choose_spec.choose_spec⟩

theorem borelRealCFC_eq_of_strong (α : ℝ) (t : Hoppings)
    (f : spectrum ℝ (hamiltonian α t) → ℝ) (hf : Measurable f)
    (M : ℝ) (hM : 0 ≤ M) (hfb : ∀ x, |f x| ≤ M)
    (k : ℕ → C(spectrum ℝ (hamiltonian α t),ℝ)) (D : PlaneOperator) (P : ℝ)
    (hk : ∀ n x, |k n x| ≤ P)
    (hka : Tendsto (fun n => ∫ x, (f x-k n x)^2 ∂siteMeasure (hamiltonian α t)
      (hamiltonian_selfAdjoint α t)) atTop (𝓝 0))
    (hks : ∀ v : Plane, Tendsto (fun n => cfcHom (hamiltonian_selfAdjoint α t) (k n) v)
      atTop (𝓝 (D v))) : borelRealCFC α t f hf M hM hfb = D := by
  obtain ⟨g,hg,hga,_,hgs,_,_⟩ := borelRealCFC_spec α t f hf M hM hfb
  have ht : Tendsto (fun n : ℕ => (1/2 : ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  exact borel_real_unique α t f hf g k _ D M M P hfb hg hk
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => integral_nonneg fun _ => sq_nonneg _) hga)
    hka hgs hks

/-- A named bounded Borel calculus, built from real and imaginary strong
limits of the continuous calculus on the spectrum. -/
def borelCFC (α : ℝ) (t : Hoppings) (Φ : ℝ → ℂ)
    (hΦ : Measurable Φ) (M : ℝ) (hM : 0 ≤ M) (hΦb : ∀ x, ‖Φ x‖ ≤ M) :
    PlaneOperator :=
  borelRealCFC α t (fun x => (Φ x).re)
    (Complex.continuous_re.measurable.comp (hΦ.comp measurable_subtype_coe))
    M hM (fun x => (Complex.abs_re_le_norm (Φ x)).trans (hΦb x)) +
  Complex.I • borelRealCFC α t (fun x => (Φ x).im)
    (Complex.continuous_im.measurable.comp (hΦ.comp measurable_subtype_coe))
    M hM (fun x => (Complex.abs_im_le_norm (Φ x)).trans (hΦb x))

/-- The operator is unchanged if the same function is supplied with a
different global bound. -/
theorem borelCFC_bound_independent (α : ℝ) (t : Hoppings)
    (Φ : ℝ → ℂ) (hΦ : Measurable Φ) (M N : ℝ) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hbM : ∀ x, ‖Φ x‖ ≤ M) (hbN : ∀ x, ‖Φ x‖ ≤ N) :
    borelCFC α t Φ hΦ M hM hbM =
      borelCFC α t Φ hΦ N hN hbN := by
  have hpart (f : spectrum ℝ (hamiltonian α t) → ℝ) (hf : Measurable f)
      (hfM : ∀ x, |f x| ≤ M) (hfN : ∀ x, |f x| ≤ N) :
      borelRealCFC α t f hf M hM hfM =
        borelRealCFC α t f hf N hN hfN := by
    obtain ⟨g,hg,hga,_,hgs,_,_⟩ := borelRealCFC_spec α t f hf N hN hfN
    have ht : Tendsto (fun n : ℕ => (1/2 : ℝ)^n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    exact borelRealCFC_eq_of_strong α t f hf M hM hfM g _ N hg
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
        (fun _ => integral_nonneg fun _ => sq_nonneg _) hga) hgs
  unfold borelCFC
  rw [hpart (fun x => (Φ x).re), hpart (fun x => (Φ x).im)]

/-- Bounded Borel functional calculus on the magnetic plane: performed
by strong limits of continuous functions of H, not by an
assigned value for the desired diagonal entry. The normalized DOS
represents the resulting diagonal at every site. -/
theorem borelCFC_spec (α : ℝ) (t : Hoppings)
    (Φ : ℝ → ℂ) (hΦ : Measurable Φ) (M : ℝ) (hM : 0 ≤ M) (hΦb : ∀ x, ‖Φ x‖ ≤ M) :
    let B := borelCFC α t Φ hΦ M hM hΦb
    ∃ (g k : ℕ → C(spectrum ℝ (hamiltonian α t), ℝ)),
      (∀ n x, |g n x| ≤ M ∧ |k n x| ≤ M) ∧
      (∀ n, (∫ x, ((Φ x).re-g n x)^2 ∂siteMeasure (hamiltonian α t)
        (hamiltonian_selfAdjoint α t)) ≤ (1/2 : ℝ)^n) ∧
      (∀ n, (∫ x, ((Φ x).im-k n x)^2 ∂siteMeasure (hamiltonian α t)
        (hamiltonian_selfAdjoint α t)) ≤ (1/2 : ℝ)^n) ∧
      (∀ v : Plane, Tendsto
        (fun n => cfcHom (hamiltonian_selfAdjoint α t) (g n) v +
          Complex.I • cfcHom (hamiltonian_selfAdjoint α t) (k n) v)
        atTop (𝓝 (B v))) ∧
      (∀ p : Site, Commute B (magneticHop (-α) (-p))) ∧
      ∀ p : Site, inner ℂ (siteVector p) (B (siteVector p)) =
        ∫ x, Φ x ∂siteEnergyMeasure (hamiltonian α t) (hamiltonian_selfAdjoint α t) := by
  let H := hamiltonian α t
  let hH : IsSelfAdjoint H := hamiltonian_selfAdjoint α t
  let μ := siteMeasure H hH
  let u : spectrum ℝ H → ℂ := fun x => Φ x
  have hu : Measurable u := hΦ.comp measurable_subtype_coe
  have huI : Integrable u μ := Integrable.of_bound hu.aestronglyMeasurable M
    (ae_of_all _ fun x => hΦb x)
  obtain ⟨g,hg,hgL,_,hgStrong,hgComm,hgDiag⟩ :=
    borelRealCFC_spec α t (fun x => (u x).re)
      (Complex.continuous_re.measurable.comp hu) M hM
      (fun x => (Complex.abs_re_le_norm (u x)).trans (hΦb x))
  obtain ⟨k,hk,hkL,_,hkStrong,hkComm,hkDiag⟩ :=
    borelRealCFC_spec α t (fun x => (u x).im)
      (Complex.continuous_im.measurable.comp hu) M hM
      (fun x => (Complex.abs_im_le_norm (u x)).trans (hΦb x))
  refine ⟨g,k, (fun n x => ⟨hg n x,hk n x⟩),hgL,hkL,
    (fun v => (hgStrong v).add ((hkStrong v).const_smul Complex.I)), ?_, ?_⟩
  · intro p
    exact (hgComm p).add_left ((hkComm p).smul_left Complex.I)
  · intro p
    simp only [borelCFC, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply]
    rw [inner_add_right, inner_smul_right, hgDiag p, hkDiag p, mul_comm Complex.I]
    change ((∫ x, (u x).re ∂μ : ℝ) : ℂ) + ((∫ x, (u x).im ∂μ : ℝ) : ℂ) * Complex.I =
      ∫ x, Φ x ∂Measure.map (Subtype.val : spectrum ℝ H → ℝ) μ
    rw [integral_map measurable_subtype_coe.aemeasurable hΦ.aestronglyMeasurable]
    exact integral_re_add_im huI

/-- Existential form of the named bounded Borel calculus. -/
theorem borel_operator (α : ℝ) (t : Hoppings)
    (Φ : ℝ → ℂ) (hΦ : Measurable Φ) (M : ℝ) (hM : 0 ≤ M) (hΦb : ∀ x, ‖Φ x‖ ≤ M) :
    ∃ (g k : ℕ → C(spectrum ℝ (hamiltonian α t), ℝ)) (B : PlaneOperator),
      (∀ n x, |g n x| ≤ M ∧ |k n x| ≤ M) ∧
      (∀ n, (∫ x, ((Φ x).re-g n x)^2 ∂siteMeasure (hamiltonian α t)
        (hamiltonian_selfAdjoint α t)) ≤ (1/2 : ℝ)^n) ∧
      (∀ n, (∫ x, ((Φ x).im-k n x)^2 ∂siteMeasure (hamiltonian α t)
        (hamiltonian_selfAdjoint α t)) ≤ (1/2 : ℝ)^n) ∧
      (∀ v : Plane, Tendsto
        (fun n => cfcHom (hamiltonian_selfAdjoint α t) (g n) v +
          Complex.I • cfcHom (hamiltonian_selfAdjoint α t) (k n) v)
        atTop (𝓝 (B v))) ∧
      (∀ p : Site, Commute B (magneticHop (-α) (-p))) ∧
      ∀ p : Site, inner ℂ (siteVector p) (B (siteVector p)) =
        ∫ x, Φ x ∂siteEnergyMeasure (hamiltonian α t) (hamiltonian_selfAdjoint α t) := by
  obtain ⟨g,k,h⟩ := borelCFC_spec α t Φ hΦ M hM hΦb
  exact ⟨g,k,borelCFC α t Φ hΦ M hM hΦb,h⟩

end ExtendedHarper

