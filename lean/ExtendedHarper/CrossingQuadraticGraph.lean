import ExtendedHarper.AmplitudeParity

/-! Quadratic displacement of the energy and momentum of the
crossing: the linear terms vanish by the evenness of the two analytic germs. -/

noncomputable section
namespace ExtendedHarper
open Filter Asymptotics
open scoped Topology

/-- The tuned centre and shifted momentum move by at most quadratic order
in the weak coupling, with a common bound on both coordinates. -/
theorem actualCrossing_graph_quadratic (α : ℝ) (hα : Irrational α)
    (C y : ℝ) (hC : C ≠ 0) (R : ℤ) (h : ℕ) (hh : 0 < h) (u v : ℂ)
    (e t : ℝ → ℝ)
    (he : e 0 = rowFreeEnergy (Real.pi*α) R h C 0) (ht : t 0 = 0)
    (heA : AnalyticAt ℝ e 0) (htA : AnalyticAt ℝ t 0)
    (htuned : ∀ᶠ s in 𝓝 0,
      let B := effectivePair α C y s (t s) R h u v (e s)
      B 0 0 = (e s : ℂ) ∧ B 1 1 = (e s : ℂ)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ s in 𝓝 0,
      |e s-rowFreeEnergy (Real.pi*α) R h C 0| ≤ K*|s|^2 ∧ |t s| ≤ K*|s|^2 := by
  have hEven := actualCrossing_graph_even α hα C y hC R h hh u v
    e t he ht heA htA htuned
  have hE : AnalyticAt ℝ (fun s => (e s : ℂ)) 0 :=
    (Complex.ofRealCLM.analyticAt (e 0)).comp heA
  have hT : AnalyticAt ℝ (fun s => (t s : ℂ)) 0 :=
    (Complex.ofRealCLM.analyticAt (t 0)).comp htA
  obtain ⟨Ke,hKe,hBe⟩ := isBigO_iff'.mp
    (even_analytic_error hE (hEven.mono fun s hs => congrArg Complex.ofReal hs.1))
  obtain ⟨Kt,hKt,hBt⟩ := isBigO_iff'.mp
    (even_analytic_error hT (hEven.mono fun s hs => congrArg Complex.ofReal hs.2))
  refine ⟨max Ke Kt,hKe.le.trans (le_max_left _ _),?_⟩
  filter_upwards [hBe,hBt] with s hse hst
  have hEn : |e s-rowFreeEnergy (Real.pi*α) R h C 0| ≤ Ke*|s|^2 := by
    simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, he,
      abs_of_nonneg (sq_nonneg |s|)] using hse
  have hTn : |t s| ≤ Kt*|s|^2 := by
    simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ht, sub_zero,
      abs_of_nonneg (sq_nonneg |s|)] using hst
  exact ⟨hEn.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
    hTn.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩

end ExtendedHarper
