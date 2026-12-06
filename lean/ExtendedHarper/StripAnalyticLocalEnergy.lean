import ExtendedHarper.StripAnalyticEnergy

/-! The local analytic strip form of the logarithmic energy estimate.
The functions and their derivatives are used only on the strip. -/

noncomputable section
namespace ExtendedHarper
open MeasureTheory Set
set_option maxHeartbeats 1400000

private theorem hasDerivAt_complex_line_local
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : ℂ → E} {t : ℝ} {a c : ℂ} {v : E}
    (hF : HasDerivAt F v (a+(t : ℂ)*c)) :
    HasDerivAt (fun x : ℝ => F (a+(x : ℂ)*c)) (c • v) t := by
  have hh : HasDerivAt (fun x : ℝ => a+(x : ℂ)*c) c t := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const c).const_add a
  exact hF.scomp t hh

def strip_rectangular_complexJet
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {T γ : ℝ} (S : Set ℝ) {F : ℂ → E}
    (hF : AnalyticOnNhd ℂ F {z : ℂ | z.im-γ ∈ S}) (hP : ∀ z : ℂ, F (z+(T : ℂ)) = F z) :
    StripComplexJet E T S (fun p => F ((p.1 : ℂ)+((p.2+γ : ℝ) : ℂ)*Complex.I)) := by
  let ζ (p : ℝ × ℝ) := (p.1 : ℂ)+((p.2+γ : ℝ) : ℂ)*Complex.I
  have hc : Continuous ζ := by unfold ζ; fun_prop
  have hm (p : ℝ × ℝ) : (ζ p).im-γ = p.2 := by
    simp [ζ,Complex.mul_im]
  have hmS : MapsTo ζ (stripRectangle T S) {z : ℂ | z.im-γ ∈ S} := by
    intro p hp
    simpa only [mem_ofPred_eq,hm] using hp.2
  have hA (t : ℂ) (ht : t.im-γ ∈ S) : HasDerivAt F (deriv F t) t :=
    (hF t ht).differentiableAt.hasDerivAt
  have hA' (t : ℂ) (ht : t.im-γ ∈ S) :
      HasDerivAt (deriv F) (deriv (deriv F) t) t :=
    (hF.deriv t ht).differentiableAt.hasDerivAt
  have hx {G : ℂ → E} {v : E} (x y : ℝ) (hG : HasDerivAt G v (ζ (x,y))) :
      HasDerivAt (fun t => G (ζ (t,y))) v x := by
    have hh : HasDerivAt G v (((y+γ : ℝ) : ℂ)*Complex.I+(x : ℂ)*1) := by
      simpa [ζ,add_comm] using hG
    simpa [ζ,add_comm] using hasDerivAt_complex_line_local hh
  have hy {G : ℂ → E} {v : E} (x y : ℝ) (hG : HasDerivAt G v (ζ (x,y))) :
      HasDerivAt (fun t => G (ζ (x,t))) (Complex.I • v) y := by
    have hh : ∀ t : ℝ, ζ (x,t) = (x : ℂ)+(γ : ℂ)*Complex.I+(t : ℂ)*Complex.I := by
      intro t
      simp [ζ,Complex.ofReal_add]
      ring
    rw [hh y] at hG
    simpa only [hh] using hasDerivAt_complex_line_local hG
  have hdP (t : ℂ) : deriv F (t+(T : ℂ)) = deriv F t := by
    rw [← deriv_comp_add_const]
    exact congrArg (fun g : ℂ → E => deriv g t) (funext hP)
  have hZ (y : ℝ) : ζ (T,y) = ζ (0,y)+(T : ℂ) := by
    simp [ζ,add_comm]
  exact {
    F₁ := fun p => deriv F (ζ p)
    F₂ := fun p => deriv (deriv F) (ζ p)
    continuous_F := hF.continuousOn.comp hc.continuousOn hmS
    continuous_F₁ := hF.deriv.continuousOn.comp hc.continuousOn hmS
    continuous_F₂ := hF.deriv.deriv.continuousOn.comp hc.continuousOn hmS
    has_X := fun x _ y hyS => hx x y (hA (ζ (x,y)) (by rwa [hm]))
    has_XX := fun x _ y hyS => hx x y (hA' (ζ (x,y)) (by rwa [hm]))
    has_Y := fun x _ y hyS => hy x y (hA (ζ (x,y)) (by rwa [hm]))
    has_XY := fun x _ y hyS => hy x y (hA' (ζ (x,y)) (by rwa [hm]))
    seam_F := fun y _ => by change F (ζ (T,y)) = F (ζ (0,y)); rw [hZ,hP]
    seam_F₁ := fun y _ => by rw [hZ,hdP]
  }

theorem strip_normalized_log_energy_fourier
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {γ d M α β : ℝ} (hd : 0 < d) (hα : 0 ≤ α) {S : Set ℝ} (hS : IsOpen S)
    (hsub : Icc (-2*d) (2*d) ⊆ S) {F : ℂ → E} {D : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F {z : ℂ | z.im-γ ∈ S}) (hD : AnalyticOnNhd ℂ D {z : ℂ | z.im-γ ∈ S})
    (hpF : ∀ z : ℂ, F (z+((2*Real.pi : ℝ) : ℂ)) = F z)
    (hpD : ∀ z : ℂ, D (z+((2*Real.pi : ℝ) : ℂ)) = D z)
    (hnF : ∀ z : ℂ, z.im-γ ∈ S → F z ≠ 0)
    (hnD : ∀ z : ℂ, z.im-γ ∈ S → D z ≠ 0)
    (hM : ∀ z : ℂ, z.im-γ ∈ Icc (-2*d) (2*d) →
      |α*Real.log (‖F z‖^2)+β*Real.log (‖D z‖^2)| ≤ M)
    (n : ℤ) (hn : n ≠ 0) :
    ‖fourierCoeffOn Real.two_pi_pos (fun x =>
      ((α*Real.log (‖F ((x : ℂ)+(γ : ℂ)*Complex.I)‖^2) +
        β*Real.log (‖D ((x : ℂ)+(γ : ℂ)*Complex.I)‖^2) : ℝ) : ℂ)) n‖ ≤
      6*M/((n.natAbs : ℝ)*d) := by
  let ϕ (p : ℝ × ℝ) := (p.1 : ℂ)+((p.2+γ : ℝ) : ℂ)*Complex.I
  have hm (p : ℝ × ℝ) : (ϕ p).im-γ = p.2 := by simp [ϕ,Complex.mul_im]
  let JF := strip_rectangular_complexJet (T := 2*Real.pi) (γ := γ) S hF hpF
  let JD := strip_rectangular_complexJet (T := 2*Real.pi) (γ := γ) S hD hpD
  obtain ⟨JF',hF'⟩ := smoothStrip_log_sq_norm JF (fun p hp => hnF (ϕ p) (by rw [hm]; exact hp.2))
  obtain ⟨JD',hD'⟩ := smoothStrip_log_sq_abs_harmonic JD (fun p hp => hnD (ϕ p) (by rw [hm]; exact hp.2))
  let J := JF'.linear_comb JD' α β
  have hLap (p : ℝ × ℝ) (hp : p ∈ stripRectangle (2*Real.pi) (Icc (-2*d) (2*d))) :
      0 ≤ J.dxx p+J.dyy p := by
    have hpos := hF' p (show p ∈ stripRectangle (2*Real.pi) S from ⟨hp.1,hsub hp.2⟩)
    have hzero := hD' p (show p ∈ stripRectangle (2*Real.pi) S from ⟨hp.1,hsub hp.2⟩)
    change 0 ≤ α*JF'.dxx p+β*JD'.dxx p + (α*JF'.dyy p+β*JD'.dyy p)
    calc
      0 ≤ α*(JF'.dxx p+JF'.dyy p) := mul_nonneg hα hpos
      _ = α*(JF'.dxx p+JF'.dyy p)+β*(JD'.dxx p+JD'.dyy p) := by rw [hzero,mul_zero,add_zero]
      _ = _ := by ring
  have h := strip_fourierCoeffOn_decay hd hS hsub J
    (fun p hp => hM (ϕ p) (by rw [hm]; exact hp.2)) hLap n hn
  simpa only [zero_add] using h

#print axioms strip_normalized_log_energy_fourier
end ExtendedHarper
