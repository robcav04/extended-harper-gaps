import ExtendedHarper.WeakGapWaveMargin
import ExtendedHarper.ResponseUniformDiagonal
import ExtendedHarper.SignTransport

/-! The centre sign follows the direct spectral margin and the spliced
decaying-wave source estimate, without using the edge asymptotics. -/

noncomputable section
namespace ExtendedHarper

open Set Filter Topology
open scoped Matrix Matrix.Norms.L2Operator
set_option maxHeartbeats 1400000

theorem openingAndSignAtTunedCentre
    (α : ℝ) (hα : Irrational α) (n m : ℤ) (hh : 0 < m.natAbs)
    (C D x y : ℝ) (hC : 0 < C) (hD : |D| ≤ C) (hx : |x| ≤ C+D)
    (u v : ℂ) (huv : u+v = (x : ℂ)) (hp : u*v = ((C*D : ℝ) : ℂ))
    (hN₀ : 0 < (n : ℝ)+(m : ℝ)*α) (hN₁ : (n : ℝ)+(m : ℝ)*α < 1)
    (hA : leadingAmplitude α n m C D x y ≠ 0)
    (e t : ℝ → ℝ)
    (he : e 0 = rowFreeEnergy (Real.pi*α) (1-n) m.natAbs C 0) (ht : t 0 = 0)
    (heA : AnalyticAt ℝ e 0) (htA : AnalyticAt ℝ t 0)
    (htuned : ∀ᶠ s in 𝓝 0,
      let B := effectivePair α C y s (t s) (1-n) m.natAbs u v (e s)
      B 0 0 = (e s : ℂ) ∧ B 1 1 = (e s : ℂ)) :
    ∃ c > 0, ∃ K ≥ 0, ∀ᶠ s in 𝓝[>] (0 : ℝ),
      let T := restoringHops C D x y s
      let H := hamiltonian α T
      let N := (n : ℝ)+(m : ℝ)*α
      let A := leadingAmplitude α n m C D x y
      let μ := |A| * s^m.natAbs
      let vel := responseVelocity α C n m
      e s ∈ Ioo (leftEdge H N) (rightEdge H N) ∧ integratedCount H (e s) = N ∧
      (∀ q ∈ realSpectrum H, c*μ ≤ |e s-q|) ∧
      ‖restoringMidpointGreen α T (e s) + (((A/|A|)/vel : ℝ) : ℂ)‖ ≤ K*s := by
  exact openingAndMirrorSource α hα n m hh C D x y hC hD hx
    u v huv hp hN₀ hN₁ hA e t he ht heA htA htuned

/-- The phase-zero centring equations (3.5) on the guard, as a germ through the free
crossing. -/
def centreGraph (α C y : ℝ) (R : ℤ) (h : ℕ) (u v : ℂ)
    (e t : ℝ → ℝ) : Prop :=
  e 0 = rowFreeEnergy (Real.pi*α) R h C 0 ∧ t 0 = 0 ∧
  AnalyticAt ℝ e 0 ∧ AnalyticAt ℝ t 0 ∧
  ∀ᶠ s in 𝓝 0,
    let B := effectivePair α C y s (t s) R h u v (e s)
    B 0 0 = (e s : ℂ) ∧ B 1 1 = (e s : ℂ)

/-- The opening and sign proposition, including unconditional existence and
uniqueness of the analytic centre and its quadratic displacement. A
nonzero reflection is needed only to infer the spectral and sign conclusions. -/
theorem weakGap_openingAndCentralSign
    (α : ℝ) (hα : Irrational α) (n m : ℤ)
    (C D x y : ℝ) (hC : 0 < C) (hD : |D| ≤ C) (hx : |x| ≤ C+D)
    (u v : ℂ) (huv : u+v = (x : ℂ)) (hp : u*v = ((C*D : ℝ) : ℂ))
    (hN₀ : 0 < (n : ℝ)+(m : ℝ)*α) (hN₁ : (n : ℝ)+(m : ℝ)*α < 1) :
    let h := m.natAbs
    let R := 1-n
    let N := (n : ℝ)+(m : ℝ)*α
    let A := leadingAmplitude α n m C D x y
    let E₀ := rowFreeEnergy (Real.pi*α) R h C 0
    ∃ e t, centreGraph α C y R h u v e t ∧
      (∀ e' t', centreGraph α C y R h u v e' t' →
        ∀ᶠ s in 𝓝 0, e s = e' s ∧ t s = t' s) ∧
      (∃ M ≥ 0, ∀ᶠ s in 𝓝 0, |e s-E₀| ≤ M*|s|^2 ∧ |t s| ≤ M*|s|^2) ∧
      (A ≠ 0 → ∃ c > 0, ∃ K ≥ 0, ∀ᶠ s in 𝓝[>] (0 : ℝ),
        let T := restoringHops C D x y s
        let H := hamiltonian α T
        let μ := |A| * s^h
        let vel := 2*C*Real.sin (Real.pi*(1-N))
        e s ∈ Ioo (leftEdge H N) (rightEdge H N) ∧ integratedCount H (e s) = N ∧
          (∀ q ∈ realSpectrum H, c*μ ≤ |e s-q|) ∧
          ‖restoringMidpointGreen α T (e s) + (((A/|A|)/vel : ℝ) : ℂ)‖ ≤ K*s) := by
  intro h R N A E₀
  have hh : 0 < m.natAbs := by
    by_contra hn
    have hm : m = 0 := by omega
    have hnp : (0 : ℤ) < n := by
      exact_mod_cast (show (0 : ℝ) < (n : ℝ) by simpa [hm] using hN₀)
    have hnt : n < (1 : ℤ) := by
      exact_mod_cast (show (n : ℝ) < (1 : ℝ) by simpa [hm] using hN₁)
    omega
  obtain ⟨e,t,he,ht,heA,htA,htuned⟩ :=
    actualCrossing_exact α hα C y hC.ne' R h hh u v
  refine ⟨e,t,⟨he,ht,heA,htA,htuned⟩,?_,?_,?_⟩
  · intro e' t' hG
    obtain ⟨he',ht',heA',htA',htuned'⟩ := hG
    exact responseCrossing_graph_unique α hα C y hC.ne' R h hh u v
      e t he ht heA htA htuned e' t' he' ht' heA' htA' htuned'
  · exact actualCrossing_graph_quadratic α hα C y hC.ne' R h hh u v
      e t he ht heA htA htuned
  · intro hA
    simpa only [N, growth_velocity_eq α C n m hC hh hN₀ hN₁] using
      openingAndSignAtTunedCentre α hα n m hh C D x y hC hD hx u v huv hp
        hN₀ hN₁ hA e t he ht heA htA htuned

/-- The central sign of Proposition 3.3 for every admissible restoring path, by the
trial-energy and point-force estimates of Lemma 3.2. -/
theorem weakSignInputs : WeakSignInputs := by
  intro α hα n m hh C D x y hC hD hx hy N A hN₀ hN₁ hA
  obtain ⟨u,v,huv,hp⟩ := Reflection.exists_reflection_roots x (C*D)
  obtain ⟨e,t,_,_,_,hOpen⟩ :=
    weakGap_openingAndCentralSign α hα n m C D x y hC hD hx
      u v huv hp hN₀ hN₁
  obtain ⟨c,hc,K,hK,hs⟩ := hOpen hA
  let vel := responseVelocity α C n m
  have hv : 0 < vel := responseVelocity_pos α C hα hC n m hh
  have hsmall : ∀ᶠ s in 𝓝[>] (0 : ℝ), K*s < vel⁻¹ := by
    have ht : Tendsto (fun s : ℝ => K*s) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hcont : Continuous (fun s : ℝ => K*s) := by fun_prop
      simpa only [mul_zero] using
        (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    exact ht.eventually (eventually_lt_nhds (inv_pos.mpr hv))
  change ∀ᶠ s in 𝓝 (0 : ℝ), s ∈ Ioi (0 : ℝ) →
    ∃ e ∈ Ioo (leftEdge (hamiltonian α (restoringHops C D x y s)) N)
      (rightEdge (hamiltonian α (restoringHops C D x y s)) N),
      A * (restoringMidpointGreen α (restoringHops C D x y s) e).re < 0
  rw [← eventually_nhdsWithin_iff]
  filter_upwards [hs,hsmall] with s hz hsm
  let G := (restoringMidpointGreen α (restoringHops C D x y s) (e s)).re
  have hG : |G+(A/|A|)/vel| ≤ K*s := by
    let W := restoringMidpointGreen α (restoringHops C D x y s) (e s) +
      (((A/|A|)/vel : ℝ) : ℂ)
    have hW : ‖W‖ ≤ K*s := by
      simpa only [W,vel,A,← growth_velocity_eq α C n m hC hh hN₀ hN₁] using hz.2.2.2
    have hRe : W.re = G+(A/|A|)/vel := by simp only [W,G,Complex.add_re,Complex.ofReal_re]
    rw [← hRe]
    exact (Complex.abs_re_le_norm W).trans hW
  refine ⟨e s,hz.1,?_⟩
  change A*G < 0
  rcases lt_or_gt_of_ne hA with hn | hp
  · have he : A/|A| = -1 := by rw [abs_of_neg hn,div_neg,div_self hn.ne]
    rw [he,neg_div,one_div] at hG
    exact mul_neg_of_neg_of_pos hn (by linarith [(abs_le.mp hG).1])
  · have he : A/|A| = 1 := by rw [abs_of_pos hp,div_self hp.ne']
    rw [he,one_div] at hG
    exact mul_neg_of_pos_of_neg hp (by linarith [(abs_le.mp hG).2])

end ExtendedHarper
