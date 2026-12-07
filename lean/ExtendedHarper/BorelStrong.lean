import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import ExtendedHarper.Covariance

/-! Strong operator limits: uniformly bounded operators converging on lattice vectors
converge strongly, and continuous functions of `H` preserve this convergence. -/

noncomputable section

namespace ExtendedHarper

open Set Filter Topology
open scoped ContinuousFunctionalCalculus

/-- Uniform operator boundedness lets Cauchy convergence on lattice
vectors extend to all of the square-summable plane. -/
theorem borel_strong_limit (T : ℕ → PlaneOperator) (M : ℝ) (hM : 0 ≤ M)
    (hT : ∀ n, ‖T n‖ ≤ M) (hp : ∀ p : Site, CauchySeq (fun n => T n (siteVector p))) :
    ∃ B : PlaneOperator, ‖B‖ ≤ M ∧ ∀ f : Plane, Tendsto (fun n => T n f) atTop (𝓝 (B f)) := by
  classical
  have hnorm (n : ℕ) (f : Plane) : ‖T n f‖ ≤ M*‖f‖ :=
    (T n).le_of_opNorm_le (hT n) f
  have hbasis (p : Site) : ∃ a : Plane, Tendsto (fun n => T n (siteVector p)) atTop (𝓝 a) :=
    cauchySeq_tendsto_of_complete (hp p)
  choose a ha using hbasis
  have hc (f : Plane) : CauchySeq (fun n => T n f) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    let δ := ε/(4*(M+1))
    have hδ : 0 < δ := div_pos hε (by positivity)
    let w (s : Finset Site) : Plane := ∑ p ∈ s, lp.single 2 p (f p)
    have hw : Tendsto w atTop (𝓝 f) := lp.hasSum_single (by norm_num) f
    obtain ⟨s,hs⟩ := ((Metric.tendsto_nhds.1 hw) δ hδ).exists
    have hs' : ‖f-w s‖ < δ := by
      rw [dist_comm, dist_eq_norm] at hs
      exact hs
    have hsingle (p : Site) : lp.single 2 p (f p) = (f p) • siteVector p := by
      ext j
      by_cases h : j = p
      · subst j
        simp [siteVector]
      · simp [siteVector, h]
    have htw : Tendsto (fun n => T n (w s)) atTop (𝓝 (∑ p ∈ s, f p • a p)) := by
      simpa only [w, hsingle, map_sum, map_smul] using
        tendsto_finsetSum s (fun p _ => (ha p).const_smul (f p))
    obtain ⟨N,hN⟩ := (Metric.cauchySeq_iff.1 htw.cauchySeq) (ε/2) (by positivity)
    refine ⟨N,fun n hn m hm => ?_⟩
    have hnm := hN n hn m hm
    rw [dist_eq_norm] at hnm ⊢
    have hdn : ‖T n (f-w s)‖ ≤ M*‖f-w s‖ := hnorm n _
    have hdm : ‖T m (f-w s)‖ ≤ M*‖f-w s‖ := hnorm m _
    have hsplit : T n f - T m f =
        (T n (f-w s) + (T n (w s)-T m (w s)))-T m (f-w s) := by
      simp only [map_sub]
      abel
    have hMd : M*δ ≤ ε/4 := by
      dsimp [δ]
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity : 0 < 4*(M+1)) (by norm_num : (0:ℝ)<4)]
      nlinarith
    rw [hsplit]
    calc
      _ ≤ ‖T n (f-w s) + (T n (w s)-T m (w s))‖ + ‖T m (f-w s)‖ := norm_sub_le _ _
      _ ≤ (‖T n (f-w s)‖ + ‖T n (w s)-T m (w s)‖) + ‖T m (f-w s)‖ :=
        add_le_add (norm_add_le _ _) le_rfl
      _ < ε := by
        have hq := mul_le_mul_of_nonneg_left hs'.le hM
        linarith
  have he (f : Plane) : ∃ z : Plane, Tendsto (fun n => T n f) atTop (𝓝 z) :=
    cauchySeq_tendsto_of_complete (hc f)
  choose b hb using he
  let bₗ : Plane →ₗ[ℂ] Plane :=
    { toFun := b
      map_add' := fun f g => tendsto_nhds_unique (hb (f+g))
        (by simpa only [map_add] using (hb f).add (hb g))
      map_smul' := fun c f => tendsto_nhds_unique (hb (c • f))
        (by simpa only [map_smul, RingHom.id_apply] using (hb f).const_smul c) }
  have hbn (f : Plane) : ‖bₗ f‖ ≤ M*‖f‖ :=
    le_of_tendsto (hb f).norm (Eventually.of_forall fun n => hnorm n f)
  exact ⟨bₗ.mkContinuous M hbn, LinearMap.mkContinuous_norm_le _ hM hbn, hb⟩

/-- Continuous functions of H preserve Cauchy convergence of transported
origin columns, and their strong limit still commutes with every
opposite magnetic translation. -/
theorem borel_cfc_strong_limit (α : ℝ) (t : Hoppings)
    (g : ℕ → C(spectrum ℝ (hamiltonian α t), ℝ)) (M : ℝ) (hM : 0 ≤ M)
    (hT : ∀ n, ‖cfcHom (hamiltonian_selfAdjoint α t) (g n)‖ ≤ M)
    (h0 : CauchySeq (fun n => cfcHom (hamiltonian_selfAdjoint α t) (g n) origin)) :
    ∃ B : PlaneOperator, ‖B‖ ≤ M ∧
      (∀ f : Plane, Tendsto (fun n => cfcHom (hamiltonian_selfAdjoint α t) (g n) f)
        atTop (𝓝 (B f))) ∧
      ∀ p : Site, Commute B (magneticHop (-α) (-p)) := by
  let T (n : ℕ) : PlaneOperator := cfcHom (hamiltonian_selfAdjoint α t) (g n)
  have hcomm (n : ℕ) (p : Site) : Commute (T n) (magneticHop (-α) (-p)) :=
    IsSelfAdjoint.commute_cfcHom (hamiltonian_selfAdjoint α t) (hamiltonian_selfAdjoint α t)
      (hamiltonian_opposite_commute α t (-p)) (g n)
  have htransport (n : ℕ) (p : Site) (f : Plane) :
      T n (magneticHop (-α) (-p) f) = magneticHop (-α) (-p) (T n f) :=
    congrArg (fun S : PlaneOperator => S f) (hcomm n p).eq
  obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete h0
  have hp (p : Site) : CauchySeq (fun n => T n (siteVector p)) := by
    rw [← opposite_hop_origin α p]
    apply Tendsto.cauchySeq (x := magneticHop (-α) (-p) z)
    have hz' : Tendsto (fun n => T n origin) atTop (𝓝 z) := hz
    simpa only [htransport, Function.comp_def] using
      ((magneticHop (-α) (-p)).continuous.tendsto z).comp hz'
  obtain ⟨B,hB,hlim⟩ := borel_strong_limit T M hM hT hp
  refine ⟨B,hB,hlim,fun p => ?_⟩
  change B*magneticHop (-α) (-p) = magneticHop (-α) (-p)*B
  apply ContinuousLinearMap.ext
  intro f
  change B (magneticHop (-α) (-p) f) = magneticHop (-α) (-p) (B f)
  exact tendsto_nhds_unique (hlim (magneticHop (-α) (-p) f)) (by
    simpa only [htransport, Function.comp_def] using
      ((magneticHop (-α) (-p)).continuous.tendsto (B f)).comp (hlim f))

end ExtendedHarper

