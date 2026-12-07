import ExtendedHarper.WeakGapCentreSign
import ExtendedHarper.WeakGapPlaneInterior
import ExtendedHarper.WeakGapMidpoint
import ExtendedHarper.WeakRowHolomorphic
import ExtendedHarper.MainTheorem

/-! Propositions A.1 and A.2 and Corollary A.3 with one centring solution of (3.5). -/

noncomputable section

namespace ExtendedHarper
open Set Filter Topology

/-- The weak-gap appendix uses the same tuned energy and real momentum offset
for the edges, row response, vacancy, plane response, and midpoint. -/
theorem weakGap_appendix
    (α : ℝ) (hα : Irrational α) (n m : ℤ)
    (C D x y : ℝ) (hC : 0 < C) (hD : |D| ≤ C) (hx : |x| ≤ C+D) (hy : |y| ≤ C+D)
    (hN₀ : 0 < (n : ℝ)+(m : ℝ)*α) (hN₁ : (n : ℝ)+(m : ℝ)*α < 1)
    (hA : leadingAmplitude α n m C D x y ≠ 0) :
    ∃ u v : ℂ, u+v = (x : ℂ) ∧ u*v = ((C*D : ℝ) : ℂ) ∧
    ∃ e t : ℝ → ℝ,
      AnalyticAt ℝ e 0 ∧
      e 0 = rowFreeEnergy (Real.pi*α) (1-n) m.natAbs C 0 ∧
      t 0 = 0 ∧ AnalyticAt ℝ t 0 ∧
      (∀ᶠ s in 𝓝 0,
        let B := effectivePair α C y s (t s) (1-n) m.natAbs u v (e s)
        B 0 0 = (e s : ℂ) ∧ B 1 1 = (e s : ℂ)) ∧
      (∀ e' t', centreGraph α C y (1-n) m.natAbs u v e' t' →
        ∀ᶠ s in 𝓝 0, e s = e' s ∧ t s = t' s) ∧
      (∃ M ≥ 0, ∀ᶠ s in 𝓝 (0 : ℝ),
        |e s-rowFreeEnergy (Real.pi*α) (1-n) m.natAbs C 0| ≤ M*|s|^2 ∧ |t s| ≤ M*|s|^2) ∧
      (∃ K ≥ 0, WeakEdgesAt α C D x y n m e K) ∧
      WeakResponseAt α C D x y n m e ∧
      WeakVacancyAt α C D x y n m e ∧
      WeakPlaneInteriorAt α C D x y n m e ∧
      (∀ δ ∈ Ioo (0 : ℝ) 1, ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ φ : ℝ,
        let A := leadingAmplitude α n m C D x y
        let v := responseVelocity α C n m
        let μ := |A| * s^m.natAbs
        let J := diagonalJacobiOperator α (restoringHops C D x y s) (φ : AddCircle PhasePeriod)
        AnalyticOnNhd ℂ
          (fun X : ℂ => resolvent J ((e s : ℂ)+(μ : ℂ)*X) rowOrigin 0 -
            (-(X+((A/|A| : ℝ) : ℂ)*(Real.cos ((m.natAbs : ℝ)*φ) : ℂ)) /
              ((v : ℂ)*responseBranch X)))
          {X : ℂ | |X.re| < 1-δ ∧ |X.im| < 1/4}) ∧
      (∃ K ≥ 0, ∀ᶠ s in 𝓝[>] (0 : ℝ),
        let T := restoringHops C D x y s
        let H := hamiltonian α T
        let N := (n : ℝ)+(m : ℝ)*α
        let l := leftEdge H N
        let r := rightEdge H N
        let mid := (l+r)/2
        let A := leadingAmplitude α n m C D x y
        let vel := responseVelocity α C n m
        mid ∈ Ioo l r ∧
          ‖restoringMidpointGreen α T mid+(((A/|A|)/vel : ℝ) : ℂ)‖ ≤ K*s) := by
  have hh : 0 < m.natAbs := by
    apply Int.natAbs_pos.mpr
    intro hm
    simp only [hm,Int.cast_zero,zero_mul,add_zero] at hN₀ hN₁
    have hn₀ : 0 < n := by exact_mod_cast hN₀
    have hn₁ : n < 1 := by exact_mod_cast hN₁
    omega
  obtain ⟨u,v,huv,hp⟩ := Reflection.exists_reflection_roots x (C*D)
  obtain ⟨e,t,hGraph,hUnique,hQuad,_⟩ :=
    weakGap_openingAndCentralSign α hα n m C D x y hC hD hx u v huv hp hN₀ hN₁
  obtain ⟨he,ht,heA,htA,htuned⟩ := hGraph
  obtain ⟨K₀,hK₀,hgap⟩ := weakGap_edges α hα n m hh C D x y hC hD hx
    u v huv hp hN₀ hN₁ hA e t he ht heA htA htuned
  have hresponse := weakGap_response α hα n m hh C D x y hC hD hx hN₀ hN₁ hA
    u v huv hp e t he ht heA htA htuned
  exact ⟨u,v,huv,hp,e,t,heA,he,ht,htA,htuned,hUnique,hQuad,⟨K₀,hK₀,hgap⟩,hresponse,
    weakGap_vacancy uniformDiagonalResponse_checked
      uniformRealLyapunovResponse α hα n m hh C D x y hC hD hx hy hN₀ hN₁ hA
      u v huv hp e t he ht heA htA htuned K₀ hgap,
    weakGap_plane_interior α hα n m hh C D x y hC hA e ⟨K₀,hK₀,hgap⟩ hresponse,
    weakRow_error_holomorphic α C D x y n m e
      (responseVelocity_pos α C hα hC n m hh) hresponse,
    weakGap_midpoint_response α hα n m hh C D x y hC hD hx u v huv hp
      hN₀ hN₁ hA e t he ht heA htA htuned⟩

end ExtendedHarper
