import ExtendedHarper.AnalyticShiftContinuity
import ExtendedHarper.ConvexShiftDerivativeBridge

/-! The Jitomirskaya–Marx extension from nonsingular complexified shifts
to a real circle with isolated determinant zeros, using (2.40). The
statement is joint in frequency and in an arbitrary analytic common-strip
family, without restricting the perturbation to the Harper family. -/

noncomputable section
namespace ExtendedHarper
open Filter Topology Set
open scoped Matrix Matrix.Norms.L2Operator
set_option maxHeartbeats 1200000

/-- JM Theorem 2.19 on every fixed strip: the determinant of the
reference cocycle need not be nonzero on the real circle, but it must
not vanish identically. No restriction is imposed on nearby frequencies. -/
theorem jm_theorem_2_19_fixedStrip {P : Type*} [TopologicalSpace P]
    {l r : ℝ} (hl : l < 0) (hr : 0 < r)
    (F : P → ℂ → TransferMatrix) (freq : P → ℝ) {p : P}
    (hcont : ContinuousOn (Function.uncurry F) (univ ×ˢ analyticDetStrip l r))
    (hf : Continuous freq) (hirr : Irrational (freq p))
    (hF : ∀ q, AnalyticOnNhd ℂ (F q) (analyticDetStrip l r))
    (hper : ∀ q z, z ∈ analyticDetStrip l r → F q (z+(PhasePeriod : ℂ)) = F q z)
    (hnon : ∃ z ∈ analyticDetStrip l r, (F p z).det ≠ 0) :
    ContinuousAt (fun q => analyticShiftLyapunov (F q)
      (PhasePeriod * freq q) 0 (hper q)) p := by
  have hb : (0 : ℝ) ∈ Ioo l r := ⟨hl,hr⟩
  obtain ⟨z,hz,hnz⟩ := hnon
  have hdetA : AnalyticOnNhd ℂ (fun w => (F p w).det) (analyticDetStrip l r) :=
    analyticTransfer_det (hF p)
  have hpdet (w : ℂ) (hw : w ∈ analyticDetStrip l r) :
      (F p (w+(PhasePeriod : ℂ))).det = (F p w).det := by rw [hper p w hw]
  obtain ⟨δ,hδ,hpunct⟩ := analyticDet_ne_zero_punctured_strip hdetA ⟨z,hz,hnz⟩ hb hpdet
  let R := min δ (min (-l) r) / 2
  have hR₁ : 0 < min δ (min (-l) r) := lt_min hδ (lt_min (by linarith) hr)
  have hR : 0 < R := by dsimp [R]; positivity
  have hRδ : R < δ := (half_lt_self hR₁).trans_le (min_le_left _ _)
  have hRl : R < -l := (half_lt_self hR₁).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hRr : R < r := (half_lt_self hR₁).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hS : Icc (-R) R ⊆ Ioo l r := fun _ h =>
    ⟨by linarith only [hRl,h.1],h.2.trans_lt hRr⟩
  have hopen : IsOpen (univ ×ˢ analyticDetStrip l r : Set (P × ℂ)) :=
    isOpen_univ.prod ((isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const))
  have hzmap : Continuous (fun q : P => (q,z)) := continuous_id.prodMk continuous_const
  have hzcont : ContinuousAt (fun q => F q z) p :=
    (hcont.continuousAt (hopen.mem_nhds (show (p,z) ∈ univ ×ˢ analyticDetStrip l r
      from ⟨mem_univ _,hz⟩))).comp (f := fun q : P => (q,z)) (hzmap.continuousAt (x := p))
  have hzd : ContinuousAt (fun q => (F q z).det) p := by
    have h (i j : Fin 2) : ContinuousAt (fun q => F q z i j) p :=
      (continuous_apply j).continuousAt.comp ((continuous_apply i).continuousAt.comp hzcont)
    simp only [Matrix.det_fin_two]
    exact ((h 0 0).mul (h 1 1)).sub ((h 0 1).mul (h 1 0))
  have hn : ∀ᶠ q in 𝓝 p, ∃ w ∈ analyticDetStrip l r, (F q w).det ≠ 0 := by
    have hd := hzd.eventually (isOpen_ne.mem_nhds hnz)
    exact hd.mono (fun q hq => ⟨z,hz,hq⟩)
  let L (q : P) (ε : ℝ) := analyticShiftLyapunov (F q) (PhasePeriod * freq q) ε (hper q)
  have hconv (q : P) (hq : ∃ w ∈ analyticDetStrip l r, (F q w).det ≠ 0) :
      ConvexOn ℝ (Icc (-R) R) (L q) :=
    (analyticShiftLyapunov_convex (hF q) hq (PhasePeriod * freq q) (hper q)).subset hS (convex_Icc _ _)
  have hc (ε : ℝ) (hε : ε ∈ Icc (-R) R) (hε₀ : ε ≠ 0) :
      Tendsto (fun q => L q ε) (𝓝 p) (𝓝 (L p ε)) := by
    apply (analyticShiftLyapunov_continuousAt_nonsingular F freq p hirr hcont hf hF hper
      (hS hε) ?_).tendsto
    intro t
    apply hpunct
    · simpa [Complex.mul_im] using abs_pos.mpr hε₀
    · simpa [Complex.mul_im] using ((abs_le.mpr hε).trans_lt hRδ)
  exact jm_tendsto_at_zero_of_convex_nonzeroShift_limits hR
    (F := L) (f := L p) (hn.mono hconv) (hconv p ⟨z,hz,hnz⟩) hc

#print axioms jm_theorem_2_19_fixedStrip
end ExtendedHarper
