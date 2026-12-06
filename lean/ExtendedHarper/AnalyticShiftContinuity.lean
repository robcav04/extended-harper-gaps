import ExtendedHarper.AnalyticPeriodicConvexGrowth
import ExtendedHarper.AnalyticNonsingularContinuity

/-! Localizing nonsingular analytic joint continuity to any horizontal
line at which the reference cocycle is nonsingular. The analytic family
can be singular elsewhere in the original strip. -/

noncomputable section
namespace ExtendedHarper
open MeasureTheory Filter Topology Set Complex
open scoped Matrix Matrix.Norms.L2Operator
local notation "𝕋" => AddCircle PhasePeriod
set_option maxHeartbeats 1800000

private theorem shiftStrip_open (l r : ℝ) : IsOpen (analyticDetStrip l r) :=
  (isOpen_lt continuous_const Complex.continuous_im).inter
    (isOpen_lt Complex.continuous_im continuous_const)

private theorem analyticShift_eval_continuousAt {P : Type*} [TopologicalSpace P]
    {F : P → ℂ → TransferMatrix} {l r : ℝ}
    (hC : ContinuousOn (Function.uncurry F) (univ ×ˢ analyticDetStrip l r))
    (q : P) (z : ℂ) (hz : z ∈ analyticDetStrip l r) :
    ContinuousAt (Function.uncurry F) (q,z) :=
  (hC (q,z) ⟨mem_univ _,hz⟩).continuousAt
    ((isOpen_univ.prod (shiftStrip_open l r)).mem_nhds ⟨mem_univ _,hz⟩)

private theorem analyticShift_eval_eq_representative {l r : ℝ}
    (A : ℂ → TransferMatrix)
    (hper : ∀ z ∈ analyticDetStrip l r, A (z+(PhasePeriod : ℂ)) = A z)
    (z : ℂ) (hz : z ∈ analyticDetStrip l r) :
    ∃ w : ℂ, w.re ∈ Icc 0 PhasePeriod ∧ w.im = z.im ∧ A w = A z := by
  let : Fact (0 < PhasePeriod) := phasePeriod_pos
  let t : Ioc (0 : ℝ) (0+PhasePeriod) := AddCircle.equivIoc PhasePeriod 0 (z.re : 𝕋)
  let w : ℂ := ((t : ℝ) : ℂ)+(z.im : ℂ)*Complex.I
  have ht : (t : ℝ) ∈ Ioc (0 : ℝ) PhasePeriod := by simpa only [zero_add] using t.property
  refine ⟨w,?_ ,?_ ,?_⟩
  · simpa [w,Complex.mul_re] using ⟨ht.1.le,ht.2⟩
  · simp [w,Complex.mul_im]
  · have hzi : z.im ∈ Ioo l r := hz
    let B := analyticShiftCircleTransfer A z.im hzi hper
    have he := congrArg B (AddCircle.coe_equivIoc (p := PhasePeriod) (a := 0)
      (y := (z.re : 𝕋)))
    have hz' : (z.re : ℂ)+(z.im : ℂ)*Complex.I = z := by apply Complex.ext <;> simp
    simpa only [B,analyticShiftCircleTransfer_repr,w,t,hz'] using he

private theorem analyticShiftCircleTransfer_continuous_uncurry {P : Type*} [TopologicalSpace P]
    {l r γ : ℝ} {F : P → ℂ → TransferMatrix}
    (hC : ContinuousOn (Function.uncurry F) (univ ×ˢ analyticDetStrip l r))
    (hper : ∀ q z, z ∈ analyticDetStrip l r → F q (z+(PhasePeriod : ℂ)) = F q z)
    (hγ : γ ∈ Ioo l r) :
    Continuous (Function.uncurry (fun q => analyticShiftCircleTransfer (F q) γ hγ (hper q))) := by
  have hquot : IsOpenQuotientMap ((↑) : ℝ → 𝕋) :=
    ⟨QuotientAddGroup.mk_surjective, AddCircle.continuous_mk' PhasePeriod,
      QuotientAddGroup.isOpenMap_coe⟩
  apply ((IsOpenQuotientMap.id.prodMap hquot).isQuotientMap.continuous_iff).mpr
  have hmap : Continuous (fun w : P × ℝ => (w.1,(w.2 : ℂ)+(γ : ℂ)*Complex.I)) :=
    continuous_fst.prodMk ((Complex.continuous_ofReal.comp continuous_snd).add continuous_const)
  have hcont : Continuous (fun w : P × ℝ => F w.1 ((w.2 : ℂ)+(γ : ℂ)*Complex.I)) :=
    hC.comp_continuous hmap (fun w => ⟨mem_univ _,by
      simpa [analyticDetStrip,Complex.mul_im] using hγ⟩)
  simpa only [Function.comp_def,Function.uncurry,Prod.map, id_eq,
    analyticShiftCircleTransfer_repr] using hcont

/-- Joint continuity at a nonsingular horizontal line in an analytic
family, including rational frequencies arbitrarily near the irrational
reference frequency. Determinants may vanish away from that line. -/
theorem analyticShiftLyapunov_continuousAt_nonsingular {P : Type*} [TopologicalSpace P]
    {l r γ : ℝ} (F : P → ℂ → TransferMatrix) (freq : P → ℝ) (p : P)
    (hirr : Irrational (freq p))
    (hC : ContinuousOn (Function.uncurry F) (univ ×ˢ analyticDetStrip l r))
    (hf : Continuous freq)
    (hF : ∀ q, AnalyticOnNhd ℂ (F q) (analyticDetStrip l r))
    (hper : ∀ q z, z ∈ analyticDetStrip l r → F q (z+(PhasePeriod : ℂ)) = F q z)
    (hγ : γ ∈ Ioo l r)
    (hzero : ∀ t : ℝ, (F p ((t : ℂ)+(γ : ℂ)*Complex.I)).det ≠ 0) :
    ContinuousAt (fun q => analyticShiftLyapunov (F q) (PhasePeriod*freq q) γ (hper q)) p := by
  let : Fact (0 < PhasePeriod) := phasePeriod_pos
  have hdet : AnalyticOnNhd ℂ (fun z => (F p z).det) (analyticDetStrip l r) :=
    analyticTransfer_det (hF p)
  have hdetP (z : ℂ) (hz : z ∈ analyticDetStrip l r) :
      (F p (z+(PhasePeriod : ℂ))).det = (F p z).det := by rw [hper _ _ hz]
  have hwitness :
      ∃ z ∈ analyticDetStrip l r, (F p z).det ≠ 0 :=
    ⟨(0 : ℝ)+(γ : ℂ)*Complex.I,by simpa [analyticDetStrip,Complex.mul_im] using hγ,
      hzero 0⟩
  obtain ⟨δ,hδ,hn⟩ := analyticDet_ne_zero_punctured_strip hdet hwitness hγ hdetP
  let d := min δ (min (γ-l) (r-γ)) / 4
  have hdl : 0 < γ-l := sub_pos.mpr hγ.1
  have hdr : 0 < r-γ := sub_pos.mpr hγ.2
  have hd : 0 < d := div_pos (lt_min hδ (lt_min hdl hdr)) (by norm_num)
  have hdδ : 3*d < δ := by
    dsimp [d]
    linarith [min_le_left δ (min (γ-l) (r-γ))]
  have hstripL : l < γ-3*d := by
    dsimp [d]
    linarith [(min_le_right δ (min (γ-l) (r-γ))).trans (min_le_left (γ-l) (r-γ))]
  have hstripR : γ+3*d < r := by
    dsimp [d]
    linarith [(min_le_right δ (min (γ-l) (r-γ))).trans (min_le_right (γ-l) (r-γ))]
  let K := Icc (0 : ℝ) PhasePeriod ×ℂ Icc (γ-3*d) (γ+3*d)
  have hK : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hKsub : K ⊆ analyticDetStrip l r := by
    intro z hz
    have ⟨_, h₁, h₂⟩ := Complex.mem_reProdIm.mp hz
    exact ⟨hstripL.trans_le h₁,h₂.trans_lt hstripR⟩
  have hKne : K.Nonempty := by
    refine ⟨(γ : ℂ)*Complex.I,?_⟩
    rw [Complex.mem_reProdIm]
    simp [Complex.mul_re,Complex.mul_im,phasePeriod_pos.out.le, hd.le]
  have hdetK (z : ℂ) (hz : z ∈ K) : (F p z).det ≠ 0 := by
    have hi := (Complex.mem_reProdIm.mp hz).2
    have hδ' : |z.im-γ| < δ := (abs_le.mpr ⟨by linarith [hi.1],by linarith [hi.2]⟩).trans_lt hdδ
    by_cases he : z.im = γ
    · have hz' : (z.re : ℂ)+(γ : ℂ)*Complex.I = z := by
        apply Complex.ext
        · simp
        · simpa using he.symm
      simpa only [hz'] using hzero z.re
    · exact hn z (abs_pos.mpr (sub_ne_zero.mpr he)) hδ'
  have hCp : ContinuousOn (F p) K :=
    hC.comp (continuous_const.prodMk continuous_id).continuousOn (fun z hz => ⟨mem_univ _,hKsub hz⟩)
  have hDp : ContinuousOn (fun z => ‖(F p z).det‖) K :=
    ((hdet.continuousOn).mono hKsub).norm
  obtain ⟨m,hm,hmmin⟩ := hK.exists_isMinOn hKne hDp
  obtain ⟨M,hM,hMmax⟩ := hK.exists_isMaxOn hKne hCp.norm
  let s := ‖(F p m).det‖ / 2
  let V := ‖F p M‖+1
  have hs : 0 < s := div_pos (norm_pos_iff.mpr (hdetK m hm)) (by norm_num)
  have hV : 1 ≤ V := by dsimp [V]; linarith [norm_nonneg (F p M)]
  have hVp : ∀ z ∈ K, ‖F p z‖ < V := by
    intro z hz
    exact (show ‖F p z‖ ≤ ‖F p M‖ from hMmax hz).trans_lt (by dsimp [V]; linarith)
  have hsp : ∀ z ∈ K, s < ‖(F p z).det‖ := by
    intro z hz
    apply lt_of_lt_of_le _ (show ‖(F p m).det‖ ≤ ‖(F p z).det‖ from hmmin hz)
    dsimp [s]
    linarith [norm_pos_iff.mpr (hdetK m hm)]
  have hlocal : ∀ᶠ q in 𝓝 p, ∀ z ∈ K, ‖F q z‖ < V ∧ s < ‖(F q z).det‖ := by
    apply hK.eventually_forall_of_forall_eventually
    intro z hz
    have hqz := analyticShift_eval_continuousAt hC p z (hKsub hz)
    have hdz (i j : Fin 2) : ContinuousAt (fun w : P × ℂ => F w.1 w.2 i j) (p,z) :=
      (continuous_apply j).continuousAt.comp ((continuous_apply i).continuousAt.comp hqz)
    have he : ContinuousAt (fun w : P × ℂ => ‖(F w.1 w.2).det‖) (p,z) := by
      simp only [Matrix.det_fin_two]
      exact (((hdz 0 0).mul (hdz 1 1)).sub ((hdz 0 1).mul (hdz 1 0))).norm
    exact (hqz.norm.eventually_lt continuousAt_const (hVp z hz)).and
      (continuousAt_const.eventually_lt he (hsp z hz))
  let N := {q : P | ∀ z ∈ K, ‖F q z‖ < V ∧ s < ‖(F q z).det‖}
  have hN : N ∈ 𝓝 p := hlocal
  let pN : N := ⟨p,mem_of_mem_nhds hN⟩
  let U := max V s⁻¹
  have hU : 1 ≤ U := hV.trans (le_max_left _ _)
  have hUs : U⁻¹ ≤ s := by
    simpa using inv_anti₀ (inv_pos.mpr hs) (le_max_right V s⁻¹)
  let band := {z : ℂ | z.im ∈ Ioo (-3*d) (3*d)}
  have hband : IsOpen band :=
    isOpen_Ioo.preimage Complex.continuous_im
  let translate (z : ℂ) := z+(γ : ℂ)*Complex.I
  have htranslate (z : ℂ) : (translate z).im = z.im+γ := by simp [translate,Complex.mul_im]
  have hbandSub (z : ℂ) (hz : z ∈ band) : translate z ∈ analyticDetStrip l r := by
    obtain ⟨h₁,h₂⟩ := hz
    change l < (translate z).im ∧ (translate z).im < r
    rw [htranslate]
    constructor <;> linarith
  have hbound (q : N) (z : ℂ) (hz : z ∈ band) :
      ‖F q (translate z)‖ ≤ U ∧ U⁻¹ ≤ ‖(F q (translate z)).det‖ := by
    obtain ⟨w,hwr,hwi,hwe⟩ := analyticShift_eval_eq_representative (F q) (hper q)
      (translate z) (hbandSub z hz)
    have hw : w ∈ K := by
      rw [Complex.mem_reProdIm,hwi,htranslate]
      obtain ⟨h₁,h₂⟩ := hz
      exact ⟨hwr,by constructor <;> linarith⟩
    obtain ⟨hh₁,hh₂⟩ := q.property w hw
    exact ⟨hwe ▸ (hh₁.le.trans (le_max_left _ _)),hwe ▸ (hUs.trans hh₂.le)⟩
  let B (q : N) := analyticShiftCircleTransfer (F q) γ hγ (hper q)
  have hB : Continuous (Function.uncurry B) :=
    (analyticShiftCircleTransfer_continuous_uncurry hC hper hγ).comp
      (continuous_subtype_val.comp continuous_fst |>.prodMk continuous_snd)
  let G (q : N) (z : ℂ) : TransferMatrix := if z ∈ band then F q (translate z) else 0
  have hGe (q : N) (z : ℂ) (hz : z ∈ band) : G q z = F q (translate z) := ite_eq_left hz
  have hR (q : N) (t : ℝ) : B q (t : 𝕋) = G q t := by
    have ht : (t : ℂ) ∈ band := by
      change (t : ℂ).im ∈ Ioo (-3*d) (3*d)
      simp only [Complex.ofReal_im,mem_Ioo]; constructor <;> linarith
    rw [hGe q _ ht]
    exact analyticShiftCircleTransfer_repr (F q) γ hγ (hper q) t
  have hG (q : N) : AnalyticOnNhd ℂ (G q) band := by
    intro z hz
    have hin : AnalyticAt ℂ translate z := analyticAt_id.add analyticAt_const
    exact ((hF q _ (hbandSub z hz)).comp (f := translate) hin).congr
      ((hband.eventually_mem hz).mono (fun w hw => (hGe q w hw).symm))
  have hGP (q : N) : Function.Periodic (G q) (PhasePeriod : ℂ) := by
    intro z
    have hi : z+(PhasePeriod : ℂ) ∈ band ↔ z ∈ band := by simp [band]
    by_cases hz : z ∈ band
    · simp only [G,ite_eq_left (hi.mpr hz),ite_eq_left hz]
      rw [show translate (z+(PhasePeriod : ℂ)) = translate z+(PhasePeriod : ℂ)
          by dsimp [translate]; abel,hper _ _ (hbandSub z hz)]
    · simp only [G,ite_eq_right (fun hz' => hz (hi.mp hz')),ite_eq_right hz]
  have hBd (q : N) (φ : 𝕋) : (B q φ).det ≠ 0 := by
    obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective φ
    have ht : (t : ℂ) ∈ band := by
      change (t : ℂ).im ∈ Ioo (-3*d) (3*d)
      simp only [Complex.ofReal_im,mem_Ioo]; constructor <;> linarith
    rw [hR, hGe q _ ht]
    exact norm_pos_iff.mp ((inv_pos.mpr (lt_of_lt_of_le zero_lt_one hU)).trans_le (hbound q _ ht).2)
  have hC' := analytic_nonsingular_continuousAt G B (fun q : N => freq q)
    (Q := univ) (p := pN) univ_mem hirr hd hU hB (hf.comp continuous_subtype_val) hBd
    (fun q _ => hG q) (fun q _ => hGP q)
    (fun q _ z hz => by rw [hGe q z hz]; exact hbound q z hz)
    (fun q _ t => hR q t)
  let L (q : P) := analyticShiftLyapunov (F q) (PhasePeriod*freq q) γ (hper q)
  apply ContinuousWithinAt.continuousAt (s := N) _ hN
  apply (continuousWithinAt_iff_continuousAt_domRestrict L pN.property).mpr
  have hLe (q : N) : L q = cocycleLyapunov (B q) (longitudinalRotation (freq q) 1) := by
    simp only [L,analyticShiftLyapunov,dite_eq_left hγ,B,cocycleLyapunov,
      longitudinalRotation,Int.cast_one,mul_one,PhasePeriod]
  rw [show N.domRestrict L = _ from funext hLe]
  exact hC'

#print axioms analyticShiftLyapunov_continuousAt_nonsingular
end ExtendedHarper
