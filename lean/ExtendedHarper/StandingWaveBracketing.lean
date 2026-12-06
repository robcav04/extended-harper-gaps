import ExtendedHarper.StandingWaveExclusion
import ExtendedHarper.DiagonalSpectrum

/-! Combining the two sided spectral trials with the central resolvent
interval, to bracket the actual bounded gap. -/

noncomputable section

namespace ExtendedHarper

open Set

/-- Bracket the two actual gap endpoints from the exclusion interval
and spectral points near its outer ends. -/
theorem bracket_gap_of_trials {S : Set ℝ} (hS : IsCompact S)
    (u v b e zu zv : ℝ) (_hb : 0 ≤ b) (he₁ : u+b < e) (he₂ : e < v-b)
    (hu : zu ∈ S) (hv : zv ∈ S) (hu' : |u-zu| ≤ b) (hv' : |v-zv| ≤ b)
    (hgap : ∀ z ∈ Set.Ioo (u+b) (v-b), z ∉ S) :
    ∃ l r : ℝ, l ∈ S ∧ r ∈ S ∧ l < e ∧ e < r ∧
      (∀ z ∈ Set.Ioo l r, z ∉ S) ∧
      |l-u| ≤ b ∧ |r-v| ≤ b ∧ |(r-l)-(v-u)| ≤ 2*b := by
  have hu₁ := abs_le.mp hu'
  have hv₁ := abs_le.mp hv'
  have hz_u : zu < e := by linarith only [hu₁.1,he₁]
  have hz_v : e < zv := by linarith only [hv₁.2,he₂]
  have hlS : IsCompact (S ∩ Iic e) := hS.inter_right isClosed_Iic
  have hrS : IsCompact (S ∩ Ici e) := hS.inter_right isClosed_Ici
  obtain ⟨l,hl,hL⟩ := hlS.exists_isMaxOn ⟨zu,hu,hz_u.le⟩ continuous_id.continuousOn
  obtain ⟨r,hr,hR⟩ := hrS.exists_isMinOn ⟨zv,hv,hz_v.le⟩ continuous_id.continuousOn
  have hne : e ∉ S := hgap e ⟨he₁,he₂⟩
  have hle : l < e := lt_of_le_of_ne hl.2 (fun h => hne (h ▸ hl.1))
  have hre : e < r := lt_of_le_of_ne hr.2 (fun h => hne (h.symm ▸ hr.1))
  have hL₁ : zu ≤ l := hL ⟨hu,hz_u.le⟩
  have hR₁ : r ≤ zv := hR ⟨hv,hz_v.le⟩
  have hL₂ : l ≤ u+b := by
    by_contra! hh
    exact hgap l ⟨hh,hle.trans he₂⟩ hl.1
  have hR₂ : v-b ≤ r := by
    by_contra! hh
    exact hgap r ⟨he₁.trans hre,hh⟩ hr.1
  refine ⟨l,r,hl.1,hr.1,hle,hre,?_,abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩⟩
  · intro z hz hsz
    by_cases hz' : z ≤ e
    · exact (not_le_of_gt hz.1) (hL ⟨hsz,hz'⟩)
    · exact (not_le_of_gt hz.2) (hR ⟨hsz,le_of_not_ge hz'⟩)
  all_goals linarith only [hu₁.2,hv₁.1,hL₁,hR₁,hL₂,hR₂]

#print axioms bracket_gap_of_trials

theorem real_row_spectrum_eq_plane (α : ℝ) (hα : Irrational α) (t : Hoppings) :
    spectrum ℝ (diagonalJacobiOperator α t 0) = spectrum ℝ (hamiltonian α t) := by
  have hJ := diagonalJacobiOperator_selfAdjoint α t 0
  have hP := hamiltonian_selfAdjoint α t
  have hJ' := (IsSelfAdjoint.spectrumRestricts (A := RowOperator) hJ).algebraMap_image
  have hP' := (IsSelfAdjoint.spectrumRestricts (A := PlaneOperator) hP).algebraMap_image
  have he := diagonalJacobi_spectrum_eq_plane α hα t 0
  apply Set.image_injective.mpr (FaithfulSMul.algebraMap_injective ℝ ℂ)
  exact hJ'.trans (he.trans hP'.symm)

private theorem separation_abs_diff_le (x y : ℝ) : abs (|x| - |y|) ≤ |x-y| := by
  exact abs_abs_sub_abs_le_abs_sub x y

open Filter Topology Asymptotics

/-- Width and spectral endpoints along the manuscript's weak restoring
path, before identifying the integrated-density label. The midpoint
here is exactly the one in the resolved standing-wave equations. -/
theorem weak_restoring_gap_width (α : ℝ) (hα : Irrational α) (n m : ℤ)
    (hh : 0 < m.natAbs) (C D x y : ℝ) (hC : 0 < C)
    (hN₀ : 0 < (n : ℝ)+(m : ℝ)*α) (hN₁ : (n : ℝ)+(m : ℝ)*α < 1)
    (hA : (forwardAmplitudeAtEnergy (Real.pi*α) (1-n) m.natAbs C D x y
      (rowFreeEnergy (Real.pi*α) (1-n) m.natAbs C 0)).re ≠ 0) :
    let A := (forwardAmplitudeAtEnergy (Real.pi*α) (1-n) m.natAbs C D x y
      (rowFreeEnergy (Real.pi*α) (1-n) m.natAbs C 0)).re
    ∃ Ef Eg : ℝ → ℝ,
      Ef 0 = rowFreeEnergy (Real.pi*α) (1-n) m.natAbs C 0 ∧
      Eg 0 = rowFreeEnergy (Real.pi*α) (1-n) m.natAbs C 0 ∧
      AnalyticAt ℝ Ef 0 ∧ AnalyticAt ℝ Eg 0 ∧
      (∀ᶠ s in 𝓝 (0:ℝ), standingWaveEquation (Real.pi*α) (1-n) m.natAbs C D x y 1 (s,Ef s) = 0 ∧
        standingWaveEquation (Real.pi*α) (1-n) m.natAbs C D x y (-1) (s,Eg s) = 0) ∧
      ((fun s => (Ef s-Eg s)-2*A*s^m.natAbs) =O[𝓝 0] (fun s => s^(m.natAbs+2))) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ s in 𝓝 (0:ℝ), 0 < s →
      ∃ l r : ℝ, let S := spectrum ℝ (hamiltonian α (restoringHops C D x y s))
        let e := (Ef s+Eg s)/2
        l ∈ S ∧ r ∈ S ∧ l < e ∧ e < r ∧ (∀ z ∈ Ioo l r, z ∉ S) ∧
          |(r-l)-2*|A| *s^m.natAbs| ≤ B*s^(m.natAbs+2) := by
  dsimp only
  let h := m.natAbs
  let R : ℤ := 1-n
  let w := Real.pi*α
  let E₀ := rowFreeEnergy w R h C 0
  let A := (forwardAmplitudeAtEnergy w R h C D x y E₀).re
  have hA₀ : 0 < |A| := abs_pos.mpr hA
  obtain ⟨Ef,Eg,hf₀,hg₀,hfAn,hgAn,heq,hsplit⟩ :=
    standingWave_tuned_split α hα R h hh C D x y hC.ne'
  have hfEq := heq.mono (fun _ h => h.1)
  have hgEq := heq.mono (fun _ h => h.2)
  obtain ⟨Q,hQ,hEx⟩ := labelled_exclusion_between_tuned α hα n m hh C D x y hC hN₀ hN₁
    Ef Eg hf₀ hg₀ hfAn.continuousAt hgAn.continuousAt hfEq hgEq
  obtain ⟨F,hF,hfS⟩ := labelled_tuned_energy_near_spectrum α hα n m hh C D x y hC.ne'
    true hN₀ hN₁ Ef hf₀ hfAn.continuousAt hfEq
  obtain ⟨G,hG,hgS⟩ := labelled_tuned_energy_near_spectrum α hα n m hh C D x y hC.ne'
    false hN₀ hN₁ Eg hg₀ hgAn.continuousAt hgEq
  obtain ⟨L,hL,hS⟩ := isBigO_iff'.mp hsplit
  let H (s : ℝ) := |Ef s-Eg s|
  let U := 2*|A|+L
  let P := F+G+Q*(1+U)
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hP_F : F ≤ P := by dsimp [P]; linarith [mul_nonneg hQ.le (by positivity : 0 ≤ 1+U)]
  have hP_G : G ≤ P := by dsimp [P]; linarith [mul_nonneg hQ.le (by positivity : 0 ≤ 1+U)]
  have hP_Q : Q*(1+U) ≤ P := by dsimp [P]; linarith
  have hsmall : ∀ᶠ s : ℝ in 𝓝 0, (L+2*P)*|s|^2 < |A| := by
    have hcont : ContinuousAt (fun s : ℝ => (L+2*P)*|s|^2) 0 := by fun_prop
    exact hcont.eventually (p := fun z : ℝ => z < |A|)
      (Iio_mem_nhds (by simpa only [abs_zero,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] using hA₀))
  refine ⟨Ef,Eg,hf₀,hg₀,hfAn,hgAn,heq,hsplit,2*P+L,by positivity,?_⟩
  filter_upwards [hfS,hgS,hEx,hS,hsmall,abs_eventually_le_one] with s hsF hsG hsE hsf hs' hs₁
  intro hs
  let t := restoringHops C D x y s
  let Sf := spectrum ℝ (diagonalJacobiOperator α t 0)
  let u := min (Ef s) (Eg s)
  let v := max (Ef s) (Eg s)
  let b := P*s^(h+2)
  let e := (Ef s+Eg s)/2
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hvu : v-u = H s := by
    dsimp [v,u,H]
    rcases le_total (Ef s) (Eg s) with hh|hh
    · rw [min_eq_left hh,max_eq_right hh,abs_of_nonpos (sub_nonpos.mpr hh)]
      ring
    · rw [min_eq_right hh,max_eq_left hh,abs_of_nonneg (sub_nonneg.mpr hh)]
  have he : e = (u+v)/2 := by dsimp [e,u,v]; rw [min_add_max]
  have hH : |H s-2*|A| *s^h| ≤ L*s^(h+2) := by
    have ht := separation_abs_diff_le (Ef s-Eg s) (2*A*s^h)
    simp only [abs_mul,abs_pow,abs_of_pos hs,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at ht
    simp only [Real.norm_eq_abs,abs_pow,abs_of_pos hs] at hsf
    exact ht.trans hsf
  have hup : H s ≤ U*s^h := by
    have hH' := (abs_le.mp hH).2
    have ht : s^(h+2) ≤ s^h := by
      simpa only [abs_of_pos hs] using abs_pow_order hs₁ (by omega : h ≤ h+2)
    have hLt := mul_le_mul_of_nonneg_left ht hL.le
    dsimp [U]
    rw [add_mul]
    linarith only [hH',hLt]
  have hlo : 2*b < H s := by
    simp only [abs_of_pos hs] at hs'
    have ht := mul_lt_mul_of_pos_right hs' (pow_pos hs h)
    have hH' := (abs_le.mp hH).1
    rw [show s^(h+2) = s^2*s^h by rw [pow_add]; ring] at hH'
    dsimp [b]
    rw [show s^(h+2) = s^2*s^h by rw [pow_add]; ring]
    linarith only [ht,hH',mul_pos hA₀ (pow_pos hs h)]
  have hE₁ : u+b < e := by rw [he]; linarith only [hvu,hlo]
  have hE₂ : e < v-b := by rw [he]; linarith only [hvu,hlo]
  have hgap (z : ℝ) (hz : z ∈ Ioo (u+b) (v-b)) : z ∉ Sf := by
    have h₁ : u < z := lt_of_le_of_lt (by linarith only [hb] : u ≤ u+b) hz.1
    have h₂ : z < v := hz.2.trans_le (by linarith only [hb])
    have hu : b < min |z-Ef s| |z-Eg s| := by
      rcases le_total (Ef s) (Eg s) with hh|hh
      · rw [show u = Ef s from min_eq_left hh,show v = Eg s from max_eq_right hh] at hz
        rw [show u = Ef s from min_eq_left hh] at h₁
        rw [show v = Eg s from max_eq_right hh] at h₂
        rw [abs_of_pos (sub_pos.mpr h₁),abs_of_neg (sub_neg.mpr h₂),lt_min_iff]
        exact ⟨by linarith only [hz.1], by linarith only [hz.2]⟩
      · rw [show u = Eg s from min_eq_right hh,show v = Ef s from max_eq_left hh] at hz
        rw [show u = Eg s from min_eq_right hh] at h₁
        rw [show v = Ef s from max_eq_left hh] at h₂
        rw [abs_of_pos (sub_pos.mpr h₁),abs_of_neg (sub_neg.mpr h₂),lt_min_iff]
        exact ⟨by linarith only [hz.2], by linarith only [hz.1]⟩
    apply hsE z h₁ h₂
    simp only [abs_of_pos hs]
    change Q*(s^(h+2)+s^2*H s) < _
    apply lt_of_le_of_lt _ hu
    calc
      _ ≤ Q*(s^(h+2)+s^2*(U*s^h)) := mul_le_mul_of_nonneg_left
        (add_le_add_right (mul_le_mul_of_nonneg_left hup (sq_nonneg s)) _) hQ.le
      _ = Q*(1+U)*s^(h+2) := by rw [pow_add]; ring
      _ ≤ b := mul_le_mul_of_nonneg_right hP_Q (by positivity)
  obtain ⟨zf,hzf,hzf'⟩ := hsF
  obtain ⟨zg,hzg,hzg'⟩ := hsG
  have hzf'' : |Ef s-zf| ≤ b := hzf'.trans
    (by simpa only [abs_of_pos hs] using mul_le_mul_of_nonneg_right hP_F (pow_nonneg hs.le (h+2)))
  have hzg'' : |Eg s-zg| ≤ b := hzg'.trans
    (by simpa only [abs_of_pos hs] using mul_le_mul_of_nonneg_right hP_G (pow_nonneg hs.le (h+2)))
  have hScomp : IsCompact Sf := ContinuousFunctionalCalculus.isCompact_spectrum _
  have hBr : ∃ l r : ℝ, l ∈ Sf ∧ r ∈ Sf ∧ l < e ∧ e < r ∧
      (∀ z ∈ Ioo l r, z ∉ Sf) ∧ |l-u| ≤ b ∧ |r-v| ≤ b ∧ |(r-l)-(v-u)| ≤ 2*b := by
    rcases le_total (Ef s) (Eg s) with hh|hh
    · exact bracket_gap_of_trials hScomp u v b e zf zg hb hE₁ hE₂ hzf hzg
        (by simpa only [u,min_eq_left hh] using hzf'') (by simpa only [v,max_eq_right hh] using hzg'') hgap
    · exact bracket_gap_of_trials hScomp u v b e zg zf hb hE₁ hE₂ hzg hzf
        (by simpa only [u,min_eq_right hh] using hzg'') (by simpa only [v,max_eq_left hh] using hzf'') hgap
  obtain ⟨l,r,hl,hr,hle,hre,hab,_,_,hwidth⟩ := hBr
  have hplane : Sf = spectrum ℝ (hamiltonian α t) := real_row_spectrum_eq_plane α hα t
  refine ⟨l,r,hplane ▸ hl,hplane ▸ hr,hle,hre,fun z hz => hplane ▸ hab z hz,?_⟩
  rw [hvu] at hwidth
  have ht := abs_add_le ((r-l)-H s) (H s-2*|A| *s^h)
  rw [show (r-l)-H s+(H s-2*|A| *s^h) = (r-l)-2*|A| *s^h by ring] at ht
  exact (ht.trans (add_le_add hwidth hH)).trans_eq (by dsimp [b]; ring)

#print axioms weak_restoring_gap_width

end ExtendedHarper
