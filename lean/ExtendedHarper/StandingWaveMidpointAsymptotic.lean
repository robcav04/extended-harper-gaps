import ExtendedHarper.StandingWaveMidpoint
import ExtendedHarper.FreeChainMomentum

/-! Specialization of the signed midpoint measurement to the
manuscript's small-s scales. -/

noncomputable section

namespace ExtendedHarper

open Filter Topology Asymptotics

/-- Version of the midpoint statement for the same analytic roots
used in the width and filling proof. -/
theorem labelled_midpoint_signed_asymptotic (α : ℝ) (hα : Irrational α) (n m : ℤ)
    (hh : 0 < m.natAbs) (C D x y : ℝ) (hC : 0 < C)
    (hN₀ : 0 < (n : ℝ)+(m : ℝ)*α) (hN₁ : (n : ℝ)+(m : ℝ)*α < 1)
    (Ef Eg : ℝ → ℝ)
    (hf₀ : Ef 0 = rowFreeEnergy (Real.pi*α) (1-n) m.natAbs C 0)
    (hg₀ : Eg 0 = rowFreeEnergy (Real.pi*α) (1-n) m.natAbs C 0)
    (hf : ContinuousAt Ef 0) (hg : ContinuousAt Eg 0)
    (hfEq : ∀ᶠ s in 𝓝 (0:ℝ), standingWaveEquation (Real.pi*α) (1-n) m.natAbs C D x y 1 (s,Ef s) = 0)
    (hgEq : ∀ᶠ s in 𝓝 (0:ℝ), standingWaveEquation (Real.pi*α) (1-n) m.natAbs C D x y (-1) (s,Eg s) = 0)
    (A : ℝ) (hA : A ≠ 0) (hsep : (fun s => (Ef s-Eg s)-2*A*s^m.natAbs) =O[𝓝 0]
        (fun s => s^(m.natAbs+2))) :
    let v := carrierVelocity C (labelledPositiveMomentum α n m)
    ∃ P : ℝ, 0 ≤ P ∧ ∀ᶠ s in 𝓝 (0:ℝ), 0 < s →
      ‖Ring.inverse (rowEnergyOperator α (restoringHops C D x y s) ((Ef s+Eg s)/2))
        (lp.single 2 0 1) 0 + ((standingWaveSeparation A 0/v : ℝ) : ℂ)‖ ≤ P*s := by
  dsimp only
  let h := m.natAbs
  let k := labelledPositiveMomentum α n m
  let v := carrierVelocity C k
  let w := Real.pi*α
  let f (s : ℝ) (j : ℤ) := labelledTrialScale true m *
    guardedStandingWave w (1-n) h C D x y (Ef s) s (trialWavePair true) j
  let g (s : ℝ) (j : ℤ) := labelledTrialScale false m *
    guardedStandingWave w (1-n) h C D x y (Eg s) s (trialWavePair false) j
  let H (s : ℝ) := |Ef s-Eg s|
  have hvk := labelledPositiveMomentum_mem α n m hN₀ hN₁
  have hv : 0 < v := carrierVelocity_pos C k hC hvk.1 hvk.2
  have hA₀ : 0 < |A| := abs_pos.mpr hA
  obtain ⟨_,Kf,Lf,hKf,hLf,hF⟩ := labelled_standing_wave_trial α hα n m hh C D x y hC.ne' true Ef hf₀ hf hfEq
  obtain ⟨hgOdd,Kg,Lg,hKg,hLg,hG⟩ := labelled_standing_wave_trial α hα n m hh C D x y hC.ne' false Eg hg₀ hg hgEq
  obtain ⟨L₀,hL₀,hS⟩ := isBigO_iff'.mp hsep
  let K := max Kf Kg
  let L := max Lf Lg
  have hK : 0 ≤ K := hKf.trans (le_max_left _ _)
  have hL : 0 ≤ L := hLf.trans (le_max_left _ _)
  let U := |x| +|D|
  let B := |C| +U
  let M := 1+K
  let T := 2*B*K+2*U+v*K
  let V := (2*|A| +L₀)/(2*v)
  let Pᵤ := 8*B*(2*M)^2*V + 2*(U*(1+6*K)+|C| *(6*K))
  let Pᵣ := (24*M/v)*(4*v*L/|A| +2*T+4*B*M*V)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hPᵤ : 0 ≤ Pᵤ := by dsimp [Pᵤ]; positivity
  have hPᵣ : 0 ≤ Pᵣ := by dsimp [Pᵣ]; positivity
  have hsmall (Q a : ℝ) (ha : 0 < a) : ∀ᶠ s : ℝ in 𝓝 0, Q*|s| < a := by
    have hc : ContinuousAt (fun s : ℝ => Q*|s|) 0 := by fun_prop
    exact hc.eventually (p := fun z : ℝ => z < a) (Iio_mem_nhds (by simpa only [abs_zero,mul_zero] using ha))
  have hsmallsep : ∀ᶠ s : ℝ in 𝓝 0, L₀*|s|^2 ≤ |A| := by
    have hc : ContinuousAt (fun s : ℝ => L₀*|s|^2) 0 := by fun_prop
    have he := hc.eventually (p := fun z : ℝ => z < |A|) (Iio_mem_nhds (by
      simpa only [abs_zero,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] using hA₀))
    filter_upwards [he] with s hs
    exact hs.le
  refine ⟨(32*M^2/v)*Pᵣ + (6*K/v+2*Pᵤ/v^2),by positivity,?_⟩
  filter_upwards [hF,hG,hS,abs_eventually_le_one,hsmallsep,
    hsmall K 1 zero_lt_one,hsmall V 1 zero_lt_one,hsmall Pᵤ (v/2) (by positivity),
    hsmall Pᵣ (1/2) (by norm_num)]
    with s hfs hgs hsSep hs₁ hsSepSmall hsK hsV hsU hsR
  intro hs
  simp only [abs_of_pos hs] at hs₁ hsSepSmall hsK hsV hsU hsR
  simp only [Real.norm_eq_abs,abs_pow,abs_of_pos hs] at hsSep
  let t := restoringHops C D x y s
  let η := L*s^(h+2)
  let τ := T*s
  have hδ := abs_le.mp hsSep
  have hsLaw : L₀*s^(h+2) ≤ |A| *s^h := by
    rw [show L₀*s^(h+2) = (L₀*s^2)*s^h by rw [pow_add]; ring]
    exact mul_le_mul_of_nonneg_right hsSepSmall (pow_nonneg hs.le h)
  have hsepSig : standingWaveSeparation (Ef s) (Eg s) = standingWaveSeparation A 0 ∧
      Ef s ≠ Eg s ∧ |A| *s^h ≤ H s := by
    have hpos := mul_pos hA₀ (pow_pos hs h)
    rcases lt_or_gt_of_ne hA with ha|ha
    · rw [abs_of_neg ha] at hsLaw
      have hh' : Ef s < Eg s := by
        rw [abs_of_neg ha] at hpos
        linarith only [hpos,hδ.2,hsLaw]
      refine ⟨by simp [standingWaveSeparation,not_lt.mpr hh'.le,not_lt.mpr ha.le],hh'.ne,?_⟩
      dsimp [H]
      rw [abs_of_neg (sub_neg.mpr hh'),abs_of_neg ha]
      linarith only [hδ.2,hsLaw]
    · rw [abs_of_pos ha] at hsLaw hpos
      have hh' : Eg s < Ef s := by linarith only [hpos,hδ.1,hsLaw]
      refine ⟨by simp [standingWaveSeparation,hh',ha],hh'.ne',?_⟩
      dsimp [H]
      rw [abs_of_pos (sub_pos.mpr hh'),abs_of_pos ha]
      linarith only [hδ.1,hsLaw]
  have hHhi : H s ≤ (2*|A| +L₀)*s^h := by
    have ht := abs_abs_sub_abs_le_abs_sub (Ef s-Eg s) (2*A*s^h)
    simp only [abs_mul,abs_pow,abs_of_pos hs,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at ht
    have ht' : H s - 2*|A| *s^h ≤ L₀*s^(h+2) := (abs_le.mp (ht.trans hsSep)).2
    have hp : s^(h+2) ≤ s^h := pow_le_pow_of_le_one hs.le hs₁ (by omega)
    rw [add_mul]
    have hh' : H s ≤ 2*|A| *s^h+L₀*s^(h+2) := by linarith only [ht']
    exact hh'.trans (add_le_add_right (mul_le_mul_of_nonneg_left hp hL₀.le) _)
  let γ := H s/(2*v)
  have hγ : 0 < γ := div_pos (abs_pos.mpr (sub_ne_zero.mpr hsepSig.2.1)) (by positivity)
  have hγV : γ ≤ V*s := by
    have hsPow : s^h ≤ s :=
      by simpa only [pow_one] using pow_le_pow_of_le_one hs.le hs₁ hh
    dsimp [γ,V]
    calc
      _ ≤ ((2*|A| +L₀)*s^h)/(2*v) := div_le_div_of_nonneg_right hHhi (by positivity)
      _ ≤ ((2*|A| +L₀)*s)/(2*v) := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsPow (by positivity)) (by positivity)
      _ = _ := by ring
  have hηγ : η/γ ≤ (2*v*L/|A|)*s := by
    have hlo : |A| *s^h/(2*v) ≤ γ := div_le_div_of_nonneg_right hsepSig.2.2 (by positivity)
    calc
      _ ≤ η/(|A| *s^h/(2*v)) := div_le_div_of_nonneg_left (by dsimp [η]; positivity) (by positivity) hlo
      _ = (2*v*L/|A|)*s^2 := by dsimp [η]; rw [pow_add]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith only [mul_le_mul_of_nonneg_right hs₁ hs.le])
        (by positivity)
  have hfc (j : ℤ) : ‖f s j-freeStandingWave true k j‖ ≤ K*s := by
    simpa only [abs_of_pos hs] using
      ((hfs j).1).trans (mul_le_mul_of_nonneg_right (le_max_left Kf Kg) (abs_nonneg _))
  have hgc (j : ℤ) : ‖g s j-freeStandingWave false k j‖ ≤ K*s := by
    simpa only [abs_of_pos hs] using
      ((hgs j).1).trans (mul_le_mul_of_nonneg_right (le_max_right Kf Kg) (abs_nonneg _))
  have hsabs : |s| ≤ 1 := by rwa [abs_of_pos hs]
  have hnorm (even : Bool) (u : ℤ → ℂ) (hu : ∀ j, ‖u j-freeStandingWave even k j‖ ≤ K*s) (j : ℤ) :
      ‖u j‖ ≤ M :=
    norm_le_one_add_of_freeStandingWave_close (even := even) (k := k) (j := j)
      ((hu j).trans (mul_le_of_le_one_right hK hs₁))
  have hβ' (j : ℤ) : ‖diagonalBond α t 0 j-(C : ℂ)‖ ≤ U*s := by
    simpa only [abs_of_pos hs] using diagonalBond_restoring_sub_bound α C D x y s j hsabs
  have hβ (j : ℤ) : ‖diagonalBond α t 0 j‖ ≤ B :=
    diagonalBond_restoring_norm_le α C D x y s j hsabs
  have hfabs (j : ℤ) : ‖f s j-freeStandingWave true k j‖ ≤ K*|s| := by
    rw [abs_of_pos hs]; exact hfc j
  have hgabs (j : ℤ) : ‖g s j-freeStandingWave false k j‖ ≤ K*|s| := by
    rw [abs_of_pos hs]; exact hgc j
  have hfτ (j : ℤ) : ‖rowSkew α t (f s) j-(v : ℂ)*g s j‖ ≤ τ := by
    simpa [t, τ, T, B, U, v, trialParity, abs_of_pos hs] using
      rowSkew_partner_comparison α C D x y s k K true (f s) (g s) hsabs hK hv.le hfabs hgabs j
  have hgτ (j : ℤ) : ‖rowSkew α t (g s) j+(v : ℂ)*f s j‖ ≤ τ := by
    simpa [t, τ, T, B, U, v, trialParity, sub_eq_add_neg, abs_of_pos hs] using
      rowSkew_partner_comparison α C D x y s k K false (g s) (f s) hsabs hK hv.le hgabs hfabs j
  have hg0 : g s 0 = 0 := by
    have ht : g s 0 = (-1:ℂ)*g s 0 := by
      simpa only [neg_zero,trialParity,Bool.false_eq_true,ite_false,Complex.ofReal_neg,Complex.ofReal_one] using hgOdd s 0
    linear_combination (1/2 : ℂ)*ht
  let u := 8*B*(2*M)^2*γ+2*((U*s)*(1+6*(K*s))+|C| *(6*(K*s)))
  let r := (24*M/v)*(2*η/γ+2*τ+4*B*M*γ)
  have hu : u ≤ Pᵤ*s := by
    dsimp [u,Pᵤ]
    have hδle : 1+6*(K*s) ≤ 1+6*K := by
      nlinarith only [mul_le_of_le_one_right hK hs₁]
    have hu₁ := mul_le_mul_of_nonneg_left hγV (by positivity : 0 ≤ 8*B*(2*M)^2)
    have hu₂ := mul_le_mul_of_nonneg_left hδle (by positivity : 0 ≤ U*s)
    nlinarith only [hu₁,hu₂]
  have hr : r ≤ Pᵣ*s := by
    dsimp only [r,Pᵣ]
    calc
      _ ≤ (24*M/v)*(2*((2*v*L/|A|)*s)+2*τ+4*B*M*(V*s)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [show 2*η/γ = 2*(η/γ) by ring]
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hηγ (by norm_num : (0:ℝ) ≤ 2)) le_rfl)
          (mul_le_mul_of_nonneg_left hγV (by positivity))
      _ = _ := by unfold τ; ring
  have hMain := midpoint_green_of_standing_pair α t C k (Ef s) (Eg s) hsepSig.2.1 (f s) (g s)
    hC hvk.1 hvk.2 B M (U*s) (K*s) τ η hB hM (by positivity) (by positivity) hsK.le
    (by dsimp [τ]; positivity) (by dsimp [η]; positivity) hβ hβ'
    (hnorm true (f s) hfc) (hnorm false (g s) hgc) hg0 hfc hgc
    (fun j => ((hfs j).2).trans (by rw [abs_of_pos hs]; exact mul_le_mul_of_nonneg_right (le_max_left Lf Lg) (by positivity)))
    (fun j => ((hgs j).2).trans (by rw [abs_of_pos hs]; exact mul_le_mul_of_nonneg_right (le_max_right Lf Lg) (by positivity)))
    hfτ hgτ ((hγV.trans_lt hsV).le) ((hu.trans_lt hsU).le) ((hr.trans_lt hsR).le)
  rw [hsepSig.1] at hMain
  refine hMain.trans ?_
  change (32*M^2/v)*r+(6*(K*s)/v+2*u/v^2) ≤ _
  calc
    _ ≤ (32*M^2/v)*(Pᵣ*s)+(6*(K*s)/v+2*(Pᵤ*s)/v^2) :=
      add_le_add (mul_le_mul_of_nonneg_left hr (by positivity))
        (add_le_add_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu (by positivity)) (by positivity)) _)
    _ = _ := by ring

#print axioms labelled_midpoint_signed_asymptotic

/-- The complex diagonal Green function of the actual reflected row. -/
def restoringMidpointGreen (α : ℝ) (t : Hoppings) (e : ℝ) : ℂ :=
  inner ℂ rowOrigin (resolvent (diagonalJacobiOperator α t 0) (e : ℂ) rowOrigin)

theorem restoringMidpointGreen_eq_coordinate (α : ℝ) (t : Hoppings) (e : ℝ) :
    restoringMidpointGreen α t e = Ring.inverse (rowEnergyOperator α t e) (lp.single 2 0 1) 0 := by
  unfold restoringMidpointGreen resolvent rowOrigin
  rw [lp.inner_single_left]
  simp [rowEnergyOperator]
  rfl

/-- Proposition 3.2: the actual gap width, filling, and central Green
asymptotic for the midpoint of the same analytic even and odd branches
that reconstruct the standing-wave trials. -/
theorem weak_restoring_tuned_width_and_midpoint_sign (α : ℝ) (hα : Irrational α) (n m : ℤ)
    (C D x y : ℝ) (hC : 0 < C)
    (hN₀ : 0 < (n : ℝ)+(m : ℝ)*α) (hN₁ : (n : ℝ)+(m : ℝ)*α < 1)
    (hA : (forwardAmplitudeAtEnergy (Real.pi*α) (1-n) m.natAbs C D x y
      (rowFreeEnergy (Real.pi*α) (1-n) m.natAbs C 0)).re ≠ 0) :
    let E₀ := rowFreeEnergy (Real.pi*α) (1-n) m.natAbs C 0
    let A := (forwardAmplitudeAtEnergy (Real.pi*α) (1-n) m.natAbs C D x y E₀).re
    let k := labelledPositiveMomentum α n m
    let v := carrierVelocity C k
    ∃ Ef Eg : ℝ → ℝ, ∃ f g : ℝ → ℤ → ℂ,
      Ef 0 = E₀ ∧ Eg 0 = E₀ ∧ AnalyticAt ℝ Ef 0 ∧ AnalyticAt ℝ Eg 0 ∧
      (∀ᶠ s in 𝓝 (0:ℝ),
        standingWaveEquation (Real.pi*α) (1-n) m.natAbs C D x y 1 (s,Ef s) = 0 ∧
        standingWaveEquation (Real.pi*α) (1-n) m.natAbs C D x y (-1) (s,Eg s) = 0) ∧
      ((fun s => (Ef s-Eg s)-2*A*s^m.natAbs) =O[𝓝 0] (fun s => s^(m.natAbs+2))) ∧
      (∀ s j, f s (-j) = f s j ∧ g s (-j) = -g s j) ∧
      (∃ K L : ℝ, 0 ≤ K ∧ 0 ≤ L ∧ ∀ᶠ s in 𝓝 (0:ℝ), ∀ j : ℤ,
        let t := restoringHops C D x y s
        ‖f s j-freeStandingWave true k j‖ ≤ K*|s| ∧
        ‖g s j-freeStandingWave false k j‖ ≤ K*|s| ∧
        ‖diagonalRowAction α t 0 (f s) j - (Ef s : ℂ)*f s j‖ +
          ‖diagonalRowAction α t 0 (g s) j - (Eg s : ℂ)*g s j‖ ≤
            L*|s|^(m.natAbs+2)) ∧
      ∃ B P : ℝ, 0 ≤ B ∧ 0 ≤ P ∧ ∀ᶠ s in 𝓝 (0:ℝ), 0 < s →
      ∃ l r : ℝ, let t := restoringHops C D x y s
        let S := spectrum ℝ (hamiltonian α t)
        let e := (Ef s+Eg s)/2
        l ∈ S ∧ r ∈ S ∧ l < e ∧ e < r ∧ (∀ z ∈ Set.Ioo l r, z ∉ S) ∧
          integratedCount (hamiltonian α t) e = (n : ℝ)+(m : ℝ)*α ∧
          |(r-l)-2*|A| *s^m.natAbs| ≤ B*s^(m.natAbs+2) ∧
          ‖restoringMidpointGreen α t e + ((standingWaveSeparation A 0/v : ℝ) : ℂ)‖ ≤ P*s ∧
          l = leftEdge (hamiltonian α t) ((n : ℝ)+(m : ℝ)*α) ∧
          r = rightEdge (hamiltonian α t) ((n : ℝ)+(m : ℝ)*α) ∧
          (e : ℂ) ∉ spectrum ℂ (diagonalJacobiOperator α t 0) := by
  dsimp only
  have hh : 0 < m.natAbs := by
    apply Int.natAbs_pos.mpr
    intro hm
    simp only [hm,Int.cast_zero,zero_mul,add_zero] at hN₀ hN₁
    have hn₀ : 0 < n := by exact_mod_cast hN₀
    have hn₁ : n < 1 := by exact_mod_cast hN₁
    omega
  obtain ⟨Ef,Eg,hf₀,hg₀,hfAn,hgAn,heq,hSep,B,hB,hWidth⟩ :=
    weak_restoring_gap_width α hα n m hh C D x y hC hN₀ hN₁ hA
  obtain ⟨P,hP,hSign⟩ := labelled_midpoint_signed_asymptotic α hα n m hh C D x y hC hN₀ hN₁
    Ef Eg hf₀ hg₀ hfAn.continuousAt hgAn.continuousAt
    (heq.mono fun _ he => he.1) (heq.mono fun _ he => he.2) _ hA hSep
  let e (s : ℝ) := (Ef s+Eg s)/2
  let E₀ := rowFreeEnergy (Real.pi*α) (1-n) m.natAbs C 0
  have he₀ : e 0 = E₀ := by dsimp [e]; rw [hf₀,hg₀]; ring
  have he : ContinuousAt e 0 := (hfAn.continuousAt.add hgAn.continuousAt).div_const 2
  have heNear : ∀ᶠ s in 𝓝 (0:ℝ), ContinuousAt e s := by
    filter_upwards [hfAn.eventually_continuousAt,hgAn.eventually_continuousAt] with s hs ht
    exact (hs.add ht).div_const 2
  have hhGap : ∀ᶠ s in 𝓝 (0:ℝ), 0 < s →
      e s ∉ spectrum ℝ (hamiltonian α (restoringHops C D x y s)) := by
    filter_upwards [hWidth] with s hs hpos
    obtain ⟨l,r,_,_,hl,hr,hNo,_⟩ := hs hpos
    exact hNo (e s) ⟨hl,hr⟩
  obtain ⟨hEq,hCont⟩ := restoring_zero_count_at_label α C D x y n m hC hN₀ hN₁
  have hF' : ContinuousAt (integratedCount (hamiltonian α (restoringHops C D x y 0))) (e 0) :=
    he₀.symm ▸ hCont
  have hc := restoring_count_eq_free_count α C D x y e he heNear hhGap hF'
  let f (s : ℝ) (j : ℤ) := labelledTrialScale true m *
    guardedStandingWave (Real.pi*α) (1-n) m.natAbs C D x y (Ef s) s (trialWavePair true) j
  let g (s : ℝ) (j : ℤ) := labelledTrialScale false m *
    guardedStandingWave (Real.pi*α) (1-n) m.natAbs C D x y (Eg s) s (trialWavePair false) j
  obtain ⟨hfp,Kf,Lf,hKf,hLf,hf⟩ := labelled_standing_wave_trial α hα n m hh C D x y hC.ne'
    true Ef hf₀ hfAn.continuousAt (heq.mono fun _ h => h.1)
  obtain ⟨hgp,Kg,Lg,hKg,hLg,hg⟩ := labelled_standing_wave_trial α hα n m hh C D x y hC.ne'
    false Eg hg₀ hgAn.continuousAt (heq.mono fun _ h => h.2)
  refine ⟨Ef,Eg,f,g,hf₀,hg₀,hfAn,hgAn,heq,hSep,?_,?_,B,P,hB,hP,?_⟩
  · intro s j
    exact ⟨by simpa [f,trialParity] using hfp s j, by simpa [g,trialParity] using hgp s j⟩
  · refine ⟨max Kf Kg,Lf+Lg,hKf.trans (le_max_left ..),add_nonneg hLf hLg,?_⟩
    filter_upwards [hf,hg] with s hsF hsG j
    have hF := hsF j
    have hG := hsG j
    refine ⟨hF.1.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (abs_nonneg _)),
      hG.1.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (abs_nonneg _)),?_⟩
    rw [add_mul]
    exact add_le_add hF.2 hG.2
  filter_upwards [hWidth,hSign,hc] with s hsW hsS hcs hs
  obtain ⟨l,r,hl,hr,hle,hre,hNo,hBnd⟩ := hsW hs
  have hcount := hcs hs
  rw [he₀,hEq] at hcount
  let t := restoringHops C D x y s
  let H := hamiltonian α t
  have hcast (z : ℝ) : z ∈ spectrum ℝ H ↔ (z : ℂ) ∈ spectrum ℂ H :=
    (spectrum.algebraMap_mem_iff ℂ (R := ℝ) (A := PlaneOperator) (a := H) (r := z)).symm
  have hbg : BoundedGap H l r :=
    ⟨hle.trans hre,(hcast l).mp hl,(hcast r).mp hr,
      fun z hzl hzr hz => hNo z ⟨hzl,hzr⟩ ((hcast z).mpr hz)⟩
  obtain ⟨_,_,hL,hR⟩ := boundedGap_eq_edges α t hbg hle hre
  rw [hcount] at hL hR
  refine ⟨l,r,hl,hr,hle,hre,hNo,hcount,hBnd,?_,hL,hR,?_⟩
  · rw [restoringMidpointGreen_eq_coordinate]
    exact hsS hs
  · rw [diagonalJacobi_spectrum_eq_plane α hα]
    exact hbg.2.2.2 _ hle hre


/-- Both the actual gap width and the signed central Green value,
at the same two analytic energies and their midpoint. -/
theorem weak_restoring_width_and_midpoint_sign (α : ℝ) (hα : Irrational α) (n m : ℤ)
    (_hh : 0 < m.natAbs) (C D x y : ℝ) (hC : 0 < C)
    (hN₀ : 0 < (n : ℝ)+(m : ℝ)*α) (hN₁ : (n : ℝ)+(m : ℝ)*α < 1)
    (hA : (forwardAmplitudeAtEnergy (Real.pi*α) (1-n) m.natAbs C D x y
      (rowFreeEnergy (Real.pi*α) (1-n) m.natAbs C 0)).re ≠ 0) :
    let E₀ := rowFreeEnergy (Real.pi*α) (1-n) m.natAbs C 0
    let A := (forwardAmplitudeAtEnergy (Real.pi*α) (1-n) m.natAbs C D x y E₀).re
    let v := carrierVelocity C (labelledPositiveMomentum α n m)
    ∃ Ef Eg : ℝ → ℝ, ∃ B P : ℝ, 0 ≤ B ∧ 0 ≤ P ∧ ∀ᶠ s in 𝓝 (0:ℝ), 0 < s →
      ∃ l r : ℝ, let t := restoringHops C D x y s
        let S := spectrum ℝ (hamiltonian α t)
        let e := (Ef s+Eg s)/2
        l ∈ S ∧ r ∈ S ∧ l < e ∧ e < r ∧ (∀ z ∈ Set.Ioo l r, z ∉ S) ∧
          integratedCount (hamiltonian α t) e = (n : ℝ)+(m : ℝ)*α ∧
          |(r-l)-2*|A| *s^m.natAbs| ≤ B*s^(m.natAbs+2) ∧
          ‖restoringMidpointGreen α t e + ((standingWaveSeparation A 0/v : ℝ) : ℂ)‖ ≤ P*s := by
  dsimp only
  obtain ⟨Ef,Eg,_,_,_,_,_,_,_,_,_,_,B,P,hB,hP,hW⟩ :=
    weak_restoring_tuned_width_and_midpoint_sign α hα n m C D x y hC hN₀ hN₁ hA
  refine ⟨Ef,Eg,B,P,hB,hP,?_⟩
  filter_upwards [hW] with s hw hs
  obtain ⟨l,r,hl,hr,hle,hre,hNo,hN,hBnd,hSign,_,_,_⟩ := hw hs
  exact ⟨l,r,hl,hr,hle,hre,hNo,hN,hBnd,hSign⟩

#print axioms weak_restoring_tuned_width_and_midpoint_sign
#print axioms weak_restoring_width_and_midpoint_sign

end ExtendedHarper
