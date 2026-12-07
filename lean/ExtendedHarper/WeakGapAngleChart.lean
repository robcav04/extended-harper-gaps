import ExtendedHarper.WeakGapStateDeterminant
import ExtendedHarper.ResponseUniformWaves

/-! The angular chart of the weak-gap waves and its determinant (Appendix A.1). -/

noncomputable section
open Set Filter Topology
set_option maxHeartbeats 2000000
open scoped Matrix Matrix.Norms.Operator
namespace ExtendedHarper
/-- On a reconstructed chart the determinant has the printed
leading angular scale. The matrix compares fixed real-offset carrier
data before the physical complex offsets are inserted. -/
theorem actual_reconstructed_chart_det
    (w C s y φ k : ℝ) (R m : ℤ) (h : ℕ) (u v : ℂ)
    (t μ vStar X Y : ℝ) (E ε : ℂ) (ip im : Fin 2)
    (L M₀ : ℝ) (hL : 0 ≤ L) (hs : 0 ≤ s)
    (hμ : 0 ≤ μ) (hv : 0 < vStar) (hY : 0 ≤ Y) (hY₁ : Y ≤ 1) (hX : |X| ≤ 1)
    (hμY : μ*Y ≤ 1) (hε : ‖ε‖ = 1)
    (hps : 2*((Fintype.card (HarmonicInterior h) : ℝ)*4*L*s) ≤ 1)
    (hb : μ*Y/vStar ≤ 1)
    (hsmall : ‖complexGuardQ w C s y R h u v (t : ℂ) E‖ ≤ 1/2)
    (hQ : ‖complexGuardQ w C s y R h u v (t : ℂ) E‖ ≤ M₀*|s|)
    (hF : ‖complexGuardF w C s y R h u v (t : ℂ) E‖ ≤ L*|s|)
    (hm : resonantHarmonic h im-resonantHarmonic h ip = m)
    (hp : ∀ j : ℤ, Reflection.phase (harmonicMomentum w R h (resonantHarmonic h ip)*(j : ℝ)) =
      Reflection.phase ((j : ℝ)*k))
    (hq : ∀ j : ℤ, Reflection.phase (harmonicMomentum w R h (resonantHarmonic h im)*(j : ℝ)) =
      Reflection.phase (-(j : ℝ)*k))
    (j : ℤ) :
    let T₁ := responseOffset t μ vStar (Y : ℂ) false
    let T₂ := responseOffset t μ vStar (Y : ℂ) true
    let r₁ := responseRatio (X : ℂ) (Y : ℂ) ε false
    let r₂ := responseRatio (X : ℂ) (Y : ℂ) ε true
    let W (T r : ℂ) (l : ℤ) :=
      harmonicWave w R h T l (responseLiftCoefficients w C s y φ R h u v (t : ℂ) E r ip im) /
        complexCarrier T l
    let a := complexCarrier T₁ 1
    let d := complexCarrier T₂ 1
    let P := (Fintype.card (HarmonicInterior h) : ℝ)*4*L
    let D := (2/vStar)*8
    Y*(4*|Real.sin k|-24*P*s-2*D*(16+D)*μ) ≤
      ‖(normalizedResponseBasis (W T₁ r₁) (W T₂ r₂) a d j).det‖ := by
  intro T₁ T₂ r₁ r₂ W a d P D
  let ρ := Reflection.phase ((m : ℝ)*φ)
  let τ := Reflection.phase (-t)
  let A (l : ℤ) := W (t : ℂ) 0 l
  let B (l : ℤ) := W (t : ℂ) 1 l - A l
  let G : ℝ := 0
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hρ : ‖ρ‖ = 1 := phase_norm _
  have hη : 0 ≤ 2*P*s := by positivity
  have hA (l : ℤ) : ‖A l-Reflection.phase ((l : ℝ)*k)‖ ≤ P*s := by
    simpa only [A,W,P,responseCarrier,mul_one,mul_zero,zero_mul,add_zero,abs_of_nonneg hs] using
      responseLift_profile w C s y φ k R h u v (t : ℂ) E 0 ip im M₀ L 1
        hsmall hQ hF le_rfl (by simp) m hm hp hq l
  have hW₁ (l : ℤ) : ‖W (t : ℂ) 1 l-(Reflection.phase ((l : ℝ)*k)+ρ*Reflection.phase (-(l : ℝ)*k))‖ ≤ P*s := by
    simpa only [W,P,ρ,responseCarrier,mul_one,abs_of_nonneg hs] using
      responseLift_profile w C s y φ k R h u v (t : ℂ) E 1 ip im M₀ L 1
        hsmall hQ hF le_rfl (by simp) m hm hp hq l
  have hB (l : ℤ) : ‖B l-ρ*Reflection.phase (-(l : ℝ)*k)‖ ≤ 2*P*s := by
    rw [show B l-ρ*Reflection.phase (-(l : ℝ)*k) =
      (W (t : ℂ) 1 l-(Reflection.phase ((l : ℝ)*k)+ρ*Reflection.phase (-(l : ℝ)*k))) -
        (A l-Reflection.phase ((l : ℝ)*k)) by dsimp [B];ring]
    exact (norm_sub_le _ _).trans ((add_le_add (hW₁ l) (hA l)).trans_eq (by ring))
  have hAm (l : ℤ) : ‖A l‖ ≤ 2 := by
    have he := norm_add_le (A l-Reflection.phase ((l : ℝ)*k)) (Reflection.phase ((l : ℝ)*k))
    rw [sub_add_cancel,phase_norm] at he
    linarith [he,hA l]
  have hBm (l : ℤ) : ‖B l‖ ≤ 2 := by
    have he := norm_add_le (B l-ρ*Reflection.phase (-(l : ℝ)*k)) (ρ*Reflection.phase (-(l : ℝ)*k))
    rw [sub_add_cancel,norm_mul,hρ,phase_norm,mul_one] at he
    linarith [he,hB l]
  have hRatio (σ : Bool) : ‖responseRatio (X : ℂ) (Y : ℂ) ε σ‖ ≤ 2 := by
    cases σ
    · simp only [responseRatio,norm_mul,hε,one_mul]
      exact (norm_sub_le _ _).trans (by rw [norm_mul,Complex.norm_I,one_mul,
        Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hY];linarith)
    · simp only [responseRatio,norm_mul,hε,one_mul]
      exact (norm_add_le _ _).trans (by rw [norm_mul,Complex.norm_I,one_mul,
        Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hY];linarith)
  have hc (r : ℂ) (hr : ‖r‖ ≤ 2) (l : ℤ) : ‖A l+r*B l‖ ≤ 8 := by
    apply (norm_add_le _ _).trans
    rw [norm_mul]
    exact (add_le_add (hAm l) (mul_le_mul hr (hBm l) (norm_nonneg _) (by norm_num))).trans (by norm_num)
  have hbb : 0 ≤ μ*Y/vStar := by positivity
  obtain ⟨hτ,ha,hd⟩ := precise_envelope_offsets t μ vStar Y (by rwa [abs_of_nonneg hbb])
  have ha' : ‖a⁻¹-τ‖ ≤ (2/vStar)*μ*Y := by
    exact ha.trans_eq (by rw [abs_of_nonneg hbb];ring)
  have hd' : ‖d⁻¹-τ‖ ≤ (2/vStar)*μ*Y := by
    exact hd.trans_eq (by rw [abs_of_nonneg hbb];ring)
  have hi (q : ℂ) (hq : ‖q-τ‖ ≤ 2*|μ*Y/vStar|) : ‖q‖ ≤ 3 := by
    have he := norm_add_le (q-τ) τ
    rw [sub_add_cancel,hτ] at he
    rw [abs_of_nonneg hbb] at hq
    linarith
  have hh (σ : Bool) (l : ℤ) :
      let T := responseOffset t μ vStar (Y : ℂ) σ
      let r := responseRatio (X : ℂ) (Y : ℂ) ε σ
      ‖W T r l-(A l+r*B l)‖ ≤ G*μ*Y := by
    intro T r
    rw [← demodulated_wave_affine w C s y φ R h u v (t : ℂ) E r ip im l]
    change ‖harmonicWave w R h T l
          (responseLiftCoefficients w C s y φ R h u v (t : ℂ) E r ip im) /
        complexCarrier T l -
        harmonicWave w R h (t : ℂ) l
          (responseLiftCoefficients w C s y φ R h u v (t : ℂ) E r ip im) /
        complexCarrier (t : ℂ) l‖ ≤ G*μ*Y
    rw [demodulated_carrier_independent w R h (t : ℂ) T, sub_self, norm_zero]
    positivity
  have hSin (l : ℤ) : ‖A l-Reflection.phase ((l : ℝ)*k)‖ ≤ 2*P*s :=
    (hA l).trans (by nlinarith only [mul_nonneg hP hs])
  have h := normalized_state_det_from_unmixed k ρ τ ε a d A B (W T₁ r₁) (W T₂ r₂)
    X Y μ (2*P*s) 8 G (2/vStar) j hρ hτ hε hY hμ hμY hη (by dsimp [P]; nlinarith only [hps]) (by norm_num) hG
    (by positivity) hSin hB ha' hd' (hi _ ha) (hi _ hd)
    ⟨fun _ => hc r₁ (hRatio false) _,fun _ => hc r₂ (hRatio true) _,hh false,hh true⟩
  exact le_trans (by dsimp [D,G]; ring_nf;exact le_rfl) h

theorem eventual_actual_chart_det
    (α : ℝ) (hα : Irrational α) (n m : ℤ) (hh : 0 < m.natAbs)
    (C D x y : ℝ) (hC : 0 < C)
    (u v : ℂ) (huv : u+v = (x : ℂ)) (hp : u*v = ((C*D : ℝ) : ℂ))
    (hN₀ : 0 < (n : ℝ)+(m : ℝ)*α) (hN₁ : (n : ℝ)+(m : ℝ)*α < 1)
    (hA : leadingAmplitude α n m C D x y ≠ 0)
    (e t : ℝ → ℝ)
    (he : e 0 = rowFreeEnergy (Real.pi*α) (1-n) m.natAbs C 0) (ht : t 0 = 0)
    (heA : AnalyticAt ℝ e 0) (htA : AnalyticAt ℝ t 0)
    (htuned : ∀ᶠ s in 𝓝 0,
      let B := effectivePair α C y s (t s) (1-n) m.natAbs u v (e s)
      B 0 0 = (e s : ℂ) ∧ B 1 1 = (e s : ℂ)) :
    let h := m.natAbs
    let w := Real.pi*α
    let R := 1-n
    let k := Real.pi*(1-((n : ℝ)+(m : ℝ)*α))
    let vStar := 2*C*Real.sin k
    let A := leadingAmplitude α n m C D x y
    let ε := (A/|A| : ℝ)
    ∃ K₁ K₂ : ℝ, 0 ≤ K₁ ∧ 0 ≤ K₂ ∧
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ X Y : ℝ, |X| ≤ 1 → 0 ≤ Y → Y ≤ 1 →
      ∀ ip im : Fin 2, ip ≠ im → resonantHarmonic h im-resonantHarmonic h ip = m →
      ∀ φ : ℝ,
      let μ := |A| * s^h
      let E := (e s : ℂ)+(μ : ℂ)*(X : ℂ)
      let T₁ := responseOffset (t s) μ vStar (Y : ℂ) false
      let T₂ := responseOffset (t s) μ vStar (Y : ℂ) true
      let r₁ := responseRatio (X : ℂ) (Y : ℂ) (ε : ℂ) false
      let r₂ := responseRatio (X : ℂ) (Y : ℂ) (ε : ℂ) true
      let W (T r : ℂ) (l : ℤ) :=
        harmonicWave w R h T l (responseLiftCoefficients w C s y φ R h u v (t s : ℂ) E r ip im) /
          complexCarrier T l
      let a := complexCarrier T₁ 1
      let d := complexCarrier T₂ 1
      ∀ j, Y*(4*|Real.sin k|-K₁*s-K₂*μ) ≤
        ‖(normalizedResponseBasis (W T₁ r₁) (W T₂ r₂) a d j).det‖ := by
  intro h w R k vel A ε
  obtain ⟨ip₀,im₀,hd₀,ho₀,M,L,K,hM,hL,hK,hest⟩ :=
    actual_pair_sharp_of_graph α hα n m hh C D x y hC u v huv hp
      hN₀ hN₁ hA e t he ht heA htA htuned 1 le_rfl
  have hv : 0 < vel := (responseActual_order_speed α C n m hC hh hN₀ hN₁).1
  let P := (Fintype.card (HarmonicInterior h) : ℝ)*4*L
  let D₀ := (2/vel)*8
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hD₀ : 0 ≤ D₀ := by dsimp [D₀]; positivity
  refine ⟨24*P,2*D₀*(16+D₀),by positivity,by positivity,?_⟩
  have hsm : ∀ᶠ s in 𝓝[>] (0 : ℝ), 2*P*s ≤ 1 := by
    have hc : Continuous (fun s : ℝ => 2*P*s) := by fun_prop
    have ht : Tendsto (fun s : ℝ => 2*P*s) (𝓝 0) (𝓝 0) := by
      simpa only [mul_zero] using (hc.continuousAt (x := (0 : ℝ))).tendsto
    exact (ht.eventually (eventually_le_nhds zero_lt_one)).filter_mono nhdsWithin_le_nhds
  have hμs : ∀ᶠ s in 𝓝[>] (0 : ℝ), |A| * s^h ≤ min 1 vel := by
    have hc : Continuous (fun s : ℝ => |A| * s^h) := by fun_prop
    have ht : Tendsto (fun s : ℝ => |A| * s^h) (𝓝 0) (𝓝 0) := by
      have hh' : h ≠ 0 := Nat.ne_of_gt hh
      simpa only [zero_pow hh',mul_zero] using (hc.continuousAt (x := (0 : ℝ))).tendsto
    exact (ht.eventually (eventually_le_nhds (lt_min zero_lt_one hv))).filter_mono nhdsWithin_le_nhds
  filter_upwards [hest,hsm,hμs,
    (self_mem_nhdsWithin : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s)] with s hs hps hμs hpos
  intro X Y hX hY hY₁ ip im hd ho φ
  have heq : ip = ip₀ ∧ im = im₀ := by
    fin_cases ip <;> fin_cases im <;> fin_cases ip₀ <;> fin_cases im₀ <;>
      first
      | exact False.elim (hd rfl)
      | exact False.elim (hd₀ rfl)
      | exact ⟨rfl,rfl⟩
      | (change (h : ℤ)-0 = m at ho; change 0-(h : ℤ) = m at ho₀; omega)
      | (change 0-(h : ℤ) = m at ho; change (h : ℤ)-0 = m at ho₀; omega)
  have hm : m = (h : ℤ) ∨ m = -(h : ℤ) := by
    change m = (m.natAbs : ℤ) ∨ m = -(m.natAbs : ℤ)
    omega
  have hcr : k = (R : ℝ)*Real.pi-(m : ℝ)*w := by dsimp [k,R,w]; push_cast; ring
  obtain ⟨i,j,hn,hord,hkPlus,hkMinus⟩ := response_resonant_order w R m h hm
  have heq' : ip = i ∧ im = j := by
    fin_cases ip <;> fin_cases im <;> fin_cases i <;> fin_cases j <;>
      first
      | exact False.elim (hd rfl)
      | exact False.elim (hn rfl)
      | exact ⟨rfl,rfl⟩
      | (change (h : ℤ)-0 = m at ho; change 0-(h : ℤ) = m at hord; omega)
      | (change 0-(h : ℤ) = m at ho; change (h : ℤ)-0 = m at hord; omega)
  have hk₁ (l : ℤ) : Reflection.phase (harmonicMomentum w R h (resonantHarmonic h ip)*(l : ℝ)) =
      Reflection.phase ((l : ℝ)*k) := by rw [heq'.1,hcr]; exact hkPlus l
  have hk₂ (l : ℤ) : Reflection.phase (harmonicMomentum w R h (resonantHarmonic h im)*(l : ℝ)) =
      Reflection.phase (-(l : ℝ)*k) := by rw [heq'.2,hcr]; exact hkMinus l
  have hXc : ‖(X : ℂ)‖ ≤ 1 := by rwa [Complex.norm_real, Real.norm_eq_abs]
  have hYc : ‖(Y : ℂ)‖ ≤ 1 := by rwa [Complex.norm_real, Real.norm_eq_abs,abs_of_nonneg hY]
  let μ := |A| * s^h
  let E := (e s : ℂ)+(μ : ℂ)*(X : ℂ)
  have hspos : 0 < s := hpos
  have hμ : 0 ≤ μ := mul_nonneg (abs_nonneg _) (pow_nonneg hspos.le _)
  have hμY : μ*Y ≤ 1 := (mul_le_of_le_one_right hμ hY₁).trans (hμs.trans (min_le_left _ _))
  have hb : μ*Y/vel ≤ 1 := (div_le_iff₀ hv).mpr (by
    rw [one_mul]
    exact (mul_le_of_le_one_right hμ hY₁).trans (hμs.trans (min_le_right _ _)))
  have hεn : ‖(ε : ℂ)‖ = 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    simp [ε,abs_div,show A ≠ 0 from hA]
  have hdata := hs.2 (X : ℂ) 0 false hXc (by simp)
  have hco : responseOffset (t s) μ vel 0 false = (t s : ℂ) := by simp [responseOffset]
  have hhQ : ‖complexGuardQ w C s y R h u v (t s : ℂ) E‖ ≤ (1/2 : ℝ) := by
    simpa only [responseOffset,mul_zero,zero_div,sub_zero] using hdata.2.2.1
  have hhQ' : ‖complexGuardQ w C s y R h u v (t s : ℂ) E‖ ≤ M*|s| := by
    simpa only [responseOffset,mul_zero,zero_div,sub_zero,abs_of_pos hspos] using hdata.2.2.2.1
  have hhF : ‖complexGuardF w C s y R h u v (t s : ℂ) E‖ ≤ L*|s| := by
    simpa only [responseOffset,mul_zero,zero_div,sub_zero,abs_of_pos hspos] using hdata.2.2.2.2.1
  dsimp only
  intro l
  have h := actual_reconstructed_chart_det w C s y φ k R m h u v (t s) μ vel X Y E
    (ε : ℂ) ip im L M hL hspos.le hμ hv hY hY₁ hX hμY hεn
    (by simpa only [P,mul_assoc] using hps) hb hhQ hhQ' hhF ho hk₁ hk₂ l
  exact le_trans (by dsimp [P,D₀,μ]; ring_nf; exact le_rfl) h

end ExtendedHarper
