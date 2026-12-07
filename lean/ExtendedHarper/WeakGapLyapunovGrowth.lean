import ExtendedHarper.WeakGapCommonWaves
import ExtendedHarper.WeakGapWaveMargin

/-! The appendix's fixed-interior Lyapunov estimate uses the same
angular chart and bounded inverse as the shrinking-edge transfer. -/

noncomputable section
namespace ExtendedHarper
open MeasureTheory Filter Topology Set
open scoped Matrix ComplexConjugate
local notation "𝕋" => AddCircle PhasePeriod
local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℂ
set_option maxHeartbeats 3000000

section AngularChart
open scoped Matrix.Norms.Operator

/-- The affine-carrier determinant estimate holds uniformly in the row phase. -/
theorem eventual_chart_det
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

end AngularChart

open scoped Matrix.Norms.L2Operator

/-- Use the reflected orbit to transfer the wave basis data to
the ordinary divided phase cocycle, and identify the result with the
physical Lyapunov exponent. The inverse is supplied by the reconstructed chart. -/
theorem growth_of_exact_inverse (α C D x y s : ℝ) (u v E : ℂ)
    (hC : 0 < C) (hD : |D| ≤ C) (hx : |x| ≤ C+D) (hs : 0 ≤ s) (hs₁ : s ≤ 1/2)
    (hxu : u+v = (x : ℂ)) (hpu : u*v = ((C*D : ℝ) : ℂ))
    (a d : ℂ) (b σ K H : ℝ) (hσ : 0 ≤ σ)
    (ha₀ : a ≠ 0) (hd₀ : d ≠ 0) (ha : ‖a‖ = Real.exp b) (hd : ‖d‖ = Real.exp (-b))
    (hK : 1 ≤ K) (hH : 0 ≤ H) (hsmall : 4*H ≤ 1) (hcone : 4*H ≤ b)
    (herror : K*σ/(C/4) ≤ H)
    (hWave : ∀ φ : ℝ, ∃ U V : ℤ → ℂ,
      (∀ j, ∃ Q : M₂,
        normalizedResponseBasis U V a d j*Q = 1 ∧
        Q*normalizedResponseBasis U V a d j = 1 ∧
        ‖normalizedResponseBasis U V a d j‖ ≤ K ∧ ‖Q‖ ≤ K) ∧
      (∀ j, ‖(E-(eastwardSiteEnergy α (restoringHops C D x y s) (φ : 𝕋) j : ℂ))*U j -
        conj (bondAt α C s φ u v (j-1))*(a⁻¹*U (j-1)) -
        bondAt α C s φ u v j*a*U (j+1)‖ ≤ σ) ∧
      (∀ j, ‖(E-(eastwardSiteEnergy α (restoringHops C D x y s) (φ : 𝕋) j : ℂ))*V j -
        conj (bondAt α C s φ u v (j-1))*(d⁻¹*V (j-1)) -
        bondAt α C s φ u v j*d*V (j+1)‖ ≤ σ)) :
    |physicalDividedLyapunov α C D x y s E - b| ≤ 4*H := by
  let A := reflectedDividedCocycle α C D x y s u v E
  let ω := longitudinalRotation α 1
  have hs' : |s| < 1 := by rw [abs_of_nonneg hs]; linarith
  have hdata : ∀ᵐ φ ∂μ₀, ∃ (P PInv : ℕ → M₂) (e₀ e₁ e₂ e₃ : ℕ → ℂ),
      (∀ j, P j * PInv j = 1) ∧ (∀ j, PInv j * P j = 1) ∧
      (∀ j, A (φ+j • ω) * P j = P (j+1) * !![a+e₀ j, e₁ j; e₂ j, d+e₃ j]) ∧
      (∀ j, ‖P j‖ ≤ K) ∧ (∀ j, ‖PInv j‖ ≤ K) ∧
      (∀ j, ‖e₀ j‖ ≤ H) ∧ (∀ j, ‖e₁ j‖ ≤ H) ∧ (∀ j, ‖e₂ j‖ ≤ H) ∧ (∀ j, ‖e₃ j‖ ≤ H) := by
    apply Eventually.of_forall
    intro φ
    obtain ⟨φ,rfl⟩ := QuotientAddGroup.mk_surjective φ
    obtain ⟨U,V,hmat,hru,hrv⟩ := hWave φ
    let β := fun j => bondAt α C s φ u v j
    let vRow := fun j => eastwardSiteEnergy α (restoringHops C D x y s) (φ : 𝕋) j
    choose Qi hi₁ hi₂ hp₁ hp₂ using hmat
    have hh := waveBasis_from_inverse β vRow E U V a d K (C/4) σ
      ha₀ hd₀ hK (by positivity)
      (waveMargin_beta_lower α C D x s φ u v hC hD hx hs hs₁ hxu hpu)
      hσ hru hrv Qi hi₁ hi₂ hp₁ hp₂
    obtain ⟨PInv,e₀,e₁,e₂,e₃,hP,hP',hT,hKP,hKI,h₀,h₁,h₂,h₃⟩ := hh
    let P := normalizedResponseBasis U V a d
    refine ⟨fun j => P (j : ℤ),fun j => PInv (j : ℤ),fun j => e₀ (j : ℤ),
      fun j => e₁ (j : ℤ),fun j => e₂ (j : ℤ),fun j => e₃ (j : ℤ),
      fun j => hP j,fun j => hP' j,?_,fun j => hKP j,fun j => hKI j,
      fun j => (h₀ j).trans herror,fun j => (h₁ j).trans herror,
      fun j => (h₂ j).trans herror,fun j => (h₃ j).trans herror⟩
    intro j
    have ho := reflectedDividedCocycle_orbit α C D x y s φ u v E (j : ℤ)
    rw [natCast_zsmul] at ho
    change A ((φ : 𝕋)+j • ω) = _ at ho
    rw [ho]
    simpa only [Nat.cast_add,Nat.cast_one] using hT (j : ℤ)
  obtain ⟨hl,hh⟩ := responseGrowth_of_wave_basis A ω a d b H K ha hd hH hsmall hcone
    hK hdata (reflectedDivided_log_integrable α C D x y s hC hD hx hs' hxu hpu E)
    (reflectedDivided_growth_eq_physical α C D x y s hC hD hx hs' hxu hpu E)
  rw [abs_le]
  constructor <;> linarith

/-- Uniform real Lyapunov response from guarded waves, on every
fixed compact inner interval `|X|≤a<1`. -/
theorem lyapunov_uniform_of_graph (α : ℝ) (hα : Irrational α)
    (n m : ℤ) (hh : 0 < m.natAbs) (C D x y : ℝ) (hC : 0 < C)
    (hD : |D| ≤ C) (hx : |x| ≤ C+D)
    (u v : ℂ) (hxu : u+v = (x : ℂ)) (hpu : u*v = ((C*D : ℝ) : ℂ))
    (hN₀ : 0 < (n : ℝ)+(m : ℝ)*α) (hN₁ : (n : ℝ)+(m : ℝ)*α < 1)
    (hA : leadingAmplitude α n m C D x y ≠ 0)
    (e t : ℝ → ℝ)
    (he : e 0 = rowFreeEnergy (Real.pi*α) (1-n) m.natAbs C 0) (ht : t 0 = 0)
    (heA : AnalyticAt ℝ e 0) (htA : AnalyticAt ℝ t 0)
    (htuned : ∀ᶠ s in 𝓝 0,
      let B := effectivePair α C y s (t s) (1-n) m.natAbs u v (e s)
      B 0 0 = (e s : ℂ) ∧ B 1 1 = (e s : ℂ))
    (aMax : ℝ) (ha : 0 ≤ aMax) (ha₁ : aMax < 1) :
    let h := m.natAbs
    let vel := responseVelocity α C n m
    let A := leadingAmplitude α n m C D x y
    ∃ K ≥ 0, ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ X : ℝ, |X| ≤ aMax →
      let μ := |A| *s^h
      let E := e s+μ*X
      |physicalDividedLyapunov α C D x y s (E : ℂ) -
        μ/vel*Real.sqrt (1-X^2)| ≤ K*s^(h+1) := by
  intro h vel A
  let R := 1-n
  let w := Real.pi*α
  let k := Real.pi*(1-((n : ℝ)+(m : ℝ)*α))
  let vStar := 2*C*Real.sin k
  let ε := A / |A|
  let Ymin := Real.sqrt (1-aMax^2)
  let D₀ := 2*Ymin*Real.sin k
  let b₀ := |A| *Ymin/vStar
  have hv : 0 < vStar := (responseActual_order_speed α C n m hC hh hN₀ hN₁).1
  have hvel : vel = vStar := growth_velocity_eq α C n m hC hh hN₀ hN₁
  have hsin : 0 < Real.sin k := pos_of_mul_pos_right hv (show 0 ≤ 2*C by positivity)
  have hYmin : 0 < Ymin := (waveMargin_sqrt_bounds ha ha₁ (show |(0 : ℝ)| ≤ aMax by simpa)).1
  have hD₀ : 0 < D₀ := by dsimp [D₀]; positivity
  have hb₀ : 0 < b₀ := by dsimp [b₀]; exact div_pos (mul_pos (abs_pos.mpr hA) hYmin) hv
  have hεn : ‖(ε : ℂ)‖ = 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    simp [ε, abs_div, show A ≠ 0 from hA]
  obtain ⟨Mt,hMt,hT⟩ := actualCrossing_graph_quadratic α hα C y hC.ne' (1-n)
    m.natAbs hh u v e t he ht heA htA htuned
  have hTquad : ∀ᶠ s : ℝ in 𝓝 0, |t s| ≤ Mt*s^2 :=
    hT.mono fun s hs => by simpa only [sq_abs] using hs.2
  obtain ⟨P,F,hP,hF,hW⟩ :=
    common_waves_uniform_of_graph α hα n m hh C D x y hC u v hxu hpu
      hN₀ hN₁ hA e t he ht heA htA htuned 1 le_rfl
  obtain ⟨C₁,C₂,hC₁,hC₂,hdet⟩ := eventual_chart_det α hα n m hh
    C D x y hC u v hxu hpu hN₀ hN₁ hA e t he ht heA htA htuned
  let B := |A|/vStar
  let Z := 2*(Mt+B)
  have hB : 0 < B := div_pos (abs_pos.mpr hA) hv
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  obtain ⟨K,H,hK,hH,hScale⟩ := responseGrowth_scales
    (h := h) (P := P) (Z := Z) (F := F) (M₀ := 3) (D := D₀) (βmin := C/4) (b₀ := b₀)
    hP hZ hF (by norm_num) hD₀ (by positivity) hb₀
  have hSmall : ∀ᶠ s : ℝ in 𝓝[>] 0, (Mt+B)*s ≤ 1 := by
    have hc : Continuous (fun s : ℝ => (Mt+B)*s) := by fun_prop
    have hlim : Tendsto (fun s : ℝ => (Mt+B)*s) (𝓝 0) (𝓝 0) := by
      simpa only [mul_zero] using (hc.continuousAt (x := (0 : ℝ))).tendsto
    exact (hlim.eventually (eventually_le_nhds zero_lt_one)).filter_mono nhdsWithin_le_nhds
  have hHalf : ∀ᶠ s : ℝ in 𝓝[>] 0, s ≤ 1/2 :=
    (eventually_le_nhds (show (0 : ℝ) < 1/2 by norm_num)).filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  have hDsmall : ∀ᶠ s in 𝓝[>] (0 : ℝ), C₁*s+C₂*(|A| *s^h) ≤ 2*Real.sin k := by
    have hc : Continuous (fun s : ℝ => C₁*s+C₂*(|A| *s^h)) := by fun_prop
    have ht : Tendsto (fun s : ℝ => C₁*s+C₂*(|A| *s^h)) (𝓝 (0 : ℝ)) (𝓝 0) := by
      have hh' : h ≠ 0 := Nat.ne_of_gt hh
      simpa only [zero_pow hh',mul_zero,add_zero] using (hc.continuousAt (x := (0 : ℝ))).tendsto
    exact (ht.eventually (eventually_le_nhds (by positivity : 0 < 2*Real.sin k))).filter_mono nhdsWithin_le_nhds
  refine ⟨4*H,by positivity,?_⟩
  filter_upwards [hpos,hHalf,hSmall,hScale,hTquad.filter_mono nhdsWithin_le_nhds,hW,hdet,hDsmall] with
    s hs hsHalf hsSmall hsScale hsT hsW hsDet hsD
  intro X hX
  let Y := Real.sqrt (1-X^2)
  let μ := |A| *s^h
  let E := (e s : ℂ)+(μ : ℂ)*(X : ℂ)
  let tm := responseOffset (t s) μ vStar (Y : ℂ) false
  let tp := responseOffset (t s) μ vStar (Y : ℂ) true
  let a := complexCarrier tm 1
  let d := complexCarrier tp 1
  let b := μ*Y/vStar
  obtain ⟨-,hYminY,hY₁,hXY⟩ := waveMargin_sqrt_bounds ha ha₁ hX
  have hY : 0 ≤ Y := Real.sqrt_nonneg _
  have hXs : ‖(X : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact hX.trans ha₁.le
  have hYs : ‖(Y : ℂ)‖ ≤ 1 := by rwa [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hY]
  have hμ : 0 ≤ μ := by dsimp [μ]; positivity
  have hb : 0 ≤ b := div_nonneg (mul_nonneg hμ hY) hv.le
  have hbLo : b₀*s^h ≤ b := by
    have hy := mul_le_mul_of_nonneg_left hYminY hμ
    calc
      _ = μ*Ymin/vStar := by dsimp [b₀, μ]; ring
      _ ≤ _ := div_le_div_of_nonneg_right hy hv.le
  have hs₁ : s ≤ 1 := by linarith
  have hq : s^h ≤ s := by
    simpa only [pow_one] using pow_le_pow_of_le_one hs.le hs₁ (show 1 ≤ h by omega)
  have hq₂ : s^2 ≤ s := by nlinarith
  have hbUp : b ≤ B*s := by
    calc
      _ ≤ μ*1/vStar := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hY₁ hμ) hv.le
      _ = B*s^h := by dsimp [μ,B]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hq hB.le
  have htUp : |t s| ≤ Mt*s := hsT.trans (mul_le_mul_of_nonneg_left hq₂ hMt)
  have htb : |t s|+|b| ≤ (Mt+B)*s := by rw [abs_of_nonneg hb]; linarith
  obtain ⟨ha₀,hd₀,ha,hd,hza,hzd⟩ := responseGrowth_offsets (t s) μ vStar Y (htb.trans hsSmall)
  have hza' : ‖a⁻¹-1‖ ≤ Z*s := hza.trans (by dsimp [Z]; linarith)
  have hzd' : ‖d⁻¹-1‖ ≤ Z*s := hzd.trans (by dsimp [Z]; linarith)
  let M := 1+‖(X : ℂ)‖+‖(Y : ℂ)‖
  let η := P*s
  let ζ := Z*s
  let err := η+ζ*(M+η)
  obtain ⟨_,hCap,hErr,hSmall',hCone⟩ := hsScale M b (by dsimp [M]; positivity)
    (by dsimp [M]; linarith) hbLo
  have hCap' : max 1 (max (8*(M+err)) (16*(M+err)/D₀)) ≤ K := hCap
  have hH' : 0 ≤ H*s^(h+1) := by positivity
  obtain ⟨iPlus,iMinus,hi,hOrd,hsW'⟩ := hsW
  have hResult := growth_of_exact_inverse α C D x y s u v E
    hC hD hx hs.le hsHalf hxu hpu a d b (F*s^(h+1)) K (H*s^(h+1))
    (by positivity) ha₀ hd₀ ha hd hK hH' hSmall' hCone hErr
  have hFinal := hResult (by
    intro φ
    let rm := responseRatio (X : ℂ) (Y : ℂ) (ε : ℂ) false
    let rp := responseRatio (X : ℂ) (Y : ℂ) (ε : ℂ) true
    let fm := responseLiftCoefficients w C s y φ R h u v (t s : ℂ) E rm iPlus iMinus
    let fp := responseLiftCoefficients w C s y φ R h u v (t s : ℂ) E rp iPlus iMinus
    let Wm (j : ℤ) := harmonicWave w R h tm j fm
    let Wp (j : ℤ) := harmonicWave w R h tp j fp
    let U (j : ℤ) := Wm j / complexCarrier tm j
    let V (j : ℤ) := Wp j / complexCarrier tp j
    let ρ := Reflection.phase ((m : ℝ)*φ)
    let β := fun j => bondAt α C s φ u v j
    let vRow := fun j => eastwardSiteEnergy α (restoringHops C D x y s) (φ : 𝕋) j
    have hm := hsW' (X : ℂ) (Y : ℂ) φ false hXs hYs hXY
    have hp := hsW' (X : ℂ) (Y : ℂ) φ true hXs hYs hXY
    have hρ : ‖ρ‖ = 1 := phase_norm _
    have hprofile (r : ℂ) (j : ℤ) : ‖responseCarrier k ρ r j‖ ≤ 1+‖r‖ := by
      unfold responseCarrier
      apply (norm_add_le _ _).trans
      simp only [norm_mul,hρ,phase_norm,one_mul,mul_one,le_refl]
    have hratio : ‖rm‖ ≤ ‖(X : ℂ)‖+‖(Y : ℂ)‖ ∧ ‖rp‖ ≤ ‖(X : ℂ)‖+‖(Y : ℂ)‖ := by
      constructor
      · dsimp [rm,responseRatio]
        rw [norm_mul,hεn,one_mul]
        simpa only [norm_mul,Complex.norm_I,one_mul] using norm_sub_le (X : ℂ) (Complex.I*(Y : ℂ))
      · dsimp [rp,responseRatio]
        rw [norm_mul,hεn,one_mul]
        simpa only [norm_mul,Complex.norm_I,one_mul] using norm_add_le (X : ℂ) (Complex.I*(Y : ℂ))
    have hU (j : ℤ) : ‖U j‖ ≤ M+η := by
      calc
        _ ≤ ‖U j-responseCarrier k ρ rm j‖+‖responseCarrier k ρ rm j‖ := by
          simpa only [sub_add_cancel] using
            norm_add_le (U j-responseCarrier k ρ rm j) (responseCarrier k ρ rm j)
        _ ≤ _ := by
          have hprof := (hprofile rm j).trans (add_le_add_right hratio.1 1)
          have hw := (hm j).1
          change ‖U j-responseCarrier k ρ rm j‖ ≤ η at hw
          exact (add_le_add hw hprof).trans_eq (by dsimp [M]; ring)
    have hV (j : ℤ) : ‖V j‖ ≤ M+η := by
      calc
        _ ≤ ‖V j-responseCarrier k ρ rp j‖+‖responseCarrier k ρ rp j‖ := by
          simpa only [sub_add_cancel] using
            norm_add_le (V j-responseCarrier k ρ rp j) (responseCarrier k ρ rp j)
        _ ≤ _ := by
          have hprof := (hprofile rp j).trans (add_le_add_right hratio.2 1)
          have hw := (hp j).1
          change ‖V j-responseCarrier k ρ rp j‖ ≤ η at hw
          exact (add_le_add hw hprof).trans_eq (by dsimp [M]; ring)
    have hprev (p z : ℂ) (hp : ‖p-1‖ ≤ ζ) (hz : ‖z‖ ≤ M+η) : ‖p*z‖ ≤ M+err := by
      have hnorm : ‖p‖ ≤ 1+ζ := by
        calc
          _ ≤ ‖p-1‖+‖(1 : ℂ)‖ := by simpa only [sub_add_cancel] using norm_add_le (p-1) (1 : ℂ)
          _ ≤ _ := by rw [norm_one]; linarith only [hp]
      rw [norm_mul]
      calc
        _ ≤ (1+ζ)*(M+η) := mul_le_mul hnorm hz (norm_nonneg _) (by dsimp [ζ]; positivity)
        _ = M+err := by dsimp [err]; ring
    have hD (j : ℤ) : D₀ ≤ ‖(normalizedResponseBasis U V a d j).det‖ := by
      have hd := hsDet X Y (hX.trans ha₁.le) hY hY₁ iPlus iMinus hi hOrd φ j
      apply le_trans _ hd
      rw [abs_of_pos hsin]
      have hS : 2*Real.sin k ≤ 4*Real.sin k-C₁*s-C₂*μ := by
        dsimp only [μ]
        linarith only [hsD]
      calc
        D₀ ≤ Y*(2*Real.sin k) := by
          dsimp only [D₀]
          nlinarith only [mul_le_mul_of_nonneg_right hYminY hsin.le]
        _ ≤ _ := mul_le_mul_of_nonneg_left hS hY
    have hmat (j : ℤ) : ∃ Q : M₂,
        normalizedResponseBasis U V a d j*Q = 1 ∧
        Q*normalizedResponseBasis U V a d j = 1 ∧
        ‖normalizedResponseBasis U V a d j‖ ≤ K ∧ ‖Q‖ ≤ K := by
      have hentry (i l : Fin 2) : ‖normalizedResponseBasis U V a d j i l‖ ≤ M+err := by
        have hηerr : M+η ≤ M+err := by
          have hnonneg : 0 ≤ ζ*(M+η) := by dsimp [ζ,M,η]; positivity
          dsimp only [err]
          linarith only [hnonneg]
        fin_cases i <;> fin_cases l
        · exact (hU j).trans hηerr
        · exact (hV j).trans hηerr
        · exact hprev _ _ hza' (hU _)
        · exact hprev _ _ hzd' (hV _)
      obtain ⟨Q,hPQ,hQP,hP,hQ⟩ := matrix_inverse_from_det _ (M+err) D₀
        (by dsimp [M,err,η,ζ]; positivity) hD₀ (hD j) hentry
      exact ⟨Q,hPQ,hQP,hP.trans ((le_max_left _ _).trans ((le_max_right _ _).trans hCap')),
        hQ.trans ((le_max_right _ _).trans ((le_max_right _ _).trans hCap'))⟩
    refine ⟨U,V,hmat,?_,?_⟩
    · intro j
      have hh := response_demodulated_stencil β vRow E tm Wm j
      exact hh ▸ (hm j).2
    · intro j
      have hh := response_demodulated_stencil β vRow E tp Wp j
      exact hh ▸ (hp j).2)
  change |physicalDividedLyapunov α C D x y s (↑(e s+μ*X)) - μ/vel*Y| ≤ 4*H*s^(h+1)
  rw [hvel]
  have he : (↑(e s+μ*X) : ℂ) = E := by dsimp [E]; push_cast; rfl
  have hb' : μ/vStar*Y = b := by dsimp [b]; ring
  simpa only [he,hb',mul_assoc] using hFinal

theorem uniformRealLyapunovResponse : UniformRealLyapunovResponse := by
  intro α hα n m hh C D x y hC hD hx _ u v hxu hpu
  dsimp only
  intro hN₀ hN₁ hA e t he ht heA htA htuned
  obtain ⟨K,hK,h⟩ := lyapunov_uniform_of_graph α hα n m hh C D x y
    hC hD hx u v hxu hpu hN₀ hN₁ hA e t he ht heA htA htuned (1/2) (by norm_num) (by norm_num)
  exact ⟨K,hK,h.mono fun s hs X hX => hs X (abs_le.mpr hX)⟩

end ExtendedHarper
