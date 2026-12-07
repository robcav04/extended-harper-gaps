import ExtendedHarper.JMRegularTrace

/-! Avila's rational trace separation persists uniformly along
analytic perturbations in a common strip. -/

noncomputable section
namespace ExtendedHarper
open Set Filter Topology MeasureTheory Real
open scoped Matrix Matrix.Norms.L2Operator
local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)
local notation "M₂" => TransferMatrix

private theorem jmFamilyAnalyticPeriodTrace_real {A : ℂ → M₂} {Ac : JacobiCocycle}
    (hreal : ∀ x : ℝ, Ac x = A x) (p : ℤ) (q : ℕ) (x : ℝ) :
    Matrix.trace (jacobiCocycleProduct Ac (longitudinalRotation (rationalFlux p q) 1) q
      (x : PhaseCircle)) = jmAnalyticPeriodTrace A p q x := by
  unfold jmAnalyticPeriodTrace
  rw [jacobiCocycleProduct_eq_analyticDetOrbitProduct]
  congr 1
  have hphase (n : ℕ) : (x : PhaseCircle) +
      n • longitudinalRotation (rationalFlux p q) 1 =
      (↑(x + (n : ℝ) * (PhasePeriod * rationalFlux p q)) : PhaseCircle) := by
    unfold longitudinalRotation
    rw [← QuotientAddGroup.mk_nsmul, ← QuotientAddGroup.mk_add]
    simp [PhasePeriod, nsmul_eq_mul]
  have hprod (m : ℕ) :
      analyticDetOrbitProduct Ac (fun j => (x : PhaseCircle) +
        j • longitudinalRotation (rationalFlux p q) 1) m =
      analyticDetOrbitProduct A
        (fun n : ℕ => (x : ℂ) + ((n : ℝ) * (PhasePeriod * rationalFlux p q) : ℝ)) m := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [analyticDetOrbitProduct, analyticDetOrbitProduct, ih]
      rw [hphase, hreal, Complex.ofReal_add]
  exact hprod q

/-- With the same analytic-strip entry bound, the Fourier cutoff and
error constant are independent of the particular cocycle. -/
theorem jm_family_rational_trace_truncation_exp
    {a b B ρ : ℝ} (hb : b < a) (_hb₀ : 0 ≤ b) (hρ : 0 < ρ) (hB₀ : 0 ≤ B) :
    ∃ K : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ (A : ℂ → TransferMatrix) (Ac : JacobiCocycle),
      (∀ i j, DifferentiableOn ℂ (fun z => A z i j) {z : ℂ | |z.im| ≤ a}) →
      Function.Periodic A (PhasePeriod : ℂ) →
      (∀ z : ℂ, |z.im| ≤ a → ∀ i j, ‖A z i j‖ ≤ B) →
      (∀ x : ℝ, Ac x = A x) →
      ∀ (p : ℤ) (q : ℕ), 0 < q →
      Int.gcd (q : ℤ) p = 1 → ∀ (x y : ℝ), |y| ≤ b →
      let f := fun φ => Matrix.trace (jacobiCocycleProduct Ac
        (longitudinalRotation (rationalFlux p q) 1) q φ)
      ‖jmAnalyticPeriodTrace A p q ((x : ℂ) + (y : ℂ) * Complex.I) -
        ∑ n ∈ jmRationalFrequencyWindow q K,
          (Complex.exp (-(n : ℂ) * y) * fourierCoeff f n) * fourier n (x : PhaseCircle)‖ ≤
        C * ρ^q := by
  let r := Real.exp (-(a-b))
  have hr : 0 < r := Real.exp_pos _
  have hr₁ : r < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (sub_pos.mpr hb))
  let D := max (2*B) 1
  have hD : 0 < D := zero_lt_one.trans_le (le_max_right _ _)
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (div_pos hρ hD) hr₁
  have hDK : D * r^(K+1) ≤ ρ := by
    calc
      _ = D * r^K * r := by rw [pow_succ, mul_assoc]
      _ ≤ D * r^K := mul_le_of_le_one_right (by positivity) hr₁.le
      _ ≤ ρ := by
        rw [mul_comm]
        exact ((lt_div_iff₀ hD).mp hK).le
  let C := 4/(1-r)
  have hC : 0 < C := div_pos (by norm_num) (sub_pos.mpr hr₁)
  refine ⟨K, C, hC, ?_⟩
  intro A Ac hA hper hB hreal p q hq hpq x y hy
  let ω := PhasePeriod * rationalFlux p q
  let P (z : ℂ) := analyticDetOrbitProduct A (fun n => z + ((n : ℝ) * ω : ℝ)) q
  have hentry := analytic_orbitProduct_entry_data hA hper hB hB₀ ω q
  have hF : DifferentiableOn ℂ (jmAnalyticPeriodTrace A p q) {z : ℂ | |z.im| ≤ a} := by
    change DifferentiableOn ℂ (fun z => ∑ i : Fin 2, P z i i) _
    exact DifferentiableOn.fun_sum (fun i _ => (hentry i i).1)
  have hFper : Function.Periodic (jmAnalyticPeriodTrace A p q) (PhasePeriod : ℂ) := by
    intro z
    change (∑ i : Fin 2, P (z + (PhasePeriod : ℂ)) i i) = ∑ i : Fin 2, P z i i
    exact Finset.sum_congr rfl (fun i _ => (hentry i i).2.1 z)
  have hFbound (z : ℂ) (hz : |z.im| ≤ a) : ‖jmAnalyticPeriodTrace A p q z‖ ≤ 2*(2*B)^q := by
    change ‖∑ i : Fin 2, P z i i‖ ≤ _
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
      (g := fun _ : Fin 2 => (2*B)^q) fun i _ => (hentry i i).2.2 z hz).trans_eq ?_)
    simp [nsmul_eq_mul]
  have h := jm_strip_rational_fourierTruncation hb hF hFper
    (jmFamilyAnalyticPeriodTrace_real hreal p q) hFbound hq
    (jacobiCocycleProduct_rational_trace_periodic Ac p q hq hpq) K x y hy
  refine h.trans ?_
  change 2 * (2 * (2*B)^q) * r^((K+1)*q) / (1-r) ≤ C * ρ^q
  calc
    _ = C * ((2*B) * r^(K+1))^q := by dsimp only [C]; rw [pow_mul, mul_pow]; ring
    _ ≤ C * (D * r^(K+1))^q := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) _)
      hC.le
    _ ≤ C * ρ^q := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hDK _) hC.le

private theorem jmFamilyTrace_eq_shiftProduct
    (A : ℂ → TransferMatrix) (p : ℤ) (q : ℕ) (z : ℂ) :
    jmAnalyticPeriodTrace A p q z = (analyticShiftProduct A (PhasePeriod*rationalFlux p q) q z).trace := by
  unfold jmAnalyticPeriodTrace
  congr 1
  generalize PhasePeriod * rationalFlux p q = ω
  induction q with
  | zero => rfl
  | succ q ih => rw [analyticDetOrbitProduct, analyticShiftProduct, ih]

private theorem jmFamilyTraceMean_radius {l r : ℝ} {A : ℂ → TransferMatrix}
    (hA : AnalyticOnNhd ℂ A (analyticDetStrip l r))
    (hper : ∀ z ∈ analyticDetStrip l r, A (z+(PhasePeriod : ℂ)) = A z)
    (hd : ∀ z ∈ analyticDetStrip l r, (A z).det = 1)
    (p : ℤ) (q : ℕ) (hq : 0 < q) {y : ℝ} (hy : y ∈ Ioo l r)
    (f : PhaseCircle → ℂ)
    (hf : ∀ x : ℝ, f x = jmAnalyticPeriodTrace A p q ((x : ℂ)+(y : ℂ)*Complex.I)) :
    |analyticShiftLyapunov A (PhasePeriod*rationalFlux p q) y hper -
      (∫ φ : PhaseCircle, log⁺ ‖f φ‖ ∂μ₀)/(q : ℝ)| ≤ log 2 / (q : ℝ) := by
  let B := analyticShiftCircleTransfer A y hy hper
  let ω := PhasePeriod*rationalFlux p q
  have hrotation : (ω : PhaseCircle) = longitudinalRotation (rationalFlux p q) 1 := by
    simp [ω, PhasePeriod, longitudinalRotation]
  have hω := hrotation ▸ (rationalRotation_period p q hq)
  have hdB (φ : PhaseCircle) : (B φ).det = 1 := by
    obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective φ
    rw [show B (t : PhaseCircle) = A ((t : ℂ)+(y : ℂ)*Complex.I) from
      analyticShiftCircleTransfer_repr A y hy hper t]
    exact hd _ (by simpa [analyticDetStrip, Complex.mul_im] using hy)
  have hn : ∃ z ∈ analyticDetStrip l r, (A z).det ≠ 0 := by
    refine ⟨(y : ℂ)*Complex.I, ?_, ?_⟩
    · simpa [analyticDetStrip, Complex.mul_im] using hy
    · rw [hd _ (by simpa [analyticDetStrip, Complex.mul_im] using hy)]
      exact one_ne_zero
  have hL := analyticShiftLyapunov_tendsto hA hn ω hy hper
  have h := jm_periodicLyapunov_sub_trace_mean_le B (ω : PhaseCircle) q hq hω
    (analyticShiftCircleTransfer_continuous hA hy hper) hdB _ hL
  have htrace (φ : PhaseCircle) : (jacobiCocycleProduct B (ω : PhaseCircle) q φ).trace = f φ := by
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective φ
    rw [analyticShiftProduct_repr hper ω hy q x, hf x, jmFamilyTrace_eq_shiftProduct]
  simpa only [htrace, div_eq_inv_mul] using h

/-- Three rational Lyapunov limits and a uniform wider-strip bound suffice
for separation even when the analytic matrix varies with the approximant. -/
theorem jm_regular_sl2_rationalFamily_separation {l r a b d B : ℝ}
    (hla : l < -a) (har : a < r) (hab : b < a) (hd : 0 ≤ d) (hbd : d < b)
    (A : ℕ → ℂ → TransferMatrix)
    (hA : ∀ n, AnalyticOnNhd ℂ (A n) (analyticDetStrip l r))
    (hper : ∀ n, Function.Periodic (A n) (PhasePeriod : ℂ))
    (hdet : ∀ n z, z ∈ analyticDetStrip l r → (A n z).det = 1)
    (hB₀ : 0 ≤ B)
    (hB : ∀ n z, |z.im| ≤ a → ∀ i j, ‖A n z i j‖ ≤ B)
    (α : ℝ) (j : ℤ) (hpos : |(j : ℝ)| *d < α)
    (p : ℕ → ℤ) (q : ℕ → ℕ) (hq : ∀ n, 0 < q n)
    (hred : ∀ n, Int.gcd (q n : ℤ) (p n) = 1) (hqtop : Tendsto q atTop atTop)
    (hL : ∀ y ∈ ({-b,0,b} : Finset ℝ),
      Tendsto (fun n => analyticShiftLyapunov (l := l) (r := r) (A n)
        (PhasePeriod*rationalFlux (p n) (q n)) y (fun z _ => hper n z))
        atTop (𝓝 (α + (j : ℝ)*y))) :
    ∀ᶠ n in atTop, ∀ x y : ℝ, |y| ≤ d →
      2 < ‖jmAnalyticPeriodTrace (A n) (p n) (q n) ((x : ℂ)+(y : ℂ)*Complex.I)‖ ∧
      (jmAnalyticPeriodTrace (A n) (p n) (q n) ((x : ℂ)+(y : ℂ)*Complex.I))^2 - 4 ≠ 0 := by
  have hb : 0 ≤ b := hd.trans hbd.le
  have ha : 0 ≤ a := hb.trans hab.le
  have hwide (z : ℂ) (hz : |z.im| ≤ a) : z ∈ analyticDetStrip l r :=
    ⟨hla.trans_le (abs_le.mp hz).1, (abs_le.mp hz).2.trans_lt har⟩
  have hStrip (y : ℝ) (hy : |y| ≤ b) : y ∈ Ioo l r := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp hy
    exact ⟨by linarith, by linarith⟩
  let hp (n : ℕ) (z : ℂ) (_ : z ∈ analyticDetStrip l r) := hper n z
  have hzero : (0 : ℝ) ∈ Ioo l r := hStrip 0 (by simpa using hb)
  let Ac (n : ℕ) := analyticShiftCircleTransfer (A n) 0 hzero (hp n)
  have hentry (n : ℕ) (i j : Fin 2) :
      DifferentiableOn ℂ (fun z => A n z i j) {z : ℂ | |z.im| ≤ a} := by
    let lin : TransferMatrix →ₗ[ℂ] ℂ :=
      ⟨⟨fun M => M i j, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    let ev : TransferMatrix →L[ℂ] ℂ := ⟨lin, lin.continuous_of_finiteDimensional⟩
    exact ev.differentiable.comp_differentiableOn ((hA n).differentiableOn.mono hwide)
  have hreal (n : ℕ) (t : ℝ) : Ac n t = A n t := by simp [Ac, analyticShiftCircleTransfer_repr]
  obtain ⟨K,C,hC,happrox⟩ := jm_family_rational_trace_truncation_exp hab hb
    (show (0 : ℝ) < 1 by norm_num) hB₀
  let c (n : ℕ) (k : ℤ) := fourierCoeff
    (fun φ => Matrix.trace (jacobiCocycleProduct (Ac n)
      (longitudinalRotation (rationalFlux (p n) (q n)) 1) (q n) φ)) (k*(q n : ℤ))
  have happrox' (n : ℕ) (x y : ℝ) (hy : |y| ≤ b) :
      ‖jmAnalyticPeriodTrace (A n) (p n) (q n) ((x : ℂ)+(y : ℂ)*Complex.I) -
        jmLaurentOnCircle (q n) K (jmLaurentShiftCoeff (q n) (c n) y) (x : PhaseCircle)‖ ≤ C := by
    let f (φ : PhaseCircle) := Matrix.trace (jacobiCocycleProduct (Ac n)
      (longitudinalRotation (rationalFlux (p n) (q n)) 1) (q n) φ)
    let d' (m : ℤ) := Complex.exp (-(m : ℂ)*(y : ℂ)) * fourierCoeff f m
    change ‖jmAnalyticPeriodTrace (A n) (p n) (q n) ((x : ℂ)+(y : ℂ)*Complex.I) -
      jmLaurentOnCircle (q n) K (fun k => d' (k*(q n : ℤ))) (x : PhaseCircle)‖ ≤ C
    rw [jmLaurentOnCircle_eq_rational_sum (q n) K (hq n) d']
    simpa only [one_pow, mul_one, d', f] using happrox (A n) (Ac n) (hentry n) (hper n) (hB n) (hreal n) (p n) (q n) (hq n) (hred n) x y hy
  refine jm_eventually_regular_periodTrace_discriminant_ne_zero A p q hqtop K c α j
    hd hbd hpos ?_ (Eventually.of_forall fun n x y hy => happrox' n x y (hy.trans hbd.le))
  intro y hy
  have hyb : |y| ≤ b := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with h | h | h
    · rw [h, abs_neg, abs_of_nonneg hb]
    · rw [h, abs_zero]; exact hb
    · rw [h, abs_of_nonneg hb]
  have hrat := hL y hy
  let err : ℕ → ℝ := fun n =>
    (C + (2*K : ℝ)*log 2 + log ((2*K : ℝ)+1) + log 2)/(q n : ℝ)
  have herr : Tendsto err atTop (𝓝 0) := by
    dsimp [err]
    simp only [div_eq_mul_inv]
    simpa only [mul_zero, Function.comp_apply] using
      ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hqtop).const_mul
        (C + (2*K : ℝ)*log 2 + log ((2*K : ℝ)+1) + log 2)
  apply hrat.congr_dist
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) herr
  let T := jmAnalyticPeriodTrace (A n) (p n) (q n)
  let ξ := PhasePeriod * rationalFlux (p n) (q n)
  let f (φ : PhaseCircle) := Matrix.trace (jacobiCocycleProduct
    (analyticShiftCircleTransfer (A n) y (hStrip y hyb) (hp n)) (ξ : PhaseCircle) (q n) φ)
  have hf (t : ℝ) : f t = T ((t : ℂ)+(y : ℂ)*Complex.I) := by
    unfold f T
    rw [analyticShiftProduct_repr, jmFamilyTrace_eq_shiftProduct]
  have hfc : Continuous f :=
    (continuous_jacobiCocycleProduct (analyticShiftCircleTransfer_continuous (hA n) (hStrip y hyb) (hp n))
      (ξ : PhaseCircle) (q n)).matrix_trace
  have hE := jmLaurentAffineEnvelope_approx hfc (q n) K (hq n) (c n) y (ε := C) (by
    intro φ
    obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective φ
    rw [hf t]
    exact happrox' n t y hyb)
  have hR := jmFamilyTraceMean_radius (hA n) (hp n) (hdet n) (p n) (q n) (hq n) (hStrip y hyb) f hf
  rw [Real.dist_eq, abs_sub_comm]
  have ha₁ : 0 ≤ (2*K : ℝ)*log 2 := by positivity
  have ha₂ : 0 ≤ log ((2*K : ℝ)+1) := log_nonneg (le_add_of_nonneg_left (by positivity))
  have h₁ : (C + (2*K : ℝ)*log 2 + log 2) / (q n : ℝ) ≤ err n :=
    div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  have h₂ : (C + log ((2*K : ℝ)+1) + log 2) / (q n : ℝ) ≤ err n :=
    div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  rw [add_div] at h₁ h₂
  exact abs_le.mpr ⟨by linarith [hE.2, (abs_le.mp hR).2],
    by linarith [hE.1, (abs_le.mp hR).1]⟩

set_option maxHeartbeats 1000000 in
/-- Joint fixed-strip continuity supplies the three Lyapunov limits for
a genuinely perturbed sequence; it is not a fixed-cocycle approximation. -/
theorem jm_regular_sl2_rationalPerturbation_separation {P : Type*} [TopologicalSpace P]
    {l r a b d B : ℝ}
    (hla : l < -a) (har : a < r) (hab : b < a) (hd : 0 ≤ d) (hbd : d < b)
    (A : P → ℂ → TransferMatrix) (freq : P → ℝ) (u : ℕ → P) (u₀ : P)
    (hu : Tendsto u atTop (𝓝 u₀)) (hf : Continuous freq) (hirr : Irrational (freq u₀))
    (hcont : ContinuousOn (Function.uncurry A) (univ ×ˢ analyticDetStrip l r))
    (hA : ∀ u, AnalyticOnNhd ℂ (A u) (analyticDetStrip l r))
    (hper : ∀ u, Function.Periodic (A u) (PhasePeriod : ℂ))
    (hdet : ∀ u z, z ∈ analyticDetStrip l r → (A u z).det = 1)
    (hB₀ : 0 ≤ B)
    (hB : ∀ n z, |z.im| ≤ a → ∀ i j, ‖A (u n) z i j‖ ≤ B)
    (L₀ : ℝ) (j : ℤ) (hpos : |(j : ℝ)| *d < L₀)
    (haff : ∀ y ∈ ({-b,0,b} : Finset ℝ),
      analyticShiftLyapunov (l := l) (r := r) (A u₀) (PhasePeriod*freq u₀) y
        (fun z _ => hper u₀ z) = L₀ + (j : ℝ)*y)
    (p : ℕ → ℤ) (q : ℕ → ℕ) (hq : ∀ n, 0 < q n)
    (hred : ∀ n, Int.gcd (q n : ℤ) (p n) = 1) (hqtop : Tendsto q atTop atTop)
    (hfreq : ∀ n, freq (u n) = rationalFlux (p n) (q n)) :
    ∀ᶠ n in atTop, ∀ x y : ℝ, |y| ≤ d →
      2 < ‖jmAnalyticPeriodTrace (A (u n)) (p n) (q n) ((x : ℂ)+(y : ℂ)*Complex.I)‖ ∧
      (jmAnalyticPeriodTrace (A (u n)) (p n) (q n) ((x : ℂ)+(y : ℂ)*Complex.I))^2 - 4 ≠ 0 := by
  apply jm_regular_sl2_rationalFamily_separation hla har hab hd hbd (fun n => A (u n))
    (fun n => hA _) (fun n => hper _) (fun n => hdet _) hB₀ hB L₀ j hpos p q hq hred hqtop
  intro y hy
  have hb : 0 ≤ b := hd.trans hbd.le
  have hyb : |y| ≤ b := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with h | h | h
    · rw [h, abs_neg, abs_of_nonneg hb]
    · rw [h, abs_zero]; exact hb
    · rw [h, abs_of_nonneg hb]
  have hStrip : y ∈ Ioo l r := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp hyb
    exact ⟨by linarith, by linarith⟩
  have hdet' (t : ℝ) : (A u₀ ((t : ℂ)+(y : ℂ)*Complex.I)).det ≠ 0 := by
    rw [hdet]
    · exact one_ne_zero
    · simpa [analyticDetStrip, Complex.mul_im] using hStrip
  have hc := analyticShiftLyapunov_continuousAt_nonsingular A freq u₀ hirr hcont hf hA
    (fun u z _ => hper u z) hStrip hdet'
  have ht := hc.tendsto.comp hu
  rw [haff y hy] at ht
  have htf : Tendsto (fun n => analyticShiftLyapunov (l := l) (r := r) (A (u n))
      (PhasePeriod*freq (u n)) y (fun z _ => hper (u n) z)) atTop (𝓝 (L₀+(j : ℝ)*y)) := ht
  simpa only [hfreq] using htf

end ExtendedHarper
