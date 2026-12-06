import ExtendedHarper.AvalancheMean
import ExtendedHarper.CocycleOneStep

/-! One integrated scale step of the Bourgain–Jitomirskaya induction.
The assumptions use determinant modulus one, in which normalization
the physical shifted large-deviation bound is available. -/

noncomputable section
namespace ExtendedHarper
open MeasureTheory Set Filter
open scoped Matrix Matrix.Norms.L2Operator
local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)
set_option maxHeartbeats 1500000

def finiteGrowth (A : JacobiCocycle) (ω : AddCircle PhasePeriod) (N : ℕ) : ℝ :=
  jacobiCocycleLogMean A ω N / N

def pointGrowth (A : JacobiCocycle) (ω : AddCircle PhasePeriod) (N : ℕ)
    (φ : AddCircle PhasePeriod) : ℝ :=
  Real.log ‖jacobiCocycleProduct A ω N φ‖ / N

def badGrowth (A : JacobiCocycle) (ω : AddCircle PhasePeriod) (N : ℕ) (κ : ℝ) :
    Set (AddCircle PhasePeriod) :=
  {φ | κ ≤ |pointGrowth A ω N φ - finiteGrowth A ω N|}

theorem norm_det_cocycleProduct_one (A : JacobiCocycle) (ω : AddCircle PhasePeriod)
    (hdet : ∀ φ, ‖(A φ).det‖ = 1) (n : ℕ) (φ : AddCircle PhasePeriod) :
    ‖(jacobiCocycleProduct A ω n φ).det‖ = 1 := by
  simp only [jacobiCocycleProduct_det,norm_prod,hdet,Finset.prod_const_one]

theorem logNorm_detOne_product_abs (A : JacobiCocycle) (ω : AddCircle PhasePeriod)
    {K : ℝ} (hK : 2 ≤ K) (hdet : ∀ φ, ‖(A φ).det‖ = 1) (hA : ∀ φ, ‖A φ‖ ≤ K)
    (n : ℕ) (φ : AddCircle PhasePeriod) :
    |Real.log ‖jacobiCocycleProduct A ω n φ‖| ≤ (n : ℝ)*Real.log K := by
  have hKp : 0 < K := by linarith
  have hup (n : ℕ) (φ : AddCircle PhasePeriod) : ‖jacobiCocycleProduct A ω n φ‖ ≤ K^n := by
    induction n with
    | zero => simp [jacobiCocycleProduct]
    | succ n ih =>
      rw [jacobiCocycleProduct,pow_succ']
      exact (norm_mul_le _ _).trans (mul_le_mul (hA _) ih (norm_nonneg _) hKp.le)
  by_cases hn : n = 0
  · simp [hn,jacobiCocycleProduct]
  have he := norm_det_cocycleProduct_one A ω hdet n φ
  have hD : (jacobiCocycleProduct A ω n φ).det ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [he]; norm_num)
  have hpos : 0 < ‖jacobiCocycleProduct A ω n φ‖ :=
    norm_pos_iff.mpr (fun hz => hD (by rw [hz,Matrix.det_zero]))
  have hl := matrix_two_log_det_le (jacobiCocycleProduct A ω n φ) hD
  rw [he,Real.log_one] at hl
  have hh := Real.log_le_log hpos (hup n φ)
  rw [Real.log_pow] at hh
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn)
  have hkL := Real.log_nonneg (by linarith : 1 ≤ K)
  have hk₂ := Real.log_le_log (by norm_num : 0 < (2 : ℝ)) hK
  exact abs_le.mpr ⟨by linarith [mul_le_mul_of_nonneg_right hnR hkL],hh⟩

theorem finiteGrowth_detOne_abs_le (A : JacobiCocycle) (ω : AddCircle PhasePeriod)
    (hc : Continuous A) {K : ℝ} (hK : 2 ≤ K) (hdet : ∀ φ, ‖(A φ).det‖ = 1)
    (hA : ∀ φ, ‖A φ‖ ≤ K) {n : ℕ} (hn : 0 < n) :
    |finiteGrowth A ω n| ≤ Real.log K := by
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hAd (φ : AddCircle PhasePeriod) : (A φ).det ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [hdet]; norm_num)
  have ha : ∀ᵐ φ ∂μ₀, (A φ).det ≠ 0 := Eventually.of_forall hAd
  have hi : Integrable (fun φ => Real.log ‖(A φ).det‖) μ₀ := by
    simp_rw [hdet,Real.log_one]
    exact integrable_const _
  have hp := jacobiCocycleProduct_log_norm_integrable A ω hc ha hi n
  have hBound := integral_mono hp.abs (integrable_const ((n : ℝ)*Real.log K))
    (logNorm_detOne_product_abs A ω hK hdet hA n)
  have hLip := norm_integral_le_integral_norm (μ := μ₀) (fun φ => Real.log ‖jacobiCocycleProduct A ω n φ‖)
  unfold finiteGrowth jacobiCocycleLogMean
  rw [abs_div,abs_of_pos hN,div_le_iff₀ hN,mul_comm (Real.log K)]
  exact (by simpa only [Real.norm_eq_abs] using hLip :
    |∫ φ, Real.log ‖jacobiCocycleProduct A ω n φ‖ ∂μ₀| ≤ _).trans
    (by simpa [integral_const] using hBound)

private theorem determinantOne_badGrowth_measurable (A : JacobiCocycle) (ω : AddCircle PhasePeriod)
    (hc : Continuous A) (hd : ∀ φ, ‖(A φ).det‖ = 1) (N : ℕ) (κ : ℝ) :
    MeasurableSet (badGrowth A ω N κ) := by
  let P := jacobiCocycleProduct A ω N
  have hP := continuous_jacobiCocycleProduct hc ω N
  have hPn (φ : AddCircle PhasePeriod) : ‖P φ‖ ≠ 0 := by
    intro he
    have h := norm_det_cocycleProduct_one A ω hd N φ
    change ‖(P φ).det‖ = 1 at h
    simp [norm_eq_zero.mp he] at h
  have h := (((hP.norm.log hPn).div_const (N : ℝ)).sub (continuous_const (y := finiteGrowth A ω N))).abs
  exact (isClosed_le continuous_const h).measurableSet

private theorem measure_translated_bad_union (ω : AddCircle PhasePeriod) (S : Finset ℕ)
    (n : ℕ) {B : Set (AddCircle PhasePeriod)} (hB : MeasurableSet B) :
    (μ₀).real (⋃ k ∈ S, (fun φ : AddCircle PhasePeriod => φ+(k*n) • ω) ⁻¹' B) ≤
       (S.card : ℝ)*(μ₀).real B := by
  refine (measureReal_biUnion_finset_le S _).trans_eq ?_
  have he (k : ℕ) : (μ₀).real ((fun φ : AddCircle PhasePeriod => φ+(k*n) • ω) ⁻¹' B) = (μ₀).real B := by
    unfold Measure.real
    rw [(measurePreserving_add_right μ₀ ((k*n) • ω)).measure_preimage hB.nullMeasurableSet]
  simp only [he,Finset.sum_const,nsmul_eq_mul]

private theorem avalancheDefect_abs_le (A : JacobiCocycle) (ω : AddCircle PhasePeriod)
    {K : ℝ} (hK : 2 ≤ K) (hdet : ∀ φ, ‖(A φ).det‖ = 1) (hA : ∀ φ, ‖A φ‖ ≤ K)
    (N m : ℕ) (φ : AddCircle PhasePeriod) :
    |avalancheCocycleDefect A ω N m φ| ≤ 4*((m : ℝ)+1)*(N : ℝ)*Real.log K := by
  let L := Real.log K
  have hL : 0 ≤ L := Real.log_nonneg (by linarith)
  let f (k : ℕ) (ψ : AddCircle PhasePeriod) := Real.log ‖jacobiCocycleProduct A ω k ψ‖
  have h (k : ℕ) (ψ : AddCircle PhasePeriod) : |f k ψ| ≤ (k : ℝ)*L :=
    logNorm_detOne_product_abs A ω hK hdet hA k ψ
  have hs₁ : |∑ k ∈ Finset.range (m-1), f N (φ+((k+1)*N) • ω)| ≤ (m : ℝ)*((N : ℝ)*L) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _k ∈ Finset.range (m-1), (N : ℝ)*L := Finset.sum_le_sum (fun k _ => h _ _)
      _ = ((m-1 : ℕ) : ℝ)*((N : ℝ)*L) := by simp [nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) (by positivity)
  have hs₂ : |∑ k ∈ Finset.range m, f (N+N) (φ+(k*N) • ω)| ≤ (m : ℝ)*(((N : ℝ)+N)*L) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    exact (Finset.sum_le_sum (fun k _ => h _ _)).trans_eq (by simp [nsmul_eq_mul])
  change |f ((m+1)*N) φ + (∑ k ∈ Finset.range (m-1), f N (φ+((k+1)*N) • ω)) -
    ∑ k ∈ Finset.range m, f (N+N) (φ+(k*N) • ω)| ≤ _
  refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (h _ _) hs₁)) hs₂ |>.trans ?_)
  push_cast
  have hn : 0 ≤ (N : ℝ)*L := by positivity
  change _ ≤ 4*((m : ℝ)+1)*(N : ℝ)*L
  nlinarith only [hn]

#print axioms avalancheDefect_abs_le

/-- The good-phase hypotheses of the short-chain estimate follow from
the finite-scale deviation bounds at the two base scales. -/
theorem avalanche_good_bounds {A : JacobiCocycle} {ω : AddCircle PhasePeriod}
    {κ : ℝ} (hκ : 0 < κ) {N m : ℕ} (hN : 0 < N) (_hm : 0 < m)
    (hdet : ∀ φ, ‖(A φ).det‖ = 1)
    (hpos : 100*κ ≤ finiteGrowth A ω N)
    (hflat : (9/10 : ℝ)*finiteGrowth A ω N ≤ finiteGrowth A ω (N+N))
    (φ : AddCircle PhasePeriod)
    (hg : ∀ k < m+1, |pointGrowth A ω N (φ+(k*N) • ω)-finiteGrowth A ω N| ≤ κ)
    (hg2 : ∀ k < m, |pointGrowth A ω (N+N) (φ+(k*N) • ω)-finiteGrowth A ω (N+N)| ≤ κ) :
    (∀ k < m+1, Real.exp ((N : ℝ)*finiteGrowth A ω N/2) ≤
      ‖jacobiCocycleProduct A ω N (φ+(k*N) • ω)‖) ∧
    (∀ k < m, (Real.sqrt (Real.exp ((N : ℝ)*finiteGrowth A ω N/2)))⁻¹ ≤
      ‖jacobiCocycleProduct A ω (N+N) (φ+(k*N) • ω)‖ /
      (‖jacobiCocycleProduct A ω N (φ+((k+1)*N) • ω)‖ *
       ‖jacobiCocycleProduct A ω N (φ+(k*N) • ω)‖)) := by
  let l := finiteGrowth A ω N
  let l₂ := finiteGrowth A ω (N+N)
  let μ := Real.exp ((N : ℝ)*l/2)
  let X (k : ℕ) := ‖jacobiCocycleProduct A ω N (φ+(k*N) • ω)‖
  let Y (k : ℕ) := ‖jacobiCocycleProduct A ω (N+N) (φ+(k*N) • ω)‖
  have hN' : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hp (K : ℕ) (ψ : AddCircle PhasePeriod) : 0 < ‖jacobiCocycleProduct A ω K ψ‖ := by
    apply norm_pos_iff.mpr
    intro hz
    have hh := norm_det_cocycleProduct_one A ω hdet K ψ
    simp [hz] at hh
  have hl (k : ℕ) (hk : k < m+1) : (N : ℝ)*(l-κ) ≤ Real.log (X k) ∧
      Real.log (X k) ≤ (N : ℝ)*(l+κ) := by
    have hh := abs_le.mp (hg k hk)
    change -κ ≤ Real.log (X k)/(N : ℝ)-l ∧ Real.log (X k)/(N : ℝ)-l ≤ κ at hh
    constructor
    · rw [mul_comm (N : ℝ),← le_div_iff₀ hN']
      linarith [hh.1]
    · rw [mul_comm (N : ℝ),← div_le_iff₀ hN']
      linarith [hh.2]
  have hl₂ (k : ℕ) (hk : k < m) : (2*(N : ℝ))*(l₂-κ) ≤ Real.log (Y k) := by
    have hh := (abs_le.mp (hg2 k hk)).1
    change -κ ≤ Real.log (Y k)/((N+N : ℕ) : ℝ)-l₂ at hh
    rw [Nat.cast_add,← two_mul] at hh
    rw [mul_comm (2*(N : ℝ)),← le_div_iff₀ (show 0 < 2*(N : ℝ) by positivity)]
    linarith only [hh]
  constructor
  · intro k hk
    change μ ≤ X k
    have h := (hl k hk).1
    have hh : (N : ℝ)*l/2 ≤ (N : ℝ)*(l-κ) := by
      have hb : l/2 ≤ l-κ := by change 100*κ ≤ l at hpos; linarith
      exact (mul_div_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left hb hN'.le)
    exact (Real.exp_le_exp.mpr (hh.trans h)).trans_eq (Real.exp_log (hp _ _))
  · intro k hk
    change (Real.sqrt μ)⁻¹ ≤ Y k/(X (k+1)*X k)
    have hx₀ : 0 < X k := hp _ _
    have hx₁ : 0 < X (k+1) := hp _ _
    have hy : 0 < Y k := hp _ _
    have hμ : 0 < μ := Real.exp_pos _
    apply (Real.log_le_log_iff (inv_pos.mpr (Real.sqrt_pos.mpr hμ)) (div_pos hy (mul_pos hx₁ hx₀))).mp
    rw [Real.log_inv,Real.log_sqrt hμ.le,Real.log_div hy.ne' (mul_pos hx₁ hx₀).ne',
      Real.log_mul hx₁.ne' hx₀.ne']
    unfold μ
    rw [Real.log_exp]
    have he : -(l/4) ≤ 2*(l₂-κ)-2*(l+κ) := by
      change 100*κ ≤ l at hpos
      change (9/10 : ℝ)*l ≤ l₂ at hflat
      linarith
    have hh := mul_le_mul_of_nonneg_left he hN'.le
    nlinarith only [hh,hl₂ k hk,(hl (k+1) (Nat.succ_lt_succ hk)).2,
      (hl k (hk.trans (Nat.lt_succ_self m))).2]

theorem avalanche_good_phase {A : JacobiCocycle} {ω : AddCircle PhasePeriod}
    {κ : ℝ} (hκ : 0 < κ) {N m : ℕ} (hN : 0 < N) (hm : 0 < m)
    (hdet : ∀ φ, ‖(A φ).det‖ = 1)
    (hpos : 100*κ ≤ finiteGrowth A ω N)
    (hflat : (9/10 : ℝ)*finiteGrowth A ω N ≤ finiteGrowth A ω (N+N))
    (hmass : 16*((m : ℝ)+1) ≤ Real.exp ((N : ℝ)*finiteGrowth A ω N/2))
    (φ : AddCircle PhasePeriod)
    (hg : ∀ k < m+1, |pointGrowth A ω N (φ+(k*N) • ω)-finiteGrowth A ω N| ≤ κ)
    (hg2 : ∀ k < m, |pointGrowth A ω (N+N) (φ+(k*N) • ω)-finiteGrowth A ω (N+N)| ≤ κ) :
    |avalancheCocycleDefect A ω N m φ| ≤
      22*((m : ℝ)+1)/Real.exp ((N : ℝ)*finiteGrowth A ω N/2) := by
  obtain ⟨hlarge,hpair⟩ := avalanche_good_bounds hκ hN hm hdet hpos hflat φ hg hg2
  exact avalanche_short_cocycle_blocks A ω N m hm φ hmass hdet hlarge hpair

/-- A uniform pointwise avalanche bound integrates over any measurable
exceptional set. The set need not be a union of every translated bad set. -/
theorem finiteGrowth_scale_step_of_badSet (A : JacobiCocycle) (ω : AddCircle PhasePeriod)
    (hc : Continuous A) {K : ℝ} (hK : 2 ≤ K)
    (hdet : ∀ φ, ‖(A φ).det‖ = 1) (hA : ∀ φ, ‖A φ‖ ≤ K)
    {N m : ℕ} (hN : 0 < N) (hm : 0 < m) {C μ ε : ℝ}
    (hC : 0 ≤ C) (hμ : 0 < μ) {bad : Set (AddCircle PhasePeriod)}
    (hbad : MeasurableSet bad) (hmeasure : (μ₀).real bad ≤ ε)
    (hgood : ∀ φ ∉ bad, |avalancheCocycleDefect A ω N m φ| ≤ C*((m : ℝ)+1)/μ) :
    |finiteGrowth A ω ((m+1)*N)+finiteGrowth A ω N-2*finiteGrowth A ω (N+N)| ≤
      C/(μ*(N : ℝ)) + 4*Real.log K*ε + 4*Real.log K/((m : ℝ)+1) := by
  let L := Real.log K
  have hL : 0 ≤ L := Real.log_nonneg (by linarith)
  have hdet' : ∀ᵐ φ ∂μ₀, (A φ).det ≠ 0 := Eventually.of_forall fun φ =>
    norm_ne_zero_iff.mp (by rw [hdet]; norm_num)
  have hdetI : Integrable (fun φ => Real.log ‖(A φ).det‖) μ₀ := by
    simp_rw [hdet,Real.log_one]
    exact integrable_const _
  have hint := avalanche_cocycle_mean_estimate A ω hc hdet' hdetI N m hbad (div_nonneg (mul_nonneg hC (by positivity)) hμ.le)
    hgood (fun φ _ => avalancheDefect_abs_le A ω hK hdet hA N m φ)
  have hint' := hint.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hmeasure
    (by positivity : 0 ≤ 4*((m : ℝ)+1)*(N : ℝ)*L)))
  let l := finiteGrowth A ω N
  let l₂ := finiteGrowth A ω (N+N)
  let l₃ := finiteGrowth A ω ((m+1)*N)
  let M : ℝ := (m : ℝ)+1
  let n : ℝ := N
  have hn : 0 < n := Nat.cast_pos.mpr hN
  have hM : 0 < M := by dsimp [M]; positivity
  have he (k : ℕ) (hk : 0 < k) : jacobiCocycleLogMean A ω k = (k : ℝ)*finiteGrowth A ω k := by
    unfold finiteGrowth
    have hk' : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
    field_simp [hk']
  rw [he N hN,he (N+N) (by omega),he ((m+1)*N) (Nat.mul_pos (by omega) hN),
    Nat.cast_sub (show 1 ≤ m by omega)] at hint'
  push_cast at hint'
  have hr :
      |l₃ + (((m : ℝ)-1)/M)*l - (2*(m : ℝ)/M)*l₂| ≤
        C/(μ*n) + 4*L*ε := by
    have habs := div_le_div_of_nonneg_right hint' (mul_pos hM hn).le
    have hEq₁ :
        (M*n*l₃+((m : ℝ)-1)*(n*l)-(m : ℝ)*((n+n)*l₂))/(M*n) =
          l₃+(((m : ℝ)-1)/M)*l-(2*(m : ℝ)/M)*l₂ := by
      field_simp [hM.ne',hn.ne']
      <;> ring
    have hEq₂ :
        (C*M/μ+ε*(4*M*n*L))/(M*n) =
          C/(μ*n)+4*L*ε := by
      field_simp [hM.ne',hn.ne']
      <;> ring
    have habs' : |(M*n*l₃+((m : ℝ)-1)*(n*l)-(m : ℝ)*((n+n)*l₂))/(M*n)| ≤
      (C*M/μ+ε*(4*M*n*L))/(M*n) := by
      rw [abs_div,abs_of_pos (mul_pos hM hn)]
      exact habs
    rwa [hEq₁,hEq₂] at habs' 
  have hbnd : |l-l₂| ≤ 2*L := (abs_sub _ _).trans ((add_le_add
    (finiteGrowth_detOne_abs_le A ω hc hK hdet hA hN)
    (finiteGrowth_detOne_abs_le A ω hc hK hdet hA (by omega : 0 < N+N))).trans_eq (by ring))
  have hEq : l₃+l-2*l₂ = (l₃+(((m : ℝ)-1)/M)*l-(2*(m : ℝ)/M)*l₂) + (2/M)*(l-l₂) := by
    dsimp [M]
    field_simp [show (m : ℝ)+1 ≠ 0 from hM.ne']
    <;> ring
  change |l₃+l-2*l₂| ≤ _
  rw [hEq]
  refine (abs_add_le _ _).trans (add_le_add hr ?_)
  rw [abs_mul,abs_of_nonneg (div_nonneg (by norm_num) hM.le)]
  exact (mul_le_mul_of_nonneg_left hbnd (div_nonneg (by norm_num) hM.le)).trans_eq (by ring)

theorem finiteGrowth_short_scale_step (A : JacobiCocycle) (ω : AddCircle PhasePeriod)
    (hc : Continuous A) {K : ℝ} (hK : 2 ≤ K)
    (hdet : ∀ φ, ‖(A φ).det‖ = 1) (hA : ∀ φ, ‖A φ‖ ≤ K)
    {κ ε : ℝ} (hκ : 0 < κ) {N m : ℕ} (hN : 0 < N) (hm : 0 < m)
    (hpos : 100*κ ≤ finiteGrowth A ω N)
    (hflat : (9/10 : ℝ)*finiteGrowth A ω N ≤ finiteGrowth A ω (N+N))
    (hmass : 16*((m : ℝ)+1) ≤ Real.exp ((N : ℝ)*finiteGrowth A ω N/2))
    (hb₁ : (μ₀).real (badGrowth A ω N κ) ≤ ε)
    (hb₂ : (μ₀).real (badGrowth A ω (N+N) κ) ≤ ε) :
    |finiteGrowth A ω ((m+1)*N)+finiteGrowth A ω N-2*finiteGrowth A ω (N+N)| ≤
      22/(Real.exp ((N : ℝ)*finiteGrowth A ω N/2)*(N : ℝ)) +
        4*Real.log K*((2*(m : ℝ)+1)*ε) + 4*Real.log K/((m : ℝ)+1) := by
  let U := badGrowth A ω N κ
  let V := badGrowth A ω (N+N) κ
  let bad := (⋃ k ∈ Finset.range (m+1), (fun φ : AddCircle PhasePeriod => φ+(k*N) • ω) ⁻¹' U) ∪
    (⋃ k ∈ Finset.range m, (fun φ : AddCircle PhasePeriod => φ+(k*N) • ω) ⁻¹' V)
  let μ := Real.exp ((N : ℝ)*finiteGrowth A ω N/2)
  have hU : MeasurableSet U := determinantOne_badGrowth_measurable A ω hc hdet _ _
  have hV : MeasurableSet V := determinantOne_badGrowth_measurable A ω hc hdet _ _
  have ht (k : ℕ) : Measurable (fun φ : AddCircle PhasePeriod => φ+(k*N) • ω) :=
    (continuous_id.add continuous_const).measurable
  have hbad : MeasurableSet bad := (MeasurableSet.biUnion (Finset.range (m+1)).finite_toSet.countable
    (fun k _ => hU.preimage (ht k))).union
      (MeasurableSet.biUnion (Finset.range m).finite_toSet.countable (fun k _ => hV.preimage (ht k)))
  have hmeasure : (μ₀).real bad ≤ (2*(m : ℝ)+1)*ε := by
    refine (measureReal_union_le _ _).trans ?_
    have h1 := measure_translated_bad_union ω (Finset.range (m+1)) N hU
    have h2 := measure_translated_bad_union ω (Finset.range m) N hV
    refine (add_le_add (h1.trans (mul_le_mul_of_nonneg_left hb₁ (Nat.cast_nonneg _)))
      (h2.trans (mul_le_mul_of_nonneg_left hb₂ (Nat.cast_nonneg _)))).trans_eq ?_
    simp only [Finset.card_range,Nat.cast_add,Nat.cast_one]
    ring
  have hgood (φ : AddCircle PhasePeriod) (hφ : φ ∉ bad) :
      |avalancheCocycleDefect A ω N m φ| ≤ 22*((m : ℝ)+1)/μ := by
    refine avalanche_good_phase hκ hN hm hdet hpos hflat hmass φ ?_ ?_
    · intro k hk
      apply le_of_lt
      apply lt_of_not_ge
      intro h
      exact hφ (Or.inl (Set.mem_iUnion₂.mpr ⟨k,Finset.mem_range.mpr hk,h⟩))
    · intro k hk
      apply le_of_lt
      apply lt_of_not_ge
      intro h
      exact hφ (Or.inr (Set.mem_iUnion₂.mpr ⟨k,Finset.mem_range.mpr hk,h⟩))
  exact finiteGrowth_scale_step_of_badSet A ω hc hK hdet hA hN hm (by norm_num) (Real.exp_pos _)
    hbad hmeasure hgood

#print axioms avalanche_good_phase
#print axioms finiteGrowth_short_scale_step
end ExtendedHarper
