import ExtendedHarper.NearRationalPhases
import ExtendedHarper.CocyclePolynomialDegree
import ExtendedHarper.ShiftedJacobiGrowth
import ExtendedHarper.NormalizedGrowthLevelSet
import ExtendedHarper.AvalancheLongScaleStep
import ExtendedHarper.ShiftedAvalancheStep
import ExtendedHarper.TransferStripFourier

/-! Finite endpoint persistence using a polynomial approximation to a
finite product, rather than exact polynomial dependence of the generator. -/

noncomputable section
namespace ExtendedHarper
open Set MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator
local notation "𝕋" => AddCircle PhasePeriod
local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)

/-- Polynomial level tests along a nearly rational chain need only
approximate the true growth at scale `κ/4`. The center is the true mean. -/
theorem nearRational_growth_of_endpoint_proxy
    (g p : 𝕋 → ℝ) (l κ : ℝ) (herr : ∀ θ, |g θ-p θ| ≤ κ/4)
    (F : Bool → 𝕋 → ℝ) (hF : ∀ i, Continuous (F i))
    (hsigns : ∀ θ, (∀ i, 0 ≤ F i θ) ↔ |p θ-l| ≤ κ/2)
    {S : Finset 𝕋} (hS : ∀ i, (∀ θ, F i θ = 0) ∨ (∀ θ, F i θ = 0 → θ ∈ S))
    (x : ℝ) {a : ℤ} {q N M : ℕ} (hq : 0 < q) (hd : q ∣ N)
    {δ : ℝ} (hδ : PhasePeriod*(M : ℝ)*(N : ℝ)*|x-(a : ℝ)/(q : ℝ)| ≤ δ)
    {φ : 𝕋} (havoid : φ ∉ phaseEndpointBalls S δ)
    (hgood : |g φ-l| ≤ κ/4) :
    ∀ k ≤ M, |g (φ+(k*N) • longitudinalRotation x 1)-l| ≤ 3*κ/4 := by
  have hω : longitudinalRotation x 1 = (((PhasePeriod*x : ℝ)) : 𝕋) := by
    unfold longitudinalRotation
    norm_num [PhasePeriod]
  rw [hω]
  have hgood' : |p φ-l| ≤ κ/2 := by
    have ha := abs_add_le (p φ-g φ) (g φ-l)
    rw [sub_add_sub_cancel, abs_sub_comm (p φ) (g φ)] at ha
    linarith [herr φ]
  intro k hk
  let θ := φ+(k*N) • (((PhasePeriod*x : ℝ)) : 𝕋)
  have hp : |p θ-l| ≤ κ/2 := (hsigns θ).mp
    (nearRational_chain_of_endpoints F hF hS x hq hd hδ havoid ((hsigns φ).mpr hgood') k hk)
  change |g θ-l| ≤ _
  have ha := abs_add_le (g θ-p θ) (p θ-l)
  rw [sub_add_sub_cancel] at ha
  linarith [herr θ]

private theorem proxy_continuous_normalizedLevelTest {A : JacobiCocycle} (hA : Continuous A)
    (r : ℝ) : Continuous (normalizedLevelTest A r) := by
  have hc (i j : Fin 2) : Continuous (fun θ => A θ i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp hA)
  have hg : Continuous (fun θ => gramTrace (A θ)) := by
    simp only [gramTrace_eq_sum_sq]
    exact continuous_finsetSum _ (fun i _ => continuous_finsetSum _ (fun j _ => (hc j i).norm.pow 2))
  have hd : Continuous (fun θ => (A θ).det) := by
    simp only [Matrix.det_fin_two]
    exact ((hc 0 0).mul (hc 1 1)).sub ((hc 0 1).mul (hc 1 0))
  exact (hg.pow 2).sub ((hd.norm.pow 2).mul continuous_const)

private theorem proxy_normalizedLevelTest_endpoints (A : JacobiCocycle) {d : ℕ}
    (hA : ∀ i j, PhasePolynomial d (fun θ => A θ i j)) (r : ℝ) :
    ∃ S : Finset 𝕋, S.card ≤ 8*d ∧
      ((∀ θ, normalizedLevelTest A r θ = 0) ∨
      (∀ θ, normalizedLevelTest A r θ = 0 → θ ∈ S)) := by
  rcases normalizedLevelTest_zero_bound A hA r with h | ⟨S,hc,hs⟩
  · exact ⟨∅,by simp,Or.inl h⟩
  · exact ⟨S,hc,Or.inr hs⟩

/-- If the whole length-`n` product has a degree-`d` matrix proxy in
normalized log growth, the same endpoint count applies as for exact products. -/
theorem nearRational_growth_of_polynomial_matrix_proxy
    (P : JacobiCocycle) {d n : ℕ} (hP : ∀ i j, PhasePolynomial d (fun θ => P θ i j))
    (hPc : Continuous P) (hdet : ∀ θ, (P θ).det ≠ 0) (hn : 0 < n)
    (g : 𝕋 → ℝ) {l κ : ℝ} (hκ : 0 ≤ κ) (hl : 0 ≤ l-κ/2)
    (herr : ∀ θ, |g θ-determinantNormalizedLog (P θ) n| ≤ κ/4)
    (x : ℝ) {a : ℤ} {q N M : ℕ} (hq : 0 < q) (hd : q ∣ N)
    {δ : ℝ} (hδ : PhasePeriod*(M : ℝ)*(N : ℝ)*|x-(a : ℝ)/(q : ℝ)| ≤ δ) :
    ∃ S : Finset 𝕋, S.card ≤ 16*d ∧
      ∀ φ ∉ phaseEndpointBalls S δ, |g φ-l| ≤ κ/4 →
        ∀ k ≤ M, |g (φ+(k*N) • longitudinalRotation x 1)-l| ≤ 3*κ/4 := by
  classical
  let r₁ := Real.exp ((n : ℝ)*(l-κ/2))
  let r₂ := Real.exp ((n : ℝ)*(l+κ/2))
  let f₁ := normalizedLevelTest P r₁
  let f₂ := normalizedLevelTest P r₂
  obtain ⟨S,hS,hf₁⟩ := proxy_normalizedLevelTest_endpoints P hP r₁
  obtain ⟨T,hT,hf₂⟩ := proxy_normalizedLevelTest_endpoints P hP r₂
  refine ⟨S ∪ T, (Finset.card_union_le S T).trans (by omega), ?_⟩
  let F : Bool → 𝕋 → ℝ := fun b => if b then f₁ else fun φ => - f₂ φ
  have hFc (b : Bool) : Continuous (F b) := by
    cases b
    · exact (proxy_continuous_normalizedLevelTest hPc r₂).neg
    · exact proxy_continuous_normalizedLevelTest hPc r₁
  have hFz (b : Bool) : (∀ θ, F b θ = 0) ∨ (∀ θ, F b θ = 0 → θ ∈ S ∪ T) := by
    cases b
    · rcases hf₂ with h | h
      · exact Or.inl (fun θ => neg_eq_zero.mpr (h θ))
      · exact Or.inr (fun θ hθ => Finset.mem_union_right S (h θ (neg_eq_zero.mp hθ)))
    · rcases hf₁ with h | h
      · exact Or.inl h
      · exact Or.inr (fun θ hθ => Finset.mem_union_left T (h θ hθ))
  have hs (θ : 𝕋) : (∀ b, 0 ≤ F b θ) ↔
      |determinantNormalizedLog (P θ) n-l| ≤ κ/2 := by
    have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hnorm : 0 < ‖avalancheNormalize (P θ)‖ :=
      zero_lt_one.trans_le (matrix_two_normalized_gramTrace (hdet θ)).1
    have hex (z : ℝ) (hz : 0 ≤ z) : 1 ≤ Real.exp ((n : ℝ)*z) :=
      Real.one_le_exp_iff.mpr (mul_nonneg hp.le hz)
    have he :
        (∀ b, 0 ≤ F b θ) ↔
          0 ≤ normalizedLevelTest P r₁ θ ∧ normalizedLevelTest P r₂ θ ≤ 0 := by
      constructor
      · exact fun h => ⟨h true, neg_nonneg.mp (h false)⟩
      · intro h b
        cases b
        · exact neg_nonneg.mpr h.2
        · exact h.1
    have hL : 0 ≤ normalizedLevelTest P r₁ θ ↔ l-κ/2 ≤ determinantNormalizedLog (P θ) n := by
      rw [normalizedLevelTest_nonneg_iff P θ (hdet θ) (hex _ hl)]
      unfold determinantNormalizedLog
      rw [le_div_iff₀ hp,mul_comm (l-κ/2)]
      simpa only [avalancheNormalize_logNorm _ (hdet θ)] using (Real.le_log_iff_exp_le hnorm).symm
    have hU : normalizedLevelTest P r₂ θ ≤ 0 ↔ determinantNormalizedLog (P θ) n ≤ l+κ/2 := by
      rw [normalizedLevelTest_nonpos_iff P θ (hdet θ) (hex _ (by linarith))]
      unfold determinantNormalizedLog
      rw [div_le_iff₀ hp,mul_comm (l+κ/2)]
      simpa only [avalancheNormalize_logNorm _ (hdet θ)] using (Real.log_le_iff_le_exp hnorm).symm
    rw [he,hL,hU,abs_le]
    constructor <;> intro h <;> constructor <;> linarith only [h.1,h.2]
  intro φ hφ hgood
  exact nearRational_growth_of_endpoint_proxy g (fun θ => determinantNormalizedLog (P θ) n)
    l κ herr F hFc hs hFz x hq hd hδ hφ hgood

private theorem proxy_continuous_cocycleProduct_phase {A : JacobiCocycle} (hA : Continuous A)
    (ω : 𝕋) (n : ℕ) : Continuous (jacobiCocycleProduct A ω n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    exact (hA.comp (continuous_id.add continuous_const)).mul ih

/-- Long-scale avalanche with a polynomial approximation to each of the
two finite products. No polynomial hypothesis on the one-step generator. -/
theorem finiteGrowth_nearRational_long_scale_of_matrix_proxy (B : JacobiCocycle) (x : ℝ) {D : ℕ}
    (hB : Continuous B) (hdet : ∀ θ, ‖(B θ).det‖ = 1)
    {K : ℝ} (hK : 2 ≤ K) (hAn : ∀ θ, ‖B θ‖ ≤ K)
    {a : ℤ} {q N m s t : ℕ} (hq : 0 < q) (hd : q ∣ N)
    (hN : 0 < N) (hm : 0 < m) (ht : t = 1 ∨ t = 2) (hlen : m+1 = 3^s*t)
    {κ ε δ : ℝ} (hκ : 0 < κ) (hδ₀ : 0 ≤ δ)
    (hδ : PhasePeriod*(m : ℝ)*(N : ℝ)*|x-(a : ℝ)/(q : ℝ)| ≤ δ) :
    let ω := longitudinalRotation x 1
    let l := finiteGrowth B ω N
    let l₂ := finiteGrowth B ω (N+N)
    100*κ ≤ l → (9/10 : ℝ)*l ≤ l₂ → 2048 ≤ Real.exp ((N : ℝ)*l/2) →
    (∀ n ∈ ({N,N+N} : Set ℕ), ∃ P : JacobiCocycle, Continuous P ∧
      (∀ i j, PhasePolynomial (D*n) (fun θ => P θ i j)) ∧ (∀ θ, (P θ).det ≠ 0) ∧
      ∀ θ, |pointGrowth B ω n θ-determinantNormalizedLog (P θ) n| ≤ κ/4) →
    (μ₀).real (badGrowth B ω N (κ/4)) ≤ ε →
    (μ₀).real (badGrowth B ω (N+N) (κ/4)) ≤ ε →
    |finiteGrowth B ω ((m+1)*N)+l-2*l₂| ≤
      200/(Real.exp ((N : ℝ)*l/2)*(N : ℝ)) +
      4*Real.log K*(2*ε+(48*D*N : ℕ)*(2*δ/PhasePeriod)) + 4*Real.log K/((m : ℝ)+1) := by
  classical
  dsimp only
  intro hpos hflat hmass hproxy hb₁ hb₂
  let ω := longitudinalRotation x 1
  let l := finiteGrowth B ω N
  let l₂ := finiteGrowth B ω (N+N)
  let U := badGrowth B ω N (κ/4)
  let V := badGrowth B ω (N+N) (κ/4)
  have hln : 0 ≤ l-κ/2 := by change 100*κ ≤ l at hpos; linarith
  have hl₂n : 0 ≤ l₂-κ/2 := by
    change 100*κ ≤ l at hpos
    change (9/10 : ℝ)*l ≤ l₂ at hflat
    linarith
  obtain ⟨P,hPc,hP,hPd,hPe⟩ := hproxy N (by simp)
  obtain ⟨Q,hQc,hQ,hQd,hQe⟩ := hproxy (N+N) (by simp)
  obtain ⟨S,hS,hpersist⟩ := nearRational_growth_of_polynomial_matrix_proxy P hP hPc hPd hN
    (pointGrowth B ω N) hκ.le hln hPe x hq hd hδ
  obtain ⟨T,hT,hpersist₂⟩ := nearRational_growth_of_polynomial_matrix_proxy Q hQ hQc hQd
    (by omega : 0 < N+N) (pointGrowth B ω (N+N)) hκ.le hl₂n hQe x hq hd hδ
  let E := U ∪ V ∪ phaseEndpointBalls S δ ∪ phaseEndpointBalls T δ
  have hbadMeas (n : ℕ) : MeasurableSet (badGrowth B ω n (κ/4)) := by
    have hc := proxy_continuous_cocycleProduct_phase hB ω n
    have hnorm := hc.norm
    have hne (p : 𝕋) : ‖jacobiCocycleProduct B ω n p‖ ≠ 0 := by
      intro hz
      have hh := norm_det_cocycleProduct_one B ω hdet n p
      rw [norm_eq_zero.mp hz, Matrix.det_zero, norm_zero] at hh
      norm_num at hh
    have hl : Continuous (fun θ => pointGrowth B ω n θ - finiteGrowth B ω n) :=
      ((hnorm.log hne).div_const (n : ℝ)).sub continuous_const
    exact (isClosed_le continuous_const hl.abs).measurableSet
  have hE : MeasurableSet E :=
    (((hbadMeas N).union (hbadMeas (N+N))).union (phaseEndpointBalls_measurable S δ)).union
      (phaseEndpointBalls_measurable T δ)
  have hε : (μ₀).real E ≤ 2*ε+(48*D*N : ℕ)*(2*δ/PhasePeriod) := by
    let d := 2*δ/PhasePeriod
    have dd : 0 ≤ d := div_nonneg (by positivity) phasePeriod_pos.out.le
    have h₁ := (phaseEndpointBalls_measure S hδ₀).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hS) dd)
    have h₂ := (phaseEndpointBalls_measure T hδ₀).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hT) dd)
    have hh := (measureReal_union_le ((U ∪ V) ∪ phaseEndpointBalls S δ) (phaseEndpointBalls T δ)).trans
      (add_le_add ((measureReal_union_le (U ∪ V) (phaseEndpointBalls S δ)).trans
        (add_le_add ((measureReal_union_le U V).trans (add_le_add hb₁ hb₂)) h₁)) h₂)
    exact hh.trans_eq (by push_cast; ring)
  refine finiteGrowth_long_scale_step B ω hB hK hdet hAn hκ hN hm ht hlen hpos hflat hmass hE hε ?_ ?_
  · intro φ hφ k hk
    refine (hpersist φ (fun h => hφ (Or.inl (Or.inr h))) ?_ k (by omega)).trans (by linarith)
    exact le_of_lt (lt_of_not_ge (fun h => hφ (Or.inl (Or.inl (Or.inl h)))))
  · intro φ hφ k hk
    refine (hpersist₂ φ (fun h => hφ (Or.inr h)) ?_ k (by omega)).trans (by linarith)
    exact le_of_lt (lt_of_not_ge (fun h => hφ (Or.inl (Or.inl (Or.inr h)))))

end ExtendedHarper
