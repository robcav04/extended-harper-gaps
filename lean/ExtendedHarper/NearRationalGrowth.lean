import ExtendedHarper.NearRationalPhases
import ExtendedHarper.ShiftedTransferPolynomial
import ExtendedHarper.NormalizedGrowthLevelSet
import ExtendedHarper.AvalancheLongScaleStep
import ExtendedHarper.ShiftedAvalancheStep

/-! Combine the exact endpoint count with phase persistence for a
near-rational long-chain step. -/

noncomputable section
namespace ExtendedHarper
open MeasureTheory Set
open scoped Matrix Matrix.Norms.L2Operator
local notation "𝕋" => AddCircle PhasePeriod
local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)
set_option maxHeartbeats 1200000

private theorem continuous_normalizedLevelTest {A : JacobiCocycle} (hA : Continuous A)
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

private theorem continuous_cocycleProduct_phase {A : JacobiCocycle} (hA : Continuous A)
    (ω : 𝕋) (n : ℕ) : Continuous (jacobiCocycleProduct A ω n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    exact (hA.comp (continuous_id.add continuous_const)).mul ih

private theorem normalizedLevelTest_endpoints (A : JacobiCocycle) {d : ℕ}
    (hA : ∀ i j, PhasePolynomial d (fun θ => A θ i j)) (r : ℝ) :
    ∃ S : Finset 𝕋, S.card ≤ 8*d ∧
      ((∀ θ, normalizedLevelTest A r θ = 0) ∨
      (∀ θ, normalizedLevelTest A r θ = 0 → θ ∈ S)) := by
  rcases normalizedLevelTest_zero_bound A hA r with h | ⟨S,hc,hs⟩
  · exact ⟨∅,by simp,Or.inl h⟩
  · exact ⟨S,hc,Or.inr hs⟩


private theorem growth_endpoints (A : JacobiCocycle) (x : ℝ)
    {D : ℕ} (hP : ∀ i j, PhasePolynomial D (fun θ => A θ i j))
    (hA : Continuous A) (hn : ∀ θ, (A θ).det ≠ 0)
    {a : ℤ} {q N M : ℕ} (hq : 0 < q) (hd : q ∣ N)
    {δ : ℝ} (hδ : PhasePeriod*(M : ℝ)*(N : ℝ)*|x-(a : ℝ)/(q : ℝ)| ≤ δ)
    {n : ℕ} (hn₀ : 0 < n) {l κ : ℝ} (hκ : 0 ≤ κ) (hl : 0 ≤ l-κ) :
    ∃ S : Finset 𝕋, S.card ≤ 16*(D*n) ∧
      ∀ φ ∉ phaseEndpointBalls S δ,
        |pointGrowth (avalancheNormalize ∘ A) (longitudinalRotation x 1) n φ-l| ≤ κ →
        ∀ k ≤ M,
          |pointGrowth (avalancheNormalize ∘ A) (longitudinalRotation x 1) n
            (φ+(k*N) • longitudinalRotation x 1)-l| ≤ κ := by
  classical
  let ω := longitudinalRotation x 1
  let B := jacobiCocycleProduct A ω n
  let r₁ := Real.exp ((n : ℝ)*(l-κ))
  let r₂ := Real.exp ((n : ℝ)*(l+κ))
  let f₁ := normalizedLevelTest B r₁
  let f₂ := normalizedLevelTest B r₂
  have hB := phasePolynomial_cocycle_entry A ω D hP n
  obtain ⟨S,hS,hf₁⟩ := normalizedLevelTest_endpoints B hB r₁
  obtain ⟨T,hT,hf₂⟩ := normalizedLevelTest_endpoints B hB r₂
  refine ⟨S ∪ T, (Finset.card_union_le S T).trans (by omega), ?_⟩
  let F : Bool → 𝕋 → ℝ := fun b => if b then f₁ else fun φ => - f₂ φ
  have hFc (b : Bool) : Continuous (F b) := by
    cases b
    · exact (continuous_normalizedLevelTest (continuous_cocycleProduct_phase hA ω n) r₂).neg
    · exact continuous_normalizedLevelTest (continuous_cocycleProduct_phase hA ω n) r₁
  have hFz (b : Bool) : (∀ θ, F b θ = 0) ∨
      (∀ θ, F b θ = 0 → θ ∈ S ∪ T) := by
    cases b
    · rcases hf₂ with h | h
      · exact Or.inl (fun θ => neg_eq_zero.mpr (h θ))
      · exact Or.inr (fun θ hθ => Finset.mem_union_right S (h θ (neg_eq_zero.mp hθ)))
    · rcases hf₁ with h | h
      · exact Or.inl h
      · exact Or.inr (fun θ hθ => Finset.mem_union_left T (h θ hθ))
  intro φ hφ hgood k hk
  have hg := (abs_pointGrowth_le_iff_polynomial_signs A ω hn hn₀ φ hκ hl).mp hgood
  have hnneg (b : Bool) : 0 ≤ F b φ := by
    cases b
    · exact neg_nonneg.mpr hg.2
    · exact hg.1
  have ht := nearRational_chain_of_endpoints F hFc hFz x hq hd hδ hφ hnneg k hk
  have hω : ω = (((PhasePeriod*x : ℝ)) : 𝕋) := by
    unfold ω longitudinalRotation
    norm_num [PhasePeriod]
  apply (abs_pointGrowth_le_iff_polynomial_signs A ω hn hn₀ _ hκ hl).mpr
  rw [← hω] at ht
  exact ⟨ht true, neg_nonneg.mp (ht false)⟩


/-- Long-scale recursion near a rational approximant. The error due to
translating all good phases is controlled by the endpoint count, rather
than by multiplying the bad-set measure by the chain length. -/
theorem finiteGrowth_nearRational_long_scale (A : JacobiCocycle) (x : ℝ)
    {D : ℕ} (hP : ∀ i j, PhasePolynomial D (fun θ => A θ i j))
    (hA : Continuous A) (hn : ∀ θ, (A θ).det ≠ 0)
    {K : ℝ} (hK : 2 ≤ K) (hAn : ∀ θ, ‖avalancheNormalize (A θ)‖ ≤ K)
    {a : ℤ} {q N m s t : ℕ} (hq : 0 < q) (hd : q ∣ N)
    (hN : 0 < N) (hm : 0 < m) (ht : t = 1 ∨ t = 2) (hlen : m+1 = 3^s*t)
    {κ ε δ : ℝ} (hκ : 0 < κ) (hδ₀ : 0 ≤ δ)
    (hδ : PhasePeriod*(m : ℝ)*(N : ℝ)*|x-(a : ℝ)/(q : ℝ)| ≤ δ) :
    let B := avalancheNormalize ∘ A
    let ω := longitudinalRotation x 1
    let l := finiteGrowth B ω N
    let l₂ := finiteGrowth B ω (N+N)
    100*κ ≤ l → (9/10 : ℝ)*l ≤ l₂ → 2048 ≤ Real.exp ((N : ℝ)*l/2) →
    (μ₀).real (badGrowth B ω N κ) ≤ ε →
    (μ₀).real (badGrowth B ω (N+N) κ) ≤ ε →
    |finiteGrowth B ω ((m+1)*N)+l-2*l₂| ≤
      200/(Real.exp ((N : ℝ)*l/2)*(N : ℝ)) +
      4*Real.log K*(2*ε+(48*D*N : ℕ)*(2*δ/PhasePeriod)) + 4*Real.log K/((m : ℝ)+1) := by
  classical
  dsimp only
  intro hpos hflat hmass hb₁ hb₂
  let B := avalancheNormalize ∘ A
  let ω := longitudinalRotation x 1
  let l := finiteGrowth B ω N
  let l₂ := finiteGrowth B ω (N+N)
  let U := badGrowth B ω N κ
  let V := badGrowth B ω (N+N) κ
  have hB : Continuous B := continuous_avalancheNormalize_comp hA hn
  have hdet (θ : 𝕋) : ‖(B θ).det‖ = 1 := avalancheNormalize_det_norm _ (hn θ)
  have hln : 0 ≤ l-κ := by change 100*κ ≤ l at hpos; linarith
  have hl₂n : 0 ≤ l₂-κ := by
    change 100*κ ≤ l at hpos
    change (9/10 : ℝ)*l ≤ l₂ at hflat
    linarith
  obtain ⟨S,hS,hpersist⟩ := growth_endpoints A x hP hA hn hq hd hδ hN hκ.le hln
  obtain ⟨T,hT,hpersist₂⟩ := growth_endpoints A x hP hA hn hq hd hδ (by omega : 0 < N+N) hκ.le hl₂n
  let E := U ∪ V ∪ phaseEndpointBalls S δ ∪ phaseEndpointBalls T δ
  have hbadMeas (n : ℕ) : MeasurableSet (badGrowth B ω n κ) := by
    have hc := continuous_cocycleProduct_phase hB ω n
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
    refine hpersist φ (fun h => hφ (Or.inl (Or.inr h))) ?_ k (by omega)
    exact le_of_lt (lt_of_not_ge (fun h => hφ (Or.inl (Or.inl (Or.inl h)))))
  · intro φ hφ k hk
    refine hpersist₂ φ (fun h => hφ (Or.inr h)) ?_ k (by omega)
    exact le_of_lt (lt_of_not_ge (fun h => hφ (Or.inl (Or.inl (Or.inr h)))))

#print axioms finiteGrowth_nearRational_long_scale


/-- Exponential error in the near-rational window of the long scale
argument. The constants need not equal those in the paper. -/
theorem finiteGrowth_exponential_nearRational_long_scale
    (A : JacobiCocycle) (x : ℝ) {D : ℕ}
    (hP : ∀ i j, PhasePolynomial D (fun θ => A θ i j))
    (hA : Continuous A) (hn : ∀ θ, (A θ).det ≠ 0)
    {K : ℝ} (hK : 2 ≤ K) (hAn : ∀ θ, ‖avalancheNormalize (A θ)‖ ≤ K)
    {a : ℤ} {q q' N m s t : ℕ} (hq : 0 < q) (hq' : 0 < q')
    (hd : q ∣ N) (hN : q ≤ N) (hm : 0 < m) (ht : t = 1 ∨ t = 2) (hlen : m+1 = 3^s*t)
    {κ c : ℝ} (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (_hc : 0 < c) (hc₁ : c ≤ 1)
    (hqκ : 42 ≤ κ*(q : ℝ))
    (happrox : |x-(a : ℝ)/(q : ℝ)| ≤ 1/((q : ℝ)*(q' : ℝ)))
    (hshort : (N : ℝ) ≤ Real.exp ((q : ℝ)/8))
    (hwindow : (m : ℝ)*(N : ℝ) ≤ Real.exp (-3*(q : ℝ)/2)*(q' : ℝ))
    (hlong : Real.exp (c*κ*(q : ℝ)) ≤ (m : ℝ)+1) :
    let B := avalancheNormalize ∘ A
    let ω := longitudinalRotation x 1
    let l := finiteGrowth B ω N
    let l₂ := finiteGrowth B ω (N+N)
    100*κ ≤ l → (9/10 : ℝ)*l ≤ l₂ →
    (μ₀).real (badGrowth B ω N κ) ≤ Real.exp (-c*κ*(q : ℝ)) →
    (μ₀).real (badGrowth B ω (N+N) κ) ≤ Real.exp (-c*κ*(q : ℝ)) →
    |finiteGrowth B ω ((m+1)*N)+l-2*l₂| ≤
      (200+4*Real.log K*(3+96*(D : ℝ)))*Real.exp (-c*κ*(q : ℝ)) := by
  dsimp only
  intro hpos hflat hb₁ hb₂
  let B := avalancheNormalize ∘ A
  let ω := longitudinalRotation x 1
  let l := finiteGrowth B ω N
  let v := c*κ*(q : ℝ)
  let u := (N : ℝ)*l/2
  let δ := PhasePeriod*(m : ℝ)*(N : ℝ)*|x-(a : ℝ)/(q : ℝ)|
  have hδ₀ : 0 ≤ δ := by dsimp [δ]; positivity
  have hN₀ : 0 < N := hq.trans_le hN
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast hN₀
  have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqp : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hq'p : 0 < (q' : ℝ) := Nat.cast_pos.mpr hq'
  have hv : v ≤ (q : ℝ) := by
    dsimp [v]
    exact mul_le_of_le_one_left hqp.le (by nlinarith [mul_le_mul_of_nonneg_right hc₁ hκ.le])
  have hu : 50*κ*(q : ℝ) ≤ u := by
    have h' := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hN : (q : ℝ) ≤ N) hκ.le
    change 100*κ ≤ l at hpos
    have h'' := mul_le_mul_of_nonneg_left hpos (Nat.cast_nonneg (α := ℝ) N)
    dsimp [u]
    nlinarith only [h',h'']
  have hvu : v ≤ u := by
    have h' := mul_le_mul_of_nonneg_right hc₁ (show 0 ≤ κ*(q : ℝ) by positivity)
    dsimp [v]
    nlinarith only [h',hu,hqκ]
  have hmass : 2048 ≤ Real.exp u := by
    linarith only [Real.add_one_le_exp u,hu,hqκ]
  have hmain := finiteGrowth_nearRational_long_scale A x hP hA hn hK hAn hq hd hN₀ hm ht hlen
    hκ hδ₀ (le_refl δ) hpos hflat hmass hb₁ hb₂
  have hstep₁ : 200/(Real.exp u*(N : ℝ)) ≤ 200*Real.exp (-v) := by
    have hu' : Real.exp v ≤ Real.exp u*(N : ℝ) :=
      (Real.exp_le_exp.mpr hvu).trans (le_mul_of_one_le_right (Real.exp_nonneg _) hN₁)
    exact (div_le_div_of_nonneg_left (by norm_num) (Real.exp_pos _) hu').trans_eq
      (by rw [Real.exp_neg,div_eq_mul_inv])
  have hstep₂ : (48*D*N : ℕ)*(2*δ/PhasePeriod) ≤ 96*(D : ℝ)*Real.exp (-v) := by
    have hd' : δ/PhasePeriod = (m : ℝ)*(N : ℝ)*|x-(a : ℝ)/(q : ℝ)| := by
      dsimp only [δ]
      field_simp [phasePeriod_pos.out.ne']
    have hwin : (m : ℝ)*(N : ℝ)*|x-(a : ℝ)/(q : ℝ)| ≤ Real.exp (-3*(q : ℝ)/2) := calc
      _ ≤ (Real.exp (-3*(q : ℝ)/2)*(q' : ℝ))*(1/((q : ℝ)*(q' : ℝ))) :=
        mul_le_mul hwindow happrox (abs_nonneg _) (by positivity)
      _ = Real.exp (-3*(q : ℝ)/2)/(q : ℝ) := by field_simp
      _ ≤ Real.exp (-3*(q : ℝ)/2) := div_le_self (Real.exp_nonneg _) hq₁
    have hwin' := mul_le_mul hshort hwin (by positivity : 0 ≤ (m : ℝ)*(N : ℝ)*|x-(a : ℝ)/(q : ℝ)|)
      (Real.exp_nonneg _)
    rw [← Real.exp_add] at hwin'
    have he : (q : ℝ)/8-3*(q : ℝ)/2 ≤ -v := by linarith only [hv,hqp]
    have hwin'' := hwin'.trans (Real.exp_le_exp.mpr (by linarith only [he] :
      (q : ℝ)/8 + (-3*(q : ℝ)/2) ≤ -v))
    have h := mul_le_mul_of_nonneg_left hwin'' (show 0 ≤ 96*(D : ℝ) by positivity)
    rw [show 2*δ/PhasePeriod = 2*(δ/PhasePeriod) by ring,hd']
    push_cast
    nlinarith only [h]
  have hL : 0 ≤ Real.log K := Real.log_nonneg (by linarith)
  have hstep₃ : 4*Real.log K/((m : ℝ)+1) ≤ 4*Real.log K*Real.exp (-v) :=
    (div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) hlong).trans_eq
      (by rw [Real.exp_neg,div_eq_mul_inv])
  have hsum := add_le_add hstep₁ (mul_le_mul_of_nonneg_left
    (add_le_add (le_refl (2*Real.exp (-v))) hstep₂) (show 0 ≤ 4*Real.log K by positivity))
  have he' : -v = -c*κ*(q : ℝ) := by dsimp [v]; ring
  refine hmain.trans ?_
  simpa only [he',u,l,B,ω] using
    ((add_le_add hsum hstep₃).trans_eq (by ring :
      (200*Real.exp (-v)+4*Real.log K*(2*Real.exp (-v)+96*(D : ℝ)*Real.exp (-v)))+
        4*Real.log K*Real.exp (-v) = (200+4*Real.log K*(3+96*(D : ℝ)))*Real.exp (-v)))

#print axioms finiteGrowth_exponential_nearRational_long_scale

/-- The actual shifted transfer satisfies the near-rational recursion,
uniformly on compact flux-energy sets. -/
theorem shifted_nearRational_long_scale {C : ℝ} (hC : 0 < C) (D x y s : ℝ) :
    ∃ δ > 0, ∀ γ : ℝ, 0 < |γ| → |γ| < δ → ∀ {Q : Set (ℝ × ℂ)}, IsCompact Q →
      ∃ K ≥ 2, ∃ H ≥ 8, ∃ c > 0, c ≤ 1 ∧ ∀ p ∈ Q,
        let B := shiftedNormalizedCocycle C D x y s p.1 γ p.2
        let ω := longitudinalRotation p.1 1
        ∀ {κ : ℝ}, 0 < κ → κ ≤ 1 →
        ∀ {q q' N m b t : ℕ}, 0 < q' → q ∣ N → H ≤ (q : ℝ)*κ^2 →
        H*(q : ℝ) ≤ (N : ℝ)*κ^2 → 42 ≤ κ*(q : ℝ) →
        ∀ {a : ℤ}, Int.gcd (q : ℤ) a = 1 →
        |p.1-(a : ℝ)/(q : ℝ)| < (q : ℝ)⁻¹^2 →
        |p.1-(a : ℝ)/(q : ℝ)| ≤ 1/((q : ℝ)*(q' : ℝ)) →
        0 < m → (t = 1 ∨ t = 2) → m+1 = 3^b*t →
        (N : ℝ) ≤ Real.exp ((q : ℝ)/8) →
        (m : ℝ)*(N : ℝ) ≤ Real.exp (-3*(q : ℝ)/2)*(q' : ℝ) →
        Real.exp (c*κ*(q : ℝ)) ≤ (m : ℝ)+1 →
        100*κ ≤ finiteGrowth B ω N →
        (9/10 : ℝ)*finiteGrowth B ω N ≤ finiteGrowth B ω (N+N) →
        |finiteGrowth B ω ((m+1)*N)+finiteGrowth B ω N-2*finiteGrowth B ω (N+N)| ≤
          (200+4*Real.log K*(195 : ℝ))*Real.exp (-c*κ*(q : ℝ)) := by
  obtain ⟨δ₁,hδ₁,hs⟩ := shifted_normalized_large_deviation hC D x y s
  obtain ⟨δ₂,hδ₂,hdet⟩ := undivided_noncut_of_imaginary hC D x y s
  refine ⟨min δ₁ δ₂,lt_min hδ₁ hδ₂,?_⟩
  intro γ hγ hγδ Q hQ
  have hγ₁ := hγδ.trans_le (min_le_left _ _)
  have hγ₂ := hγδ.trans_le (min_le_right _ _)
  obtain ⟨K,hK,H,hH,c,hc,hdata⟩ := hs γ hγ hγ₁ hQ
  let c' := min 1 c
  have hc' : 0 < c' := lt_min zero_lt_one hc
  refine ⟨K,hK,H,hH,c',hc',min_le_left _ _,?_⟩
  intro p hp
  dsimp only
  intro κ hκ hκ₁ q q' N m b t hq' hd hqκ hNκ h42 a hagcd haq haq' hm ht hlen
    hshort hwindow hlong hpos hflat
  let A := shiftedCircleTransfer C D x y s p.1 γ p.2
  have hA := continuous_shiftedCircleTransfer C D x y s p.1 γ p.2
  have hAn (θ : 𝕋) : (A θ).det ≠ 0 := by
    obtain ⟨r,rfl⟩ := QuotientAddGroup.mk_surjective θ
    let z := (r : ℂ)+(γ : ℂ)*Complex.I
    have hz : z.im = γ := by simp [z,Complex.mul_im]
    change (shiftedCircleTransfer C D x y s p.1 γ p.2 (r : 𝕋)).det ≠ 0
    rw [shiftedCircleTransfer_repr]
    exact hdet p.1 p.2 z (hz ▸ hγ) (hz ▸ hγ₂)
  have hq : 0 < q := by
    by_contra! h
    have he : q = 0 := by omega
    norm_num [he] at h42
  have hN : q ≤ N := by
    have hHq : (q : ℝ) ≤ H*(q : ℝ) :=
      le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith)
    have hk : κ^2 ≤ 1 := by nlinarith
    have hkN := mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg (α := ℝ) N)
    have hcast : (q : ℝ) ≤ (N : ℝ) := hHq.trans (hNκ.trans (hkN.trans_eq (mul_one _)))
    exact_mod_cast hcast
  have hN₂ : H*(q : ℝ) ≤ ((N+N : ℕ) : ℝ)*κ^2 :=
    hNκ.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (sq_nonneg _))
  have hcexp : Real.exp (-c*κ*(q : ℝ)) ≤ Real.exp (-c'*κ*(q : ℝ)) := by
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right (show c' ≤ c from min_le_right _ _)
      (show 0 ≤ κ*(q : ℝ) by positivity)
    nlinarith only [h]
  obtain ⟨_,_,hK',hb⟩ := hdata p hp
  have h := finiteGrowth_exponential_nearRational_long_scale A p.1
    (shiftedCircleTransfer_polynomial C D x y s p.1 γ p.2) hA hAn hK hK'
    hq hq' hd hN hm ht hlen hκ hκ₁ hc' (min_le_left _ _) h42 haq' hshort hwindow hlong
    hpos hflat ((hb hκ hκ₁ hqκ hNκ hagcd haq).trans hcexp) ((hb hκ hκ₁ hqκ hN₂ hagcd haq).trans hcexp)
  simpa [A,shiftedNormalizedCocycle,show (3+96*(2 : ℝ)) = 195 by norm_num] using h

#print axioms shifted_nearRational_long_scale
end ExtendedHarper
