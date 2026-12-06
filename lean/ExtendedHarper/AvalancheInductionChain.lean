import ExtendedHarper.AvalancheScaleInduction

/-! Iterate a scale transition with an optional terminal rational state.
A summable budget keeps the positivity and flatness hypotheses valid. -/

noncomputable section
namespace ExtendedHarper
open Filter Topology
set_option maxHeartbeats 1200000

theorem avalanche_geometric_prefix {r : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1) (n : ℕ) :
    (∑ j ∈ Finset.range n, r^j) ≤ 1/(1-r) := by
  rw [geom_sum_eq hr₁.ne,show (r^n-1)/(r-1) = (1-r^n)/(1-r) by rw [← neg_div_neg_eq]; ring]
  exact div_le_div_of_nonneg_right (sub_le_self _ (pow_nonneg hr _)) (sub_nonneg.mpr hr₁.le)

theorem avalanche_induction_chain {L : ℕ → ℝ} {l κ δ r : ℝ} {q₀ N₀ : ℕ}
    (hl : Tendsto L atTop (𝓝 l)) (hκ : 0 < κ)
    (hδ : 0 ≤ δ) (hr : 0 ≤ r) (hr₁ : r < 1)
    (hbudget : 3*δ/(1-r) ≤ κ)
    (hpos : 100*κ ≤ L N₀) (hflat : (9/10 : ℝ)*L N₀ ≤ L (N₀+N₀))
    (hcenter : 121*κ ≤ avalancheScaleCenter L N₀)
    (Valid : ℕ → ℕ → Prop) (hvalid : Valid q₀ N₀)
    (hstep : ∀ q N, q₀ ≤ q → Valid q N →
      100*κ ≤ L N → (9/10 : ℝ)*L N ≤ L (N+N) →
      120*κ ≤ avalancheScaleCenter L N →
      (|l-avalancheScaleCenter L N| ≤ δ*r^(q-q₀)) ∨
      ∃ p > q, ∃ T > N, Valid p T ∧ AvalancheScaleBridge L N T (δ*r^(q-q₀))) :
    |l-avalancheScaleCenter L N₀| ≤ 3*δ/(1-r) := by
  classical
  by_contra! hfail
  let S (i : ℕ) := ∑ j ∈ Finset.range i, δ*r^j
  have hs (i : ℕ) : 3*S i ≤ 3*δ/(1-r) := by
    dsimp [S]
    rw [← Finset.mul_sum,← mul_assoc,div_eq_mul_inv (3*δ)]
    exact mul_le_mul_of_nonneg_left ((avalanche_geometric_prefix hr hr₁ i).trans_eq (one_div _))
      (mul_nonneg (by norm_num) hδ)
  have hδκ : δ ≤ κ := by
    have hh := hs 1
    simp only [S,Finset.sum_range_one,pow_zero,mul_one] at hh
    linarith only [hh,hbudget,hδ]
  let Good (i : ℕ) (s : ℕ × ℕ) :=
    q₀+i ≤ s.1 ∧ N₀+i ≤ s.2 ∧ Valid s.1 s.2 ∧
    100*κ ≤ L s.2 ∧ (9/10 : ℝ)*L s.2 ≤ L (s.2+s.2) ∧
    |avalancheScaleCenter L s.2-avalancheScaleCenter L N₀| ≤ 3*S i
  let State (i : ℕ) := {s : ℕ × ℕ // Good i s}
  have hinit : Good 0 (q₀,N₀) := by simp [Good,S,hvalid,hpos,hflat]
  have hnext (i : ℕ) (s : State i) :
      ∃ t : State (i+1), AvalancheScaleBridge L s.val.2 t.val.2 (δ*r^i) := by
    obtain ⟨hq,hn,hv,hp,hf,hd⟩ := s.property
    let q := s.val.1
    let N := s.val.2
    have hq' : q₀ ≤ q := by dsimp [q]; omega
    have hc : 120*κ ≤ avalancheScaleCenter L N := by
      have hh := (abs_le.mp hd).1
      change -(3*S i) ≤ avalancheScaleCenter L N - avalancheScaleCenter L N₀ at hh
      linarith only [hh,hs i,hbudget,hcenter]
    have he : δ*r^(q-q₀) ≤ δ*r^i := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hr hr₁.le (by dsimp [q]; omega)) hδ
    rcases hstep q N hq' hv hp hf hc with h | ⟨p,hp',T,hT,hv',hb⟩
    · exfalso
      have hterm : |l-avalancheScaleCenter L N₀| ≤ δ*r^i+3*S i := by
        rw [show l-avalancheScaleCenter L N₀ =
          (l-avalancheScaleCenter L N)+(avalancheScaleCenter L N-avalancheScaleCenter L N₀) by ring]
        exact (abs_add_le ..).trans (add_le_add (h.trans he) hd)
      have hs' : S (i+1) = S i+δ*r^i := Finset.sum_range_succ _ _
      exact (not_lt_of_ge (hterm.trans (by
        linarith only [hs (i+1),hs',mul_nonneg hδ (pow_nonneg hr i)]))) hfail
    · have hb' : AvalancheScaleBridge L N T (δ*r^i) := ⟨hb.1.trans he,hb.2.trans he⟩
      have hE : δ*r^i ≤ κ := (mul_le_of_le_one_right hδ (pow_le_one₀ hr hr₁.le)).trans hδκ
      have hguard := hb'.guard (κ := κ) (by linarith only [hE,hκ])
        (by linarith only [hc,hE,hκ])
      have hdrift : |avalancheScaleCenter L T-avalancheScaleCenter L N₀| ≤ 3*S (i+1) := by
        rw [show avalancheScaleCenter L T-avalancheScaleCenter L N₀ =
          (avalancheScaleCenter L T-avalancheScaleCenter L N)+(avalancheScaleCenter L N-avalancheScaleCenter L N₀) by ring]
        exact (abs_add_le ..).trans ((add_le_add hb'.center_le hd).trans_eq
          (by dsimp [S]; rw [Finset.sum_range_succ]; ring))
      exact ⟨⟨(p,T),by
        refine ⟨?_,?_,hv',hguard.1,hguard.2,hdrift⟩
        · change q₀+(i+1) ≤ p; dsimp [q] at hp'; omega
        · change N₀+(i+1) ≤ T; dsimp [N] at hT; omega⟩,hb'⟩
  let next (i : ℕ) (s : State i) : State (i+1) := (hnext i s).choose
  let curr : (i : ℕ) → State i := Nat.rec ⟨(q₀,N₀),hinit⟩ next
  let N (i : ℕ) := (curr i).val.2
  have hNtop : Tendsto N atTop atTop := by
    apply tendsto_atTop_mono (f := id) _ tendsto_id
    intro i
    have ht := (curr i).property.2.1
    change i ≤ (curr i).val.2
    exact (Nat.le_add_left ..).trans ht
  have hst (i : ℕ) : AvalancheScaleBridge L (N i) (N (i+1)) (δ*r^i) := (hnext i (curr i)).choose_spec
  exact hfail.not_ge (avalanche_scale_center_limit N hNtop hl hδ hr hr₁ hst)

#print axioms avalanche_induction_chain
end ExtendedHarper
