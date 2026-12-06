import ExtendedHarper.AvalancheScaleStep
import ExtendedHarper.AvalancheTripleBlocks

/-! Long scale step assuming a single good phase set along the chain.
The near-rational argument still has to supply such a set. -/

noncomputable section
namespace ExtendedHarper
open MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator
local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)
set_option maxHeartbeats 1200000

theorem avalanche_long_good_phase {A : JacobiCocycle} {ω : AddCircle PhasePeriod}
    {κ : ℝ} (hκ : 0 < κ) {N m s t : ℕ} (hN : 0 < N) (hm : 0 < m)
    (ht : t = 1 ∨ t = 2) (hlen : m+1 = 3^s*t)
    (hdet : ∀ φ, ‖(A φ).det‖ = 1)
    (hpos : 100*κ ≤ finiteGrowth A ω N)
    (hflat : (9/10 : ℝ)*finiteGrowth A ω N ≤ finiteGrowth A ω (N+N))
    (hmass : 2048 ≤ Real.exp ((N : ℝ)*finiteGrowth A ω N/2))
    (φ : AddCircle PhasePeriod)
    (hg : ∀ k < m+1, |pointGrowth A ω N (φ+(k*N) • ω)-finiteGrowth A ω N| ≤ κ)
    (hg2 : ∀ k < m, |pointGrowth A ω (N+N) (φ+(k*N) • ω)-finiteGrowth A ω (N+N)| ≤ κ) :
    |avalancheCocycleDefect A ω N m φ| ≤
      200*((m : ℝ)+1)/Real.exp ((N : ℝ)*finiteGrowth A ω N/2) := by
  let μ := Real.exp ((N : ℝ)*finiteGrowth A ω N/2)
  let B (k : ℕ) := jacobiCocycleProduct A ω N (φ+(k*N) • ω)
  have hμ : 0 < μ := Real.exp_pos _
  have hd (k : ℕ) : ‖(B k).det‖ = 1 := norm_det_cocycleProduct_one A ω hdet _ _
  have hpair (k : ℕ) : B (k+1)*B k = jacobiCocycleProduct A ω (N+N) (φ+(k*N) • ω) := by
    rw [jacobiCocycleProduct_add]
    simp only [B,Nat.add_mul,one_mul,add_nsmul,add_assoc]
  obtain ⟨hlarge,hpairs⟩ := avalanche_good_bounds hκ hN hm hdet hpos hflat φ hg hg2
  have hB (k : ℕ) : 0 < ‖B k‖ := by
    apply norm_pos_iff.mpr
    intro hz
    simpa [hz] using hd k
  have hP (k : ℕ) : 0 < ‖B (k+1)*B k‖ := by
    apply norm_pos_iff.mpr
    intro hz
    have hn : ‖(B (k+1)*B k).det‖ = 1 := by simp only [Matrix.det_mul,norm_mul,hd,mul_one]
    simpa [hz] using hn
  have hgood : AvalancheGood B 0 (m+1) μ := by
    constructor
    · intro j hj
      simpa only [Nat.zero_add] using hlarge j hj
    · intro j hj
      have hp := hpairs j (by omega)
      change (Real.sqrt μ)⁻¹ ≤ ‖jacobiCocycleProduct A ω (N+N) (φ+(j*N) • ω)‖ /
        (‖B (j+1)‖*‖B j‖) at hp
      rw [← hpair j] at hp
      have hl := Real.log_le_log (inv_pos.mpr (Real.sqrt_pos.mpr hμ)) hp
      rw [Real.log_inv,Real.log_sqrt hμ.le,Real.log_div (hP j).ne'
        (mul_pos (hB (j+1)) (hB j)).ne',Real.log_mul (hB (j+1)).ne' (hB j).ne'] at hl
      simp only [Nat.zero_add,avalancheLogLoss,avalancheLogSize]
      linarith only [hl]
  have h := avalanche_long_triple_error B hd s 0 t ht hmass (hlen ▸ hgood)
  rw [← hlen,avalancheError_eq_shortExpr B 0 m hm] at h
  simp only [Nat.zero_add,hpair,avalancheLogSize,avalancheSegment,Nat.cast_add,Nat.cast_one] at h
  change |Real.log ‖avalancheProduct B (m+1)‖ + _ - _| ≤ _ at h
  have hProd : avalancheProduct B (m+1) = jacobiCocycleProduct A ω ((m+1)*N) φ :=
    avalancheProduct_eq_cocycle_blocks A ω N (m+1) φ
  rw [hProd] at h
  exact h

theorem finiteGrowth_long_scale_step (A : JacobiCocycle) (ω : AddCircle PhasePeriod)
    (hc : Continuous A) {K : ℝ} (hK : 2 ≤ K)
    (hdet : ∀ φ, ‖(A φ).det‖ = 1) (hA : ∀ φ, ‖A φ‖ ≤ K)
    {κ ε : ℝ} (hκ : 0 < κ) {N m s t : ℕ} (hN : 0 < N) (hm : 0 < m)
    (ht : t = 1 ∨ t = 2) (hlen : m+1 = 3^s*t)
    (hpos : 100*κ ≤ finiteGrowth A ω N)
    (hflat : (9/10 : ℝ)*finiteGrowth A ω N ≤ finiteGrowth A ω (N+N))
    (hmass : 2048 ≤ Real.exp ((N : ℝ)*finiteGrowth A ω N/2))
    {bad : Set (AddCircle PhasePeriod)} (hbad : MeasurableSet bad) (hmeasure : (μ₀).real bad ≤ ε)
    (hg : ∀ φ ∉ bad, ∀ k < m+1, |pointGrowth A ω N (φ+(k*N) • ω)-finiteGrowth A ω N| ≤ κ)
    (hg2 : ∀ φ ∉ bad, ∀ k < m,
      |pointGrowth A ω (N+N) (φ+(k*N) • ω)-finiteGrowth A ω (N+N)| ≤ κ) :
    |finiteGrowth A ω ((m+1)*N)+finiteGrowth A ω N-2*finiteGrowth A ω (N+N)| ≤
      200/(Real.exp ((N : ℝ)*finiteGrowth A ω N/2)*(N : ℝ)) +
        4*Real.log K*ε + 4*Real.log K/((m : ℝ)+1) := by
  exact finiteGrowth_scale_step_of_badSet A ω hc hK hdet hA hN hm (by norm_num) (Real.exp_pos _)
    hbad hmeasure (fun φ hφ => avalanche_long_good_phase hκ hN hm ht hlen hdet hpos hflat hmass
      φ (hg φ hφ) (hg2 φ hφ))

#print axioms avalanche_long_good_phase
#print axioms finiteGrowth_long_scale_step
end ExtendedHarper
