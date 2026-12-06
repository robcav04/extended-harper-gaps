import ExtendedHarper.TransferStripFourier
import ExtendedHarper.OrbitFejer

/-! The Fourier decay and the smoothing error on the exact phase
circle used by the Jacobi growth arguments. -/

noncomputable section
namespace ExtendedHarper
open Set MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator
local instance : Fact (0 < PhasePeriod) := phasePeriod_pos
set_option maxHeartbeats 1000000

def shiftedFiniteHilbertLog (C D x y s α γ : ℝ) (z : ℂ) (N : ℕ) (φ : PhaseCircle) : ℝ :=
  determinantNormalizedHilbertLog
    (jacobiCocycleProduct (shiftedCircleTransfer C D x y s α γ z)
      (longitudinalRotation α 1) N φ) N

theorem shiftedFiniteHilbertLog_repr (C D x y s α γ : ℝ) (z : ℂ) (N : ℕ) (t : ℝ) :
    shiftedFiniteHilbertLog C D x y s α γ z N (t : PhaseCircle) =
      determinantNormalizedHilbertLog (complexTransferProduct C D x y s α z N
        ((t : ℂ)+(γ : ℂ)*Complex.I)) N := by
  rw [shiftedFiniteHilbertLog,complexTransferProduct_repr]

theorem shifted_transfer_circle_fourier_bound {C : ℝ} (hC : 0 < C) (D x y s : ℝ) :
    ∃ δ > 0, ∀ γ : ℝ, 0 < |γ| → |γ| < δ → ∀ {K : Set (ℝ × ℂ)}, IsCompact K →
      ∃ R > 0, ∀ p ∈ K, ∀ N : ℕ, 0 < N → ∀ m : ℤ, m ≠ 0 →
        ‖fourierCoeff (fun φ => (shiftedFiniteHilbertLog C D x y s p.1 γ p.2 N φ : ℂ)) m‖ ≤
          R/(m.natAbs : ℝ) := by
  obtain ⟨δ,hδ,hh⟩ := shifted_transfer_hilbert_fourier_bound hC D x y s
  refine ⟨δ,hδ,?_⟩
  intro γ hγ hγδ K hK
  obtain ⟨R,hR,hf⟩ := hh γ hγ hγδ hK
  refine ⟨R,hR,?_⟩
  intro p hp N hN m hm
  let f (t : ℝ) : ℂ := (determinantNormalizedHilbertLog
    (complexTransferProduct C D x y s p.1 p.2 N ((t : ℂ)+(γ : ℂ)*Complex.I)) N : ℂ)
  have h : (fun φ => (shiftedFiniteHilbertLog C D x y s p.1 γ p.2 N φ : ℂ)) =
      AddCircle.liftIoc PhasePeriod 0 f := by
    funext φ
    let r := AddCircle.equivIoc PhasePeriod 0 φ
    have he : ((r : ℝ) : PhaseCircle) = φ := AddCircle.coe_equivIoc
    rw [← he,AddCircle.liftIoc_coe_apply r.property,shiftedFiniteHilbertLog_repr]
  rw [h,fourierCoeff_liftIoc_eq]
  simpa only [f,zero_add,PhasePeriod] using hf p hp N hN m hm

theorem shiftedFiniteHilbertLog_continuous_noncut (C D x y s α γ : ℝ) (z : ℂ) (N : ℕ)
    (hd : ∀ φ, (shiftedCircleTransfer C D x y s α γ z φ).det ≠ 0) :
    Continuous (shiftedFiniteHilbertLog C D x y s α γ z N) := by
  let M := jacobiCocycleProduct (shiftedCircleTransfer C D x y s α γ z) (longitudinalRotation α 1) N
  have hMd (φ : PhaseCircle) : (M φ).det ≠ 0 := jacobiCocycleProduct_det_ne_zero _ _ hd N φ
  have hn (φ : PhaseCircle) : M φ ≠ 0 := fun he => hMd φ (by rw [he,Matrix.det_zero])
  have hM := continuous_jacobiCocycleProduct (continuous_shiftedCircleTransfer C D x y s α γ z)
    (longitudinalRotation α 1) N
  have he (i j : Fin 2) : Continuous (fun φ => M φ i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp hM)
  have hd' : Continuous (fun φ => (M φ).det) := by
    simp only [Matrix.det_fin_two]
    exact ((he 0 0).mul (he 1 1)).sub ((he 0 1).mul (he 1 0))
  have h₁ : Continuous (fun φ => Real.log ‖transferHilbert (M φ)‖) :=
    (transferHilbert.continuous.comp hM).norm.log (fun φ => by
      change ‖transferHilbert (M φ)‖ ≠ 0
      intro he
      apply hn φ
      apply transferHilbert_injective
      rw [map_zero]
      exact norm_eq_zero.mp he)
  have h₂ : Continuous (fun φ => Real.log ‖(M φ).det‖) :=
    hd'.norm.log (fun φ => norm_ne_zero_iff.mpr (hMd φ))
  exact (h₁.sub (h₂.div_const 2)).div_const N

#print axioms shifted_transfer_circle_fourier_bound

theorem normalized_operator_log_rotation_bound (A : JacobiCocycle) (ω : PhaseCircle)
    (hd : ∀ φ, (A φ).det ≠ 0) {K D : ℝ} (hK : 1 ≤ K)
    (hN : ∀ φ, ‖A φ‖ ≤ K) (hI : ∀ φ, ‖(A φ)⁻¹‖ ≤ K)
    (hD : ∀ φ, |Real.log ‖(A φ).det‖| ≤ D)
    (N : ℕ) (hNpos : 0 < N) (φ : PhaseCircle) :
    |determinantNormalizedLog (jacobiCocycleProduct A ω N (φ+ω)) N -
       determinantNormalizedLog (jacobiCocycleProduct A ω N φ) N| ≤
      (2*Real.log K+D)/(N : ℝ) := by
  let P := jacobiCocycleProduct A ω N φ
  let Q := jacobiCocycleProduct A ω N (φ+ω)
  let L := A φ
  let R := A (φ+N • ω)
  have he : Q*L = R*P := jacobiCocycleProduct_shift_mul A ω N φ
  have hb : ‖Q.det‖*‖L.det‖ = ‖R.det‖*‖P.det‖ := by
    have hh := congrArg (fun B : TransferMatrix => ‖B.det‖) he
    simpa only [Matrix.det_mul,norm_mul] using hh
  have hprod (ψ : PhaseCircle) :
      ‖(jacobiCocycleProduct A ω N ψ).det‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (jacobiCocycleProduct_det_ne_zero _ _ hd _ _)
  have hlog := congrArg Real.log hb
  rw [Real.log_mul (hprod (φ+ω)) (norm_ne_zero_iff.mpr (hd φ)),
    Real.log_mul (norm_ne_zero_iff.mpr (hd (φ+N • ω))) (hprod φ)] at hlog
  have hl : Real.log ‖Q.det‖-Real.log ‖P.det‖ = Real.log ‖R.det‖-Real.log ‖L.det‖ := by linarith
  have hdl : |Real.log ‖Q.det‖-Real.log ‖P.det‖| ≤ 2*D := by
    rw [hl]
    exact (abs_sub _ _).trans ((add_le_add (hD _) (hD _)).trans_eq (by ring))
  have hM : |Real.log ‖Q‖-Real.log ‖P‖| ≤ 2*Real.log K :=
    jacobiCocycle_logNorm_rotation_le A ω hd hK hN hI N φ
  have hN' : 0 < (N : ℝ) := Nat.cast_pos.mpr hNpos
  change |determinantNormalizedLog Q N - determinantNormalizedLog P N| ≤ _
  unfold determinantNormalizedLog
  rw [← sub_div,abs_div,abs_of_pos hN']
  apply div_le_div_of_nonneg_right _ hN'.le
  rw [show (Real.log ‖Q‖-Real.log ‖Q.det‖/2)-(Real.log ‖P‖-Real.log ‖P.det‖/2) =
    (Real.log ‖Q‖-Real.log ‖P‖) - (Real.log ‖Q.det‖-Real.log ‖P.det‖)/2 by ring]
  refine (abs_sub _ _).trans (add_le_add hM ?_)
  rw [abs_div,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact (div_le_div_of_nonneg_right hdl (by norm_num)).trans_eq (by ring)

#print axioms normalized_operator_log_rotation_bound

theorem hilbert_log_signed_rotation_bound (A : JacobiCocycle) (ω : PhaseCircle)
    (hd : ∀ φ, (A φ).det ≠ 0) {K D : ℝ} (hK : 1 ≤ K)
    (hN : ∀ φ, ‖A φ‖ ≤ K) (hI : ∀ φ, ‖(A φ)⁻¹‖ ≤ K)
    (hD : ∀ φ, |Real.log ‖(A φ).det‖| ≤ D)
    (N : ℕ) (hNpos : 0 < N) (j : ℤ) (φ : PhaseCircle) :
    |determinantNormalizedHilbertLog (jacobiCocycleProduct A ω N (φ+j • ω)) N -
       determinantNormalizedHilbertLog (jacobiCocycleProduct A ω N φ) N| ≤
      ((j.natAbs : ℝ)*(2*Real.log K+D)+2*Real.log 4)/(N : ℝ) := by
  let P := jacobiCocycleProduct A ω N
  let f (x : PhaseCircle) := determinantNormalizedLog (P x) N
  let g (x : PhaseCircle) := determinantNormalizedHilbertLog (P x) N
  let c := (2*Real.log K+D)/(N : ℝ)
  have hstep (x : PhaseCircle) : |f (x+ω)-f x| ≤ c :=
    normalized_operator_log_rotation_bound A ω hd hK hN hI hD N hNpos x
  have hnat (k : ℕ) (x : PhaseCircle) : |f (x+k • ω)-f x| ≤ (k : ℝ)*c := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [succ_nsmul,← add_assoc,Nat.cast_succ,add_mul,one_mul]
      have he : f (x+k • ω+ω)-f x = (f (x+k • ω+ω)-f (x+k • ω))+(f (x+k • ω)-f x) := by ring
      rw [he,add_comm ((k : ℝ)*c)]
      exact (abs_add_le _ _).trans (add_le_add (hstep _) ih)
  have hs : |f (φ+j • ω)-f φ| ≤ (j.natAbs : ℝ)*c := by
    obtain ⟨k,rfl | rfl⟩ := j.eq_nat_or_neg
    · simpa only [Int.natAbs_natCast,natCast_zsmul] using hnat k φ
    · have hh := hnat k (φ-(k • ω))
      rw [sub_add_cancel,abs_sub_comm] at hh
      simpa only [sub_eq_add_neg,Int.natAbs_neg,Int.natAbs_natCast,neg_zsmul,natCast_zsmul] using hh
  have herror (x : PhaseCircle) : |g x-f x| ≤ Real.log 4/(N : ℝ) :=
    determinantNormalizedHilbert_error (fun hz =>
      jacobiCocycleProduct_det_ne_zero A ω hd N x (by change (P x).det = 0; rw [hz,Matrix.det_zero])) hNpos
  change |g (φ+j • ω)-g φ| ≤ _
  rw [show g (φ+j • ω)-g φ = (g (φ+j • ω)-f (φ+j • ω))+
    (f (φ+j • ω)-f φ)+(f φ-g φ) by ring]
  have hback : |f φ-g φ| ≤ Real.log 4/(N : ℝ) := by rw [abs_sub_comm]; exact herror φ
  exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add (herror _) hs)) hback)).trans_eq (by dsimp only [c]; ring)

#print axioms hilbert_log_signed_rotation_bound
end ExtendedHarper
