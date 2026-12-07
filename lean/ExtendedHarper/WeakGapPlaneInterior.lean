import ExtendedHarper.InteriorResponse
import ExtendedHarper.MainTheorem

/-! The plane site resolvent and the column norm of Corollary A.3. -/

noncomputable section
namespace ExtendedHarper
set_option maxHeartbeats 1200000

open Filter Set Topology MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator

local notation "𝕋" => AddCircle PhasePeriod
local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)

private theorem fourier_re (m : ℤ) (φ : ℝ) :
    (fourier m (φ : 𝕋)).re = Real.cos ((m : ℝ)*φ) := by
  have h : fourier m (φ : 𝕋) = Reflection.phase ((m : ℝ)*φ) := by
    rw [fourier_coe_apply, Reflection.phase]
    congr 1
    unfold PhasePeriod
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  rw [h, Reflection.phase, Complex.exp_ofReal_mul_I_re]

private theorem plane_average_actual (α : ℝ) (hα : Irrational α) (t : Hoppings)
    (z X ε : ℂ) (m : ℤ) (hm : m ≠ 0) (vel M : ℝ)
    (hz : z ∉ spectrum ℂ (hamiltonian α t))
    (hresponse : ∀ φ : ℝ,
      ‖resolvent (diagonalJacobiOperator α t (φ : 𝕋)) z rowOrigin 0 -
        (-(X+ε*(Real.cos ((m : ℝ)*φ) : ℂ))/((vel : ℂ)*responseBranch X))‖ ≤ M) :
    ‖originTrace (resolvent (hamiltonian α t) z) -
      (-X/((vel : ℂ)*responseBranch X))‖ ≤ M := by
  let J (φ : 𝕋) := diagonalJacobiOperator α t φ
  let G (φ : 𝕋) := resolvent (J φ) z rowOrigin 0
  have hJ (φ : 𝕋) : z ∉ spectrum ℂ (J φ) := by
    change z ∉ spectrum ℂ (diagonalJacobiOperator α t φ)
    rwa [diagonalJacobi_spectrum_eq_plane α hα]
  have hRc : Continuous (fun φ => resolvent (J φ) z) := by
    apply continuous_iff_continuousAt.mpr
    intro φ
    let A : 𝕋 → RowOperator := fun ψ => algebraMap ℂ RowOperator z - J ψ
    have hc : Continuous A := continuous_const.sub (diagonalJacobiOperator_continuous α t)
    have hh : IsUnit (A φ) := spectrum.notMem_iff.mp (hJ φ)
    have hr : ContinuousAt Ring.inverse (A φ) := hh.unit_spec ▸ NormedRing.inverse_continuousAt hh.unit
    exact hr.comp hc.continuousAt
  have hGc : Continuous G :=
    (lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 0).continuous.comp (hRc.clm_apply continuous_const)
  have hGi : Integrable G μ₀ := hGc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let Z := (vel : ℂ)*responseBranch X
  have hB (φ : 𝕋) : ‖G φ - (-X/Z + (-ε/Z)*((fourier m φ).re : ℂ))‖ ≤ M := by
    obtain ⟨ψ,rfl⟩ := QuotientAddGroup.mk_surjective φ
    rw [fourier_re]
    have he : -X/Z+(-ε/Z)*(Real.cos ((m : ℝ)*ψ) : ℂ) =
        -(X+ε*(Real.cos ((m : ℝ)*ψ) : ℂ))/Z := by ring
    rw [he]
    exact hresponse ψ
  rw [planeGreen_complex_phase_mean α hα t hz]
  exact weakVacancy_average_error hm hGi (-X/Z) (-ε/Z) M hB

private theorem resolvent_of_scaled_interior
    (H : PlaneOperator) (hH : IsSelfAdjoint H) (l r e μ a : ℝ) (hg : BoundedGap H l r)
    (hμ : 0 < μ) (hL : l < e-μ*a) (hR : e+μ*a < r)
    (z : ℂ) (hz : |z.re| ≤ a) :
    (e : ℂ)+(μ : ℂ)*z ∉ spectrum ℂ H := by
  intro hs
  rw [← hH.spectrumRestricts.algebraMap_image] at hs
  obtain ⟨x,hx,hxe⟩ := hs
  have hX : x = e+μ*z.re := by
    have h := congrArg Complex.re hxe
    change (x : ℂ).re = ((e : ℂ)+(μ : ℂ)*z).re at h
    simpa only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using h
  have hl : l < x := by
    rw [hX]
    linarith only [hL,mul_le_mul_of_nonneg_left (abs_le.mp hz).1 hμ.le]
  have hr : x < r := by
    rw [hX]
    linarith only [hR,mul_le_mul_of_nonneg_left (abs_le.mp hz).2 hμ.le]
  exact (hg.2.2.2 x hl hr) ((spectrum.algebraMap_mem_iff ℂ).mpr hx)

/-- Uniform interior response on a specified crossing centre. The norm
estimate is relative to the printed leading term `1/(v μ Y^3)`. -/
def WeakPlaneInteriorAt (α C D x y : ℝ) (n m : ℤ) (e : ℝ → ℝ) : Prop :=
  let h := m.natAbs
  let A := leadingAmplitude α n m C D x y
  let v := responseVelocity α C n m
  ∀ δ ∈ Ioo (0 : ℝ) 1, ∃ K ≥ 0, ∀ᶠ s in 𝓝[>] (0 : ℝ),
    let H := hamiltonian α (restoringHops C D x y s)
    let μ := |A| *s^h
    ∀ X : ℝ, |X| ≤ 1-δ →
      let E := e s+μ*X
      let Y := Real.sqrt (1-X^2)
      (E : ℂ) ∉ spectrum ℂ H ∧
      |planeRealGreen H E+X/(v*Y)| ≤ K*s ∧
      |(v*μ*Y^3)*‖resolvent H (E : ℂ) origin‖^2-1| ≤ K*s

theorem weakGap_plane_interior (α : ℝ) (hα : Irrational α) (n m : ℤ)
    (hh : 0 < m.natAbs) (C D x y : ℝ) (hC : 0 < C)
    (hA : leadingAmplitude α n m C D x y ≠ 0)
    (e : ℝ → ℝ) (hedge : ∃ K ≥ 0, WeakEdgesAt α C D x y n m e K)
    (hresponse : WeakResponseAt α C D x y n m e) :
    WeakPlaneInteriorAt α C D x y n m e := by
  unfold WeakPlaneInteriorAt
  intro h A v δ hδ
  have hm : m ≠ 0 := Int.natAbs_pos.mp hh
  have hv : 0 < v := responseVelocity_pos α C hα hC n m hh
  let a₀ := 1-δ
  let a := 1-δ/2
  have ha₀ : 0 ≤ a₀ := by dsimp [a₀]; linarith [hδ.2]
  have haa : a₀ < a := by dsimp [a₀,a]; linarith [hδ.1]
  have ha : a < 1 := by dsimp [a]; linarith [hδ.1]
  obtain ⟨ρ,hρ,hball⟩ := responseBranch_rectangle_cauchy ha₀ haa (by norm_num : (0:ℝ)<1/4)
  obtain ⟨G,hG,hresponse⟩ := hresponse (δ/2)
    ⟨half_pos hδ.1,by linarith [hδ.2]⟩
  obtain ⟨K,hK,hedge⟩ := hedge
  unfold WeakEdgesAt at hedge
  have hid : Tendsto (fun s : ℝ => s) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hsmall : ∀ᶠ s in 𝓝[>] (0 : ℝ), K*s^2 < (1-a)*|A| := by
    have ht : Tendsto (fun s : ℝ => K*s^2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero] using (hid.pow 2).const_mul K
    exact ht.eventually (eventually_lt_nhds (mul_pos (sub_pos.mpr ha) (abs_pos.mpr hA)))
  have hpos : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s := self_mem_nhdsWithin
  let B := G+v*(G/ρ)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨B,hB,?_⟩
  filter_upwards [hedge,hresponse,hsmall,hpos] with s hsE hsG hsK hs
  let t := restoringHops C D x y s
  let H := hamiltonian α t
  let N := (n : ℝ)+(m : ℝ)*α
  let l := leftEdge H N
  let r := rightEdge H N
  let μ := |A| *s^h
  have hμ : 0 < μ := by dsimp [μ]; positivity
  obtain ⟨_,hg,_,_,hL,hR,_⟩ := hsE
  have hwidth : K*s^(h+2) < (1-a)*μ := by
    have hpw := mul_lt_mul_of_pos_right hsK (pow_pos hs h)
    change K*s^(h+2) < (1-a)*(|A| * s^h)
    rw [pow_add]
    nlinarith only [hpw]
  have hl : l < e s-μ*a := by
    have hL' := (abs_le.mp hL).2
    change l-(e s-μ) ≤ K*s^(h+2) at hL'
    nlinarith only [hL',hwidth]
  have hr : e s+μ*a < r := by
    have hR' := (abs_le.mp hR).1
    change -(K*s^(h+2)) ≤ r-(e s+μ) at hR'
    nlinarith only [hR',hwidth]
  have hres (z : ℂ) (hz : |z.re| ≤ a) : (e s : ℂ)+(μ : ℂ)*z ∉ spectrum ℂ H :=
    resolvent_of_scaled_interior H (hamiltonian_selfAdjoint α t) l r (e s) μ a hg hμ hl hr z hz
  have havg (z : ℂ) (hZ : |z.re| ≤ a) (hI : |z.im| ≤ 1/4) :
      ‖originTrace (resolvent H ((e s : ℂ)+(μ : ℂ)*z)) -
        (-z/((v : ℂ)*responseBranch z))‖ ≤ G*s :=
    plane_average_actual α hα t _ z ((A/|A| : ℝ) : ℂ) m hm v (G*s)
      (hres z hZ) (fun φ => (hsG.1 z hZ hI φ).2)
  dsimp only
  intro X hX
  let Y := Real.sqrt (1-X^2)
  let E := e s+μ*X
  have hXa : |X| < 1 := (hX.trans_lt haa).trans ha
  have hY : 0 < Y := Real.sqrt_pos.mpr (by nlinarith [sq_abs X,abs_nonneg X])
  have hY1 : Y ≤ 1 := by
    dsimp [Y]
    simpa using Real.sqrt_le_sqrt (sub_le_self (1 : ℝ) (sq_nonneg X))
  have hYpow : 0 < Y^3 := pow_pos hY _
  have hYpow1 : Y^3 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ hY.le hY1 3
  have hE : (E : ℂ) ∉ spectrum ℂ H := by
    simpa only [E,Complex.ofReal_add,Complex.ofReal_mul] using
      hres (X : ℂ) (by simpa only [Complex.ofReal_re] using hX.trans haa.le)
  obtain ⟨hGreen,hNorm⟩ := interiorProfile_norm H (hamiltonian_selfAdjoint α t)
    (e s) μ v a₀ a (1/4) (G*s) ρ hv ha₀ haa ha (by norm_num) hρ hball
    (fun z hz _ => hres z hz) havg X hX
  refine ⟨hE,hGreen.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hs.le),?_⟩
  have heq : (v*μ*Y^3)*‖resolvent H (E : ℂ) origin‖^2-1 =
      (v*μ*‖resolvent H (E : ℂ) origin‖^2-1/Y^3)*Y^3 := by
    field_simp [hY.ne']
  rw [heq,abs_mul,abs_of_pos hYpow]
  calc
    _ ≤ |v*μ*‖resolvent H (E : ℂ) origin‖^2-1/Y^3| :=
      mul_le_of_le_one_right (abs_nonneg _) hYpow1
    _ ≤ v*(G*s/ρ) := hNorm
    _ = (v*(G/ρ))*s := by ring
    _ ≤ B*s := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hG) hs.le

end ExtendedHarper
