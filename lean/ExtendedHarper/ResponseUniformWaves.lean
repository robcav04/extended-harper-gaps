import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import ExtendedHarper.ResponseComplexRemainder
import ExtendedHarper.WeakGapFilling
import ExtendedHarper.CrossingQuadraticGraph
import ExtendedHarper.EffectivePair
import ExtendedHarper.AmplitudeParity
import ExtendedHarper.WeakEdgesLocal
import ExtendedHarper.TransferHilbertEnergy
import ExtendedHarper.GuardLeakage
import ExtendedHarper.FinitePath
import ExtendedHarper.FiniteMinMax

/-! The two weak waves use the same tuned graph as the physical
labeled weak-gap theorem. Uniformity comes from one finite-block
neighborhood and the signed assignment of the two free carriers. -/

noncomputable section
namespace ExtendedHarper
open Filter Topology Set
open scoped Matrix Matrix.Norms.Operator ComplexConjugate BigOperators NNReal
local notation "Params" => ComplexResponseParameters

/-- Guarded carrier order at the signed label and the exact
two real free velocities at those two carrier indices. -/
theorem responseActual_order_speed (α C : ℝ) (n m : ℤ)
    (hC : 0 < C) (hh : 0 < m.natAbs)
    (hN₀ : 0 < (n : ℝ)+(m : ℝ)*α) (hN₁ : (n : ℝ)+(m : ℝ)*α < 1) :
    let h := m.natAbs
    let R := 1-n
    let w := Real.pi*α
    let k := Real.pi*(1-((n : ℝ)+(m : ℝ)*α))
    let vStar := 2*C*Real.sin k
    0 < vStar ∧ ∃ iPlus iMinus : Fin 2,
      iPlus ≠ iMinus ∧ resonantHarmonic h iMinus-resonantHarmonic h iPlus = m ∧
      Real.sin (harmonicMomentum w R h (resonantHarmonic h iPlus)) = Real.sin k ∧
      Real.sin (harmonicMomentum w R h (resonantHarmonic h iMinus)) = -Real.sin k := by
  intro h R w k vStar
  have hk₀ : 0 < k := mul_pos Real.pi_pos (sub_pos.mpr hN₁)
  have hkπ : k < Real.pi := by
    dsimp only [k]
    nlinarith [mul_pos Real.pi_pos hN₀]
  have hv : 0 < vStar := by dsimp [vStar]; exact mul_pos (by positivity) (Real.sin_pos_of_pos_of_lt_pi hk₀ hkπ)
  have hcr : k = (R : ℝ)*Real.pi-(m : ℝ)*w := by dsimp [k, R, w]; push_cast; ring
  have hm : m = (h : ℤ) ∨ m = -(h : ℤ) := by
    change m = (m.natAbs : ℤ) ∨ m = -(m.natAbs : ℤ)
    omega
  have h0 : harmonicMomentum w R h (resonantHarmonic h 0) =
      (R : ℝ)*Real.pi-(h : ℝ)*w := by
    simp only [resonantHarmonic, ite_true, harmonicMomentum, Int.cast_zero, mul_zero, zero_sub]
    ring
  have h1 : harmonicMomentum w R h (resonantHarmonic h 1) =
      (R : ℝ)*Real.pi+(h : ℝ)*w := by
    simp only [resonantHarmonic, one_ne_zero, ite_false, harmonicMomentum, Int.cast_natCast]
    ring
  refine ⟨hv, ?_⟩
  rcases hm with hm|hm
  · have hv₀ : harmonicMomentum w R h (resonantHarmonic h 0) = k := by rw [h0, hcr, hm]; norm_cast
    have hv₁ : harmonicMomentum w R h (resonantHarmonic h 1) =
        -k+(R : ℝ)*(2*Real.pi) := by rw [h1,hcr,hm]; push_cast; ring
    refine ⟨0,1,by decide,by simp [resonantHarmonic,hm],by rw [hv₀],?_⟩
    rw [hv₁, Real.sin_add_int_mul_two_pi, Real.sin_neg]
  · have hv₀ : harmonicMomentum w R h (resonantHarmonic h 1) = k := by rw [h1,hcr,hm]; push_cast; ring
    have hv₁ : harmonicMomentum w R h (resonantHarmonic h 0) =
        -k+(R : ℝ)*(2*Real.pi) := by rw [h0,hcr,hm]; push_cast; ring
    refine ⟨1,0,by decide,by simp [resonantHarmonic,hm],by rw [hv₀],?_⟩
    rw [hv₁, Real.sin_add_int_mul_two_pi, Real.sin_neg]

private theorem responseFreeInverse_continuousAt (w C : ℝ) (R : ℤ) (h : ℕ)
    (u v : ℂ) (j : ℤ) (p : Params)
    (hn : complexGuardFreeInverse w C p.1 R h u v p.2.2 p.2.1 j ≠ 0) :
    ContinuousAt (fun q : Params => complexGuardFreeInverse w C q.1 R h u v q.2.2 q.2.1 j) p := by
  have hn' : p.2.1-responseDispersion w C p.1 R h u v p.2.2 j ≠ 0 := by
    change (p.2.1-responseDispersion w C p.1 R h u v p.2.2 j)⁻¹ ≠ 0 at hn
    exact fun he => hn (inv_eq_zero.mpr he)
  exact (continuous_snd.fst.continuousAt.sub
    (responseDispersion_joint_analytic w C R j h u v p).continuousAt).inv₀ hn'

/-- All Neumann data are uniform on one mixed real/complex ball at the
free crossing. The linear bounds follow by factoring the s,
not by estimating a difference quotient singular at s=0. -/
theorem response_guard_data_ball (α : ℝ) (hα : Irrational α)
    (C y : ℝ) (hC : C ≠ 0) (R : ℤ) (h : ℕ) (u v : ℂ) :
    let w := Real.pi*α
    let EFree := rowFreeEnergy w R h C 0
    let p : Params := (0,((EFree : ℂ),0))
    ∃ r M L : ℝ, 0 < r ∧ 0 ≤ M ∧ 0 ≤ L ∧
      ∀ q ∈ Metric.ball p r,
        (∀ i : HarmonicInterior h,
          complexGuardFreeInverse w C q.1 R h u v q.2.2 q.2.1 i.val ≠ 0) ∧
        ‖complexGuardQ w C q.1 y R h u v q.2.2 q.2.1‖ ≤ 1/2 ∧
        ‖complexGuardQ w C q.1 y R h u v q.2.2 q.2.1‖ ≤ M*|q.1| ∧
        ‖complexGuardF w C q.1 y R h u v q.2.2 q.2.1‖ ≤ L*|q.1| := by
  intro w EFree p
  let Q : Params → Matrix (HarmonicInterior h) (HarmonicInterior h) ℂ :=
    fun q => complexGuardQ₀ w C q.1 y R h u v q.2.2 q.2.1
  let F : Params → Matrix (HarmonicInterior h) (Fin 2) ℂ :=
    fun q => complexGuardF₀ w C q.1 y R h u v q.2.2 q.2.1
  have hi (i : HarmonicInterior h) :
      complexGuardFreeInverse w C p.1 R h u v p.2.2 p.2.1 i.val ≠ 0 := by
    have him := (Finset.mem_filter.mp i.property).2
    have hn : rowFreeEnergy w R h C i.val ≠ EFree := by
      intro he
      exact ((rowFreeEnergy_eq_at_resonance_iff α hα R h C hC i.val).mp he).elim him.1 him.2
    have hD := responseDispersion_real α C 0 0 R h u v i.val
    rw [pathDiagonal_free_offset] at hD
    simp only [pathMomentum, add_zero] at hD
    change ((EFree : ℂ)-responseDispersion w C 0 R h u v 0 i.val)⁻¹ ≠ 0
    rw [show ((0 : ℝ) : ℂ) = 0 by simp] at hD
    rw [hD]
    apply inv_ne_zero
    exact_mod_cast sub_ne_zero.mpr hn.symm
  have hc (i : HarmonicInterior h) := responseFreeInverse_continuousAt w C R h u v i.val p (hi i)
  have hq : ContinuousAt Q p := by
    apply continuousAt_pi.mpr
    intro i
    apply continuousAt_pi.mpr
    intro j
    exact (hc i).mul ((responseBand_joint_analytic w y R h u v i.val j.val p).continuousAt)
  have hf : ContinuousAt F p := by
    apply continuousAt_pi.mpr
    intro i
    apply continuousAt_pi.mpr
    intro j
    exact (hc i).mul ((responseBand_joint_analytic w y R h u v i.val (resonantHarmonic h j) p).continuousAt)
  let M := ‖Q p‖+1
  let L := ‖F p‖+1
  have hnhood : ∀ᶠ q : Params in 𝓝 p,
      ∀ i : HarmonicInterior h, complexGuardFreeInverse w C q.1 R h u v q.2.2 q.2.1 i.val ≠ 0 := by
    rw [Filter.eventually_all]
    intro i
    exact (hc i).eventually_ne (hi i)
  have hMhood : ∀ᶠ q : Params in 𝓝 p, ‖Q q‖ < M :=
    hq.norm.tendsto.eventually (gt_mem_nhds (lt_add_one _))
  have hLhood : ∀ᶠ q : Params in 𝓝 p, ‖F q‖ < L :=
    hf.norm.tendsto.eventually (gt_mem_nhds (lt_add_one _))
  have hm : 0 < M := by dsimp [M]; positivity
  have hshood : ∀ᶠ q : Params in 𝓝 p, |q.1| < 1/(2*M) :=
    continuous_fst.abs.continuousAt.tendsto.eventually (gt_mem_nhds (show |p.1| < 1/(2*M) by
      change |(0 : ℝ)| < _
      rw [abs_zero]
      positivity))
  have hfactQ (q : Params) : complexGuardQ w C q.1 y R h u v q.2.2 q.2.1 =
      (q.1 : ℂ) • Q q := by
    ext i j
    simp [Q, complexGuardQ, complexGuardQ₀]
    ring
  have hfactF (q : Params) : complexGuardF w C q.1 y R h u v q.2.2 q.2.1 =
      (q.1 : ℂ) • F q := by
    ext i j
    simp [F, complexGuardF, complexGuardF₀]
    ring
  have hball : ∀ᶠ q : Params in 𝓝 p,
      (∀ i : HarmonicInterior h, complexGuardFreeInverse w C q.1 R h u v q.2.2 q.2.1 i.val ≠ 0) ∧
      ‖complexGuardQ w C q.1 y R h u v q.2.2 q.2.1‖ ≤ 1/2 ∧
      ‖complexGuardQ w C q.1 y R h u v q.2.2 q.2.1‖ ≤ M*|q.1| ∧
      ‖complexGuardF w C q.1 y R h u v q.2.2 q.2.1‖ ≤ L*|q.1| := by
    filter_upwards [hnhood,hMhood,hLhood,hshood] with q hqN hqM hqL hqs
    rw [hfactQ, hfactF, norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    have hbound : M*|q.1| ≤ 1/2 := by
      have hp := (lt_div_iff₀ (show 0 < 2*M by positivity)).mp hqs
      linarith
    have hu := mul_le_mul_of_nonneg_left hqM.le (abs_nonneg q.1)
    rw [mul_comm M] at hbound ⊢
    rw [mul_comm L]
    exact ⟨hqN,hu.trans hbound,hu,mul_le_mul_of_nonneg_left hqL.le (abs_nonneg _)⟩
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp hball
  exact ⟨r,M,L,hr,hm.le,by dsimp [L]; positivity,fun q hq => hr' hq⟩

/-- The two Laurent hop directions have a common bound on the whole
small complex offset disk, independently of the integer harmonic. -/
theorem responseLaurentBand_bounded (w y : ℝ) (R : ℤ) (h : ℕ) (u v t : ℂ)
    (ht : ‖t‖ ≤ 1) (i j : ℤ) :
    ‖complexGuardBand w y R h u v t i j‖ ≤ |y| + (‖u‖+‖v‖)*Real.exp 1 := by
  let z := Complex.exp ((t+(harmonicMomentum w R h j : ℂ))*Complex.I)
  let q := Reflection.phase w
  have hpos : ‖z‖ ≤ Real.exp 1 := by
    dsimp [z]
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one,
      Complex.add_im, Complex.ofReal_im, add_zero, zero_sub]
    linarith [neg_abs_le t.im, (Complex.abs_im_le_norm t).trans ht]
  have hneg : ‖z⁻¹‖ ≤ Real.exp 1 := by
    dsimp [z]
    rw [← Complex.exp_neg, Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    simp only [Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one,
      Complex.add_im, Complex.ofReal_im, add_zero, zero_sub, neg_neg]
    exact (le_abs_self t.im).trans ((Complex.abs_im_le_norm t).trans ht)
  have hnq : ‖q‖ = 1 := phase_norm _
  have hb (a b : ℂ) (a' b' : ℂ) (ha : ‖a‖ = ‖u‖) (hb : ‖b‖ = ‖v‖)
      (ha' : ‖a'‖ ≤ Real.exp 1) (hb' : ‖b'‖ ≤ Real.exp 1) :
      ‖(y : ℂ)+a*a'+b*b'‖ ≤ |y| + (‖u‖+‖v‖)*Real.exp 1 := by
    calc
      _ ≤ (‖(y : ℂ)‖ + ‖a*a'‖) + ‖b*b'‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ (|y| + ‖u‖*Real.exp 1)+‖v‖*Real.exp 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_mul, ha, hb]
        exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left ha' (norm_nonneg _)))
          (mul_le_mul_of_nonneg_left hb' (norm_nonneg _))
      _ = _ := by ring
  unfold complexGuardBand
  dsimp only
  split_ifs
  · change ‖(y : ℂ)+u*(z*q)+v*(z*q)⁻¹‖ ≤ _
    apply hb _ _ _ _ rfl rfl
    · simpa only [norm_mul, hnq, mul_one] using hpos
    · simpa only [mul_inv_rev, norm_mul, norm_inv q, hnq, inv_one, one_mul] using hneg
  · change ‖(y : ℂ)+conj u*(z*conj q)⁻¹+conj v*(z*conj q)‖ ≤ _
    apply hb _ _ _ _ (Complex.norm_conj _) (Complex.norm_conj _)
    · simpa only [mul_inv_rev, norm_mul, norm_inv (conj q), Complex.norm_conj, hnq,
        inv_one, one_mul] using hneg
    · simpa only [norm_mul, Complex.norm_conj, hnq, mul_one] using hpos
  · rw [norm_zero]; positivity

/-- For `h = 1` the normalised off-diagonal entry is the direct hop; for larger `h` it
is the finite-walk joining factor. -/
def responseUnifiedJoining (w C y s : ℝ) (R : ℤ) (h : ℕ)
    (u v t E : ℂ) (i j : Fin 2) : ℂ :=
  if h = 1 then complexGuardBand w y R h u v t (resonantHarmonic h i) (resonantHarmonic h j)
  else responseJoiningFactor w C y s R (h-2) u v t E i j

theorem responseUnifiedJoining_eq (w C y s : ℝ) (R : ℤ) (h : ℕ)
    (u v t E : ℂ) (hh : 0 < h)
    (hn : ∀ i : HarmonicInterior h, complexGuardFreeInverse w C s R h u v t E i.val ≠ 0)
    (hsmall : ‖complexGuardQ w C s y R h u v t E‖ < 1)
    (i j : Fin 2) (hij : i ≠ j) :
    responseEffectivePair w C s y R h u v t E i j =
      (s : ℂ)^h*responseUnifiedJoining w C y s R h u v t E i j := by
  by_cases h1 : h = 1
  · subst h
    simpa only [responseUnifiedJoining, ite_true, pow_one] using
      responseEffectivePair_adjacent_factor w C y s R u v t E hn hsmall
        (complexSchurDetuning_unit_of_small w C y s R 1 u v t E hn hsmall) i j hij
  · obtain ⟨n,rfl⟩ : ∃ n : ℕ, h = n+2 := ⟨h-2,by omega⟩
    have hn' : n+2 ≠ 1 := by omega
    simpa only [responseUnifiedJoining, ite_eq_right hn', Nat.add_sub_cancel] using
      responseEffectivePair_joining_factor w C y s R n u v t E hsmall i j hij

private theorem responseUnifiedJoining_analytic (w C y : ℝ) (R : ℤ) (h : ℕ)
    (u v : ℂ) (p : Params) (hh : 0 < h)
    (hn : ∀ i : HarmonicInterior h, complexGuardFreeInverse w C p.1 R h u v p.2.2 p.2.1 i.val ≠ 0)
    (hsmall : ‖complexGuardQ w C p.1 y R h u v p.2.2 p.2.1‖ < 1) (i j : Fin 2) :
    AnalyticAt ℝ (fun q : Params => responseUnifiedJoining w C y q.1 R h u v q.2.2 q.2.1 i j) p := by
  by_cases h1 : h = 1
  · subst h
    simpa only [responseUnifiedJoining, ite_true] using
      responseBand_joint_analytic w y R 1 u v (resonantHarmonic 1 i) (resonantHarmonic 1 j) p
  · obtain ⟨n,rfl⟩ : ∃ n : ℕ, h = n+2 := ⟨h-2,by omega⟩
    have hn' : n+2 ≠ 1 := by omega
    simpa only [responseUnifiedJoining, ite_eq_right hn', Nat.add_sub_cancel] using
      responseJoiningFactor_joint_analytic w C y R n u v p hn hsmall i j

/-- Choose a single ball and constant for any finite family of analytic
complex scalar coefficients. -/
private theorem response_finite_lipschitz {I : Type*} [Fintype I]
    (f : I → Params → ℂ) (p : Params) (hf : ∀ i, AnalyticAt ℝ (f i) p) :
    ∃ r K : ℝ, 0 < r ∧ 0 ≤ K ∧ ∀ i, ∀ q ∈ Metric.ball p r, ∀ q' ∈ Metric.ball p r,
      ‖f i q-f i q'‖ ≤ K*dist q q' := by
  classical
  have h (i : I) : ∃ r > (0 : ℝ), ∃ K : ℝ≥0, LipschitzOnWith K (f i) (Metric.ball p r) := by
    obtain ⟨K,S,hS,hKS⟩ := ((hf i).contDiffAt (n := 1)).exists_lipschitzOnWith
    obtain ⟨r,hr,hrS⟩ := Metric.mem_nhds_iff.mp hS
    exact ⟨r,hr,K,hKS.mono hrS⟩
  choose r hr K hK using h
  let T := ∑ i : I, (K i : ℝ)
  have hR : ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ i, a ≤ r i := by
    rw [Filter.eventually_all]
    intro i
    exact (eventually_le_nhds (hr i)).filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a := self_mem_nhdsWithin
  obtain ⟨δ,hδ,hall⟩ := (hpos.and hR).exists
  refine ⟨δ,T,hδ,by dsimp [T]; positivity,?_⟩
  intro i q hq q' hq'
  have hi : (K i : ℝ) ≤ T := Finset.single_le_sum (fun j _ => NNReal.coe_nonneg (K j)) (Finset.mem_univ i)
  have hdist := (hK i).dist_le_mul q (Metric.ball_subset_ball (hall i) hq)
    q' (Metric.ball_subset_ball (hall i) hq')
  rw [dist_eq_norm] at hdist
  exact hdist.trans (mul_le_mul_of_nonneg_right hi dist_nonneg)

private theorem response_points_dist (s E₀ t₀ : ℝ) (E ξ : ℂ) :
    dist ((s,(E,(t₀ : ℂ)+ξ)) : Params) (s,((E₀ : ℂ),(t₀ : ℂ))) =
      max ‖E-(E₀ : ℂ)‖ ‖ξ‖ := by
  rw [Prod.dist_eq, Prod.dist_eq]
  simp only [dist_self, dist_eq_norm, add_sub_cancel_left, max_eq_right (by positivity : 0 ≤ max ‖E-(E₀ : ℂ)‖ ‖ξ‖)]

private theorem response_offsets_bound (s μ e t b : ℝ) (X Y : ℂ) (σ : Bool)
    (hμ : 0 ≤ μ) (hb : 0 < b) (U : ℝ) (hU : 0 ≤ U) (hx : ‖X‖ ≤ U) (hy : ‖Y‖ ≤ U) :
    let E := (e : ℂ)+(μ : ℂ)*X
    let T := responseOffset t μ b Y σ
    dist ((s,(E,T)) : Params) (s,((e : ℂ),(t : ℂ))) ≤ μ*U*max 1 b⁻¹ := by
  intro E T
  let Z := if σ then Y else -Y
  let ξ := Complex.I*(μ : ℂ)*Z/(b : ℂ)
  have hZ : ‖Z‖ ≤ U := by cases σ <;> simpa [Z] using hy
  have hT : T = (t : ℂ)+ξ := by cases σ <;>
    simp [T, ξ, Z, responseOffset, sub_eq_add_neg, neg_div]
  rw [hT, response_points_dist]
  apply max_le
  · dsimp only [E]
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hμ]
    have ha := mul_le_mul_of_nonneg_left hx hμ
    exact ha.trans (le_mul_of_one_le_right (mul_nonneg hμ hU) (le_max_left _ _))
  · dsimp only [ξ]
    rw [norm_div, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hμ, abs_of_pos hb]
    rw [div_eq_mul_inv]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hZ hμ) (le_max_right _ _)
      (inv_nonneg.mpr hb.le) (mul_nonneg hμ hU)

/-- Uniform Lipschitz control of the eliminated coordinates, for both
unit-size retained components and all intermediate indices. -/
theorem guard_lift_ball_factored_offset_control (α : ℝ) (hα : Irrational α)
    (C y : ℝ) (hC : C ≠ 0) (R : ℤ) (h : ℕ) (u v : ℂ) :
    let w := Real.pi*α
    let p : Params := (0,((rowFreeEnergy w R h C 0 : ℂ),0))
    ∃ δ K : ℝ, 0 < δ ∧ 0 ≤ K ∧ ∀ q ∈ Metric.ball p δ, ∀ q' ∈ Metric.ball p δ, q.1 = q'.1 →
      ∀ f : Fin 2 → ℂ, ∀ U ≥ 0, (∀ i, ‖f i‖ ≤ U) →
        ∀ i : HarmonicInterior h,
          ‖complexGuardLift w C q.1 y R h u v q.2.2 q.2.1 f i-
            complexGuardLift w C q'.1 y R h u v q'.2.2 q'.2.1 f i‖ ≤
            2*K*U*|q.1| *dist q q' := by
  intro w p
  obtain ⟨δ₀,M,L,hδ₀,_,_,hb⟩ := response_guard_data_ball α hα C y hC R h u v
  obtain ⟨hn,hsmall,_,_⟩ := hb p (Metric.mem_ball_self hδ₀)
  have hq : ‖complexGuardQ w C p.1 y R h u v p.2.2 p.2.1‖ < 1 :=
    hsmall.trans_lt (by norm_num)
  let H (q : Params) := Ring.inverse (1-complexGuardQ w C q.1 y R h u v q.2.2 q.2.1) *
    complexGuardF₀ w C q.1 y R h u v q.2.2 q.2.1
  have ha (ij : HarmonicInterior h × Fin 2) : AnalyticAt ℝ (fun q => H q ij.1 ij.2) p := by
    have h := guard_lift_factor_joint_analytic w C y R h u v p hn hq (Pi.single ij.2 1) ij.1
    simpa only [H,guardLiftFactor,Matrix.mulVec_single_one,Matrix.col_apply] using h
  obtain ⟨δ,K,hδ,hK,hl⟩ := response_finite_lipschitz
    (fun ij : HarmonicInterior h × Fin 2 => fun q => H q ij.1 ij.2) p ha
  refine ⟨δ,K,hδ,hK,?_⟩
  intro q hq q' hq' hsame f U hU hf i
  have hL : ‖(H q *ᵥ f) i-(H q' *ᵥ f) i‖ ≤ 2*K*U*dist q q' := by
    simp only [Matrix.mulVec,dotProduct,← Finset.sum_sub_distrib,← sub_mul]
    calc
      _ ≤ ∑ j, ‖(H q i j-H q' i j)*f j‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin 2, K*dist q q'*U := by
        apply Finset.sum_le_sum
        intro j _
        rw [norm_mul]
        exact mul_le_mul (hl (i,j) q hq q' hq') (hf j) (norm_nonneg _) (by positivity)
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

  have hcast : (q'.1 : ℂ) = (q.1 : ℂ) := congrArg (fun a : ℝ => (a : ℂ)) hsame.symm
  rw [guard_lift_eq_factor,guard_lift_eq_factor,hcast,← mul_sub,norm_mul,
    Complex.norm_real,Real.norm_eq_abs]
  change |q.1| *‖(H q *ᵥ f) i-(H q' *ᵥ f) i‖ ≤ _
  exact (mul_le_mul_of_nonneg_left hL (abs_nonneg _)).trans_eq (by ring)

/-- Graph parameters at a fixed bounded scaled energy stay in the
same guard ball. Both differences from the common offset are exactly
the imaginary momentum displacement. -/
theorem guard_chart_factored_common_offsets (α : ℝ) (hα : Irrational α)
    (C y vStar ampl : ℝ) (hC : C ≠ 0) (hv : 0 < vStar) (hA : 0 ≤ ampl)
    (R : ℤ) (h : ℕ) (hh : 0 < h) (u v : ℂ) (e t : ℝ → ℝ)
    (he : Tendsto e (𝓝 0) (𝓝 (rowFreeEnergy (Real.pi*α) R h C 0)))
    (ht : Tendsto t (𝓝 0) (𝓝 0)) (L : ℝ) (hL : 1 ≤ L) :
    let w := Real.pi*α
    ∃ K ≥ 0, ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ (X Y : ℂ) (σ : Bool), ‖X‖ ≤ L → ‖Y‖ ≤ L →
      let μ := ampl*s^h
      let E := (e s : ℂ)+(μ : ℂ)*X
      let T := responseOffset (t s) μ vStar Y σ
      ∀ f : Fin 2 → ℂ, ∀ U ≥ 0, (∀ i, ‖f i‖ ≤ U) → ∀ i : HarmonicInterior h,
        ‖complexGuardLift w C s y R h u v T E f i-
          complexGuardLift w C s y R h u v (t s : ℂ) E f i‖ ≤
          K*U*|s| *‖T-(t s : ℂ)‖ := by
  intro w
  let p : Params := (0,((rowFreeEnergy w R h C 0 : ℂ),0))
  let B (s : ℝ) : Params := (s,((e s : ℂ),(t s : ℂ)))
  obtain ⟨δ,K,hδ,hK,hc⟩ := guard_lift_ball_factored_offset_control α hα C y hC R h u v
  have hB : Tendsto B (𝓝 (0 : ℝ)) (𝓝 p) :=
    tendsto_id.prodMk_nhds ((Complex.continuous_ofReal.continuousAt.tendsto.comp he).prodMk_nhds
      (by
        change Tendsto (Complex.ofReal ∘ t) (𝓝 0) (𝓝 0)
        simpa only [Complex.ofReal_zero] using Complex.continuous_ofReal.continuousAt.tendsto.comp ht))
  have hBs : ∀ᶠ s in 𝓝[>] (0 : ℝ), dist (B s) p < δ/2 :=
    (hB.eventually (Metric.ball_mem_nhds _ (by positivity))).filter_mono nhdsWithin_le_nhds
  have hsmall : ∀ᶠ s in 𝓝[>] (0 : ℝ), (ampl*s^h)*L*max 1 vStar⁻¹ < δ/2 := by
    have hc : Continuous (fun s : ℝ => (ampl*s^h)*L*max 1 vStar⁻¹) := by fun_prop
    have ht : Tendsto (fun s : ℝ => (ampl*s^h)*L*max 1 vStar⁻¹) (𝓝 0) (𝓝 0) := by
      simpa only [zero_pow hh.ne',mul_zero,zero_mul] using (hc.continuousAt (x := (0 : ℝ))).tendsto
    exact (ht.eventually (eventually_lt_nhds (by positivity : 0 < δ/2))).filter_mono nhdsWithin_le_nhds
  refine ⟨2*K,by positivity,?_⟩
  filter_upwards [hBs,hsmall,(self_mem_nhdsWithin : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s)] with s hs hsm hsp
  intro X Y σ hX hY
  let μ := ampl*s^h
  let E := (e s : ℂ)+(μ : ℂ)*X
  let T := responseOffset (t s) μ vStar Y σ
  let Q : Params := (s,(E,T))
  let Q₀ : Params := (s,(E,(t s : ℂ)))
  have hμ : 0 ≤ μ := mul_nonneg hA (pow_nonneg hsp.le _)
  have hadd : dist Q (B s) ≤ μ*L*max 1 vStar⁻¹ := by
    simpa only [mul_one] using response_offsets_bound s μ (e s) (t s) vStar X Y σ
      hμ hv L (zero_le_one.trans hL) hX hY
  have hadd₀ : dist Q₀ (B s) ≤ μ*L*max 1 vStar⁻¹ := by
    simpa only [responseOffset, mul_zero, zero_div, sub_zero, mul_one] using
      response_offsets_bound s μ (e s) (t s) vStar X 0 false hμ hv L (zero_le_one.trans hL) hX (by simpa using (zero_le_one.trans hL : 0 ≤ L))
  have hQ : Q ∈ Metric.ball p δ := Metric.mem_ball.mpr
    ((dist_triangle Q (B s) p).trans_lt (by linarith [hadd,hsm,hs]))
  have hQ₀ : Q₀ ∈ Metric.ball p δ := Metric.mem_ball.mpr
    ((dist_triangle Q₀ (B s) p).trans_lt (by linarith [hadd₀,hsm,hs]))
  have hd : dist Q Q₀ = ‖T-(t s : ℂ)‖ := by
    simp [Q,Q₀,Prod.dist_eq,dist_eq_norm]
  dsimp only
  intro f U hu hf i
  have hh := hc Q hQ Q₀ hQ₀ rfl f U hu hf i
  rw [hd] at hh
  exact hh

private theorem response_eps_sign (A : ℝ) (hA : A ≠ 0) :
    let ε := A / |A|
    ε^2 = 1 ∧ |ε| = 1 ∧ |A| *ε = A := by
  intro ε
  have ha : |A| ≠ 0 := abs_ne_zero.mpr hA
  have h : |ε| = 1 := by simp [ε,abs_div,ha]
  refine ⟨?_,h,?_⟩
  · rw [← sq_abs, h, one_pow]
  · rw [show ε = A / |A| from rfl, mul_comm, div_mul_cancel₀ _ ha]

/-- Base real joining estimates apply to both directions in guarded
order, by Hermitian symmetry at the *real* tuned center only. -/
private theorem response_real_joining_both (α : ℝ) (hα : Irrational α)
    (n m : ℤ) (hh : 0 < m.natAbs) (C D x y : ℝ) (hC : C ≠ 0)
    (u v : ℂ) (hxu : u+v = (x : ℂ)) (hpu : u*v = ((C*D : ℝ) : ℂ))
    (e t : ℝ → ℝ)
    (he : e 0 = rowFreeEnergy (Real.pi*α) (1-n) m.natAbs C 0) (ht : t 0 = 0)
    (heA : AnalyticAt ℝ e 0) (htA : AnalyticAt ℝ t 0)
    (htuned : ∀ᶠ s in 𝓝 0,
      let B := effectivePair α C y s (t s) (1-n) m.natAbs u v (e s)
      B 0 0 = (e s : ℂ) ∧ B 1 1 = (e s : ℂ)) :
    ∃ K ≥ 0, ∀ᶠ s in 𝓝 (0 : ℝ), ∀ i j : Fin 2, i ≠ j →
      ‖effectivePair α C y s (t s) (1-n) m.natAbs u v (e s) i j -
        (s : ℂ)^m.natAbs*(leadingAmplitude α n m C D x y : ℂ)‖ ≤ K*|s|^(m.natAbs+2) := by
  obtain ⟨K,hK,h⟩ := actualCrossing_signed_amplitude_error α hα n m hh
    C D x y hC u v hxu hpu e t he ht heA htA htuned
  refine ⟨K,hK,?_⟩
  filter_upwards [h] with s hs i j hij
  let B := effectivePair α C y s (t s) (1-n) m.natAbs u v (e s)
  let M := (s : ℂ)^m.natAbs*(leadingAmplitude α n m C D x y : ℂ)
  have hc : conj (B 1 0) = B 0 1 :=
    congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1)
      (effectivePair_hermitian α C y s (t s) (1-n) m.natAbs u v (e s))
  have hM : conj M = M := by simp [M, map_mul, map_pow, Complex.conj_ofReal]
  change ‖B i j-M‖ ≤ _
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · change ‖B 0 1-M‖ ≤ _
    rw [← hc, ← hM, ← map_sub, Complex.norm_conj]
    exact hs
  · exact hs
  · exact False.elim (hij rfl)

set_option maxHeartbeats 2200000 in
/-- The sharp pair remainder keeps the shrinking imaginary offset explicit. -/
theorem actual_pair_sharp_of_graph (α : ℝ) (hα : Irrational α)
    (n m : ℤ) (hh : 0 < m.natAbs) (C D x y : ℝ) (hC : 0 < C)
    (u v : ℂ) (hxu : u+v = (x : ℂ)) (hpu : u*v = ((C*D : ℝ) : ℂ))
    (hN₀ : 0 < (n : ℝ)+(m : ℝ)*α) (hN₁ : (n : ℝ)+(m : ℝ)*α < 1)
    (hA : leadingAmplitude α n m C D x y ≠ 0)
    (e t : ℝ → ℝ)
    (he : e 0 = rowFreeEnergy (Real.pi*α) (1-n) m.natAbs C 0) (ht : t 0 = 0)
    (heA : AnalyticAt ℝ e 0) (htA : AnalyticAt ℝ t 0)
    (htuned : ∀ᶠ s in 𝓝 0,
      let B := effectivePair α C y s (t s) (1-n) m.natAbs u v (e s)
      B 0 0 = (e s : ℂ) ∧ B 1 1 = (e s : ℂ))
    (U : ℝ) (hU : 1 ≤ U) :
    let h := m.natAbs
    let R := 1-n
    let w := Real.pi*α
    let k := Real.pi*(1-((n : ℝ)+(m : ℝ)*α))
    let vStar := 2*C*Real.sin k
    let A := leadingAmplitude α n m C D x y
    let ε := (A / |A| : ℝ)
    ∃ iPlus iMinus : Fin 2, iPlus ≠ iMinus ∧
      resonantHarmonic h iMinus-resonantHarmonic h iPlus = m ∧
      ∃ M L K : ℝ, 0 ≤ M ∧ 0 ≤ L ∧ 0 ≤ K ∧
      ∀ᶠ s : ℝ in 𝓝[>] 0, s ≤ 1 ∧ ∀ (X Y : ℂ) (σ : Bool),
        ‖X‖ ≤ U → ‖Y‖ ≤ U →
        let μ := |A| *s^h
        let E := (e s : ℂ)+(μ : ℂ)*X
        let T := responseOffset (t s) μ vStar Y σ
        let ξ := T-(t s : ℂ)
        let B := responseEffectivePair w C s y R h u v T E
        ‖T‖ ≤ 1 ∧
        (∀ i : HarmonicInterior h, complexGuardFreeInverse w C s R h u v T E i.val ≠ 0) ∧
        ‖complexGuardQ w C s y R h u v T E‖ ≤ 1/2 ∧
        ‖complexGuardQ w C s y R h u v T E‖ ≤ M*s ∧
        ‖complexGuardF w C s y R h u v T E‖ ≤ L*s ∧
        (‖B iPlus iPlus-(e s : ℂ)+(vStar : ℂ)*ξ‖ ≤ K*(s^(h+2)+s*‖ξ‖+‖ξ‖^2) ∧
         ‖B iMinus iMinus-(e s : ℂ)-(vStar : ℂ)*ξ‖ ≤ K*(s^(h+2)+s*‖ξ‖+‖ξ‖^2) ∧
         ‖B iPlus iMinus-(μ : ℂ)*(ε : ℂ)‖ ≤ K*(s^(h+2)+s*‖ξ‖+‖ξ‖^2) ∧
         ‖B iMinus iPlus-(μ : ℂ)*(ε : ℂ)‖ ≤ K*(s^(h+2)+s*‖ξ‖+‖ξ‖^2)) := by
  intro h R w k vStar A ε
  obtain ⟨hv,iPlus,iMinus,hd,horder,hvelPlus,hvelMinus⟩ :=
    responseActual_order_speed α C n m hC hh hN₀ hN₁
  let EFree := rowFreeEnergy w R h C 0
  let p : Params := (0,((EFree : ℂ),0))
  obtain ⟨rG,M,L,hrG,hM,hL,hG⟩ := response_guard_data_ball α hα C y hC.ne' R h u v
  have hpG : p ∈ Metric.ball p rG := Metric.mem_ball_self hrG
  obtain ⟨hnp,hQp,-,-⟩ := hG p hpG
  have hQp' : ‖complexGuardQ w C p.1 y R h u v p.2.2 p.2.1‖ < 1 := hQp.trans_lt (by norm_num)
  have hup := complexSchurDetuning_unit_of_small w C y p.1 R h u v p.2.2 p.2.1 hnp hQp'
  let fD (i : Fin 2) (q : Params) :=
    responseDiagonalFactor w C y q.1 R h u v q.2.2 q.2.1 i
  let fJ (ij : Fin 2 × Fin 2) (q : Params) :=
    responseUnifiedJoining w C y q.1 R h u v q.2.2 q.2.1 ij.1 ij.2
  obtain ⟨rD,KD,hrD,hKD,hDL⟩ := response_finite_lipschitz fD p
    (fun i => responseDiagonalFactor_joint_analytic w C y R h u v p hup i)
  obtain ⟨rJ,KJ,hrJ,hKJ,hJL⟩ := response_finite_lipschitz fJ p
    (fun ij => responseUnifiedJoining_analytic w C y R h u v p hh hnp hQp' ij.1 ij.2)
  obtain ⟨M₀,hM₀,hgraph⟩ := actualCrossing_graph_quadratic α hα C y hC.ne' R h hh
    u v e t he ht heA htA htuned
  obtain ⟨K₀,hK₀,hjoining⟩ := response_real_joining_both α hα n m hh C D x y hC.ne'
    u v hxu hpu e t he ht heA htA htuned
  let ρ := min 1 (min rG (min rD rJ))
  have hρ : 0 < ρ := lt_min zero_lt_one (lt_min hrG (lt_min hrD hrJ))
  let S := |A| *U*max 1 vStar⁻¹
  have hS : 0 ≤ S := by dsimp [S]; positivity
  let W := 1+M₀+S
  have hW : 0 < W := by dsimp [W]; linarith
  let c₂ := ‖u‖*‖v‖/|C|
  let c₁ := |C|+c₂
  let c₃ := c₂+|C| *M₀
  have hc₂ : 0 ≤ c₂ := by dsimp [c₂]; positivity
  have hc₁ : 0 ≤ c₁ := by dsimp [c₁]; positivity
  have hc₃ : 0 ≤ c₃ := by dsimp [c₃]; positivity
  let K := 2*c₁+2*c₃+KD*S+K₀+KJ*S+KJ
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨iPlus,iMinus,hd,horder,M,L,K,hM,hL,hK,?_⟩
  have hss : ∀ᶠ s : ℝ in 𝓝[>] 0, s < min 1 (ρ/W) :=
    (eventually_lt_nhds (lt_min zero_lt_one (div_pos hρ hW))).filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  filter_upwards [hgraph.filter_mono nhdsWithin_le_nhds,
    htuned.filter_mono nhdsWithin_le_nhds, hjoining.filter_mono nhdsWithin_le_nhds,
    hpos,hss] with s hsgr hst hsj hs hsnear
  have hs₁ : s ≤ 1 := (hsnear.trans_le (min_le_left _ _)).le
  have hsW : W*s < ρ := by
    simpa only [mul_comm W] using (lt_div_iff₀ hW).mp (hsnear.trans_le (min_le_right _ _))
  have hquad : s^2 ≤ s := by nlinarith
  refine ⟨hs₁,fun X Y σ hX hY => ?_⟩
  let μ := |A| *s^h
  let E := (e s : ℂ)+(μ : ℂ)*X
  let T := responseOffset (t s) μ vStar Y σ
  let ξ := T-(t s : ℂ)
  let q₀ : Params := (s,((e s : ℂ),(t s : ℂ)))
  let q₁ : Params := (s,(E,T))
  have hξeq : (t s : ℂ)+ξ = T := by dsimp [ξ]; ring
  have hmove : dist q₁ q₀ ≤ S*s^h := by
    have hm := response_offsets_bound s μ (e s) (t s) vStar X Y σ
      (by dsimp [μ]; positivity) hv U (by linarith) hX hY
    exact hm.trans_eq (by dsimp [μ,S]; ring)
  have hdist : dist q₁ q₀ = max ‖E-(e s : ℂ)‖ ‖ξ‖ := by
    change dist ((s,(E,T)) : Params) _ = _
    rw [← hξeq, response_points_dist]
  have hξ₀ : ‖ξ‖ ≤ S*s^h := (le_max_right _ _).trans (hdist ▸ hmove)
  have hzero : dist q₀ p ≤ (1+M₀)*s := by
    dsimp only [q₀,p]
    rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, sub_zero, abs_of_pos hs]
    simp only [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sub_zero,
      ← Complex.ofReal_zero]
    obtain ⟨heS,htS⟩ := hsgr
    rw [abs_of_pos hs] at heS htS
    have hn : M₀*s^2 ≤ (1+M₀)*s := by
      have h := mul_le_mul_of_nonneg_left hquad hM₀
      linarith
    exact max_le (by nlinarith) (max_le (heS.trans hn) (htS.trans hn))
  have hh₁ : s^h ≤ s := by
    simpa only [pow_one] using pow_le_pow_of_le_one hs.le hs₁ (show 1 ≤ h by omega)
  have hq₀ : q₀ ∈ Metric.ball p ρ := Metric.mem_ball.mpr (hzero.trans_lt
    ((mul_le_mul_of_nonneg_right (show 1+M₀ ≤ W by dsimp [W]; linarith) hs.le).trans_lt hsW))
  have hq₁ : q₁ ∈ Metric.ball p ρ := by
    apply Metric.mem_ball.mpr
    have ht := (dist_triangle q₁ q₀ p).trans (add_le_add
      (hmove.trans (mul_le_mul_of_nonneg_left hh₁ hS)) hzero)
    exact ht.trans_lt (by convert hsW using 1; dsimp [W]; ring)
  have hpG' : Metric.ball p ρ ⊆ Metric.ball p rG :=
    Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))
  have hpD' : Metric.ball p ρ ⊆ Metric.ball p rD := Metric.ball_subset_ball
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hpJ' : Metric.ball p ρ ⊆ Metric.ball p rJ := Metric.ball_subset_ball
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨hn₀,hQ₀,-,-⟩ := hG q₀ (hpG' hq₀)
  obtain ⟨hn₁,hQ₁,hQB,hFB⟩ := hG q₁ (hpG' hq₁)
  have hT : ‖T‖ ≤ 1 := by
    have hb := Metric.mem_ball.mp hq₁
    rw [Prod.dist_eq, Prod.dist_eq] at hb
    have hT' : dist q₁.2.2 p.2.2 ≤ 1 :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans hb.le)).trans (min_le_left _ _)
    simpa only [q₁,p,dist_zero_right] using hT'
  have hhρ : ρ ≤ 1 := min_le_left _ _
  have hξ₁ : ‖ξ‖ ≤ 1 := by
    exact hξ₀.trans ((mul_le_mul_of_nonneg_left hh₁ hS).trans
      ((mul_le_mul_of_nonneg_right (show S ≤ W by dsimp [W]; linarith) hs.le).trans hsW.le |>.trans hhρ))
  have h₀' : ‖complexGuardQ w C s y R h u v (t s : ℂ) (e s : ℂ)‖ < 1 := hQ₀.trans_lt (by norm_num)
  have h₁' : ‖complexGuardQ w C s y R h u v T E‖ < 1 := hQ₁.trans_lt (by norm_num)
  have hreal := responseEffectivePair_real α C y s (t s) (e s) R h u v hh hn₀ h₀'
  have hTune (i : Fin 2) :
      responseEffectivePair w C s y R h u v (t s : ℂ) (e s : ℂ) i i = (e s : ℂ) := by
    rw [hreal]
    fin_cases i
    · exact hst.1
    · exact hst.2
  have hcc : ‖reflectedConstant C s u v-(C : ℂ)‖ = c₂*s^2 := by
    unfold reflectedConstant
    rw [add_sub_cancel_left, norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_conj,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hs]
    dsimp only [c₂]
    ring
  have hcb : ‖reflectedConstant C s u v‖ ≤ c₁ := by
    calc
      _ ≤ ‖reflectedConstant C s u v-(C : ℂ)‖+‖(C : ℂ)‖ := by
        rw [add_comm]
        exact norm_le_insert' _ _
      _ ≤ c₁ := by
        rw [hcc, Complex.norm_real, Real.norm_eq_abs]
        dsimp only [c₁]
        have hs₂ : s^2 ≤ 1 := hquad.trans hs₁
        linarith [mul_le_mul_of_nonneg_left hs₂ hc₂]
  have hct : ‖reflectedConstant C s u v-(C : ℂ)‖+|C| * |t s| ≤ c₃*s^2 := by
    rw [hcc]
    have htS := hsgr.2
    rw [abs_of_pos hs] at htS
    dsimp only [c₃]
    linarith [mul_le_mul_of_nonneg_left htS (abs_nonneg C)]
  have hD (i : Fin 2) :
      ‖responseEffectivePair w C s y R h u v T E i i-(e s : ℂ) -
        ((-(2*C*Real.sin (harmonicMomentum w R h (resonantHarmonic h i))) : ℝ) : ℂ)*ξ‖ ≤ K*(s^(h+2)+s*‖ξ‖+‖ξ‖^2) := by
    have hLip := hDL i q₁ (hpD' hq₁) q₀ (hpD' hq₀)
    rw [hdist] at hLip
    have hn₁' : ∀ i : HarmonicInterior h,
        complexGuardFreeInverse w C s R h u v ((t s : ℂ)+ξ) E i.val ≠ 0 := by
      rw [hξeq]
      exact hn₁
    have htemp := responseEffectivePair_complex_diagonal_remainder w C y s (e s) (t s) R
      h u v E ξ i hh KD hξ₁ h₀' hn₀ (hξeq.symm ▸ h₁') hn₁' (hTune i) (by
        rw [hξeq]
        exact hLip)
    rw [hξeq, abs_of_pos hs] at htemp
    refine htemp.trans ?_
    have hz : max ‖E-(e s : ℂ)‖ ‖ξ‖ ≤ S*s^h := hdist ▸ hmove
    have ha := mul_le_mul_of_nonneg_right hcb (sq_nonneg ‖ξ‖)
    have hb := mul_le_mul_of_nonneg_right hct (norm_nonneg ξ)
    have hc := mul_le_mul_of_nonneg_left hz
      (show 0 ≤ s^2*KD from by positivity)
    rw [show s^2*KD*(S*s^h) = (KD*S)*s^(h+2) by rw [pow_add]; ring] at hc
    have hd := mul_le_mul_of_nonneg_right hquad (norm_nonneg ξ)
    have he : 2*c₃ ≤ K := by dsimp [K]; linarith [mul_nonneg hKD hS,mul_nonneg hKJ hS]
    have hf : KD*S ≤ K := by dsimp [K]; linarith [mul_nonneg hKJ hS]
    have hg : 2*c₁ ≤ K := by dsimp [K]; linarith [mul_nonneg hKD hS,mul_nonneg hKJ hS]
    nlinarith [mul_nonneg hc₃ (sub_nonneg.mpr hd),
      mul_le_mul_of_nonneg_right he (show 0 ≤ s*‖ξ‖ by positivity),
      mul_le_mul_of_nonneg_right hf (pow_nonneg hs.le (h+2)),
      mul_le_mul_of_nonneg_right hg (sq_nonneg ‖ξ‖)]
  have hsign := (response_eps_sign A hA).2.2
  have hμε : (μ : ℂ)*(ε : ℂ) = (s : ℂ)^h*(A : ℂ) := by
    exact_mod_cast (show μ*ε = s^h*A by dsimp [μ]; linear_combination s^h * hsign)
  have hJ (i j : Fin 2) (hij : i ≠ j) :
      ‖responseEffectivePair w C s y R h u v T E i j - (μ : ℂ)*(ε : ℂ)‖ ≤ K*(s^(h+2)+s*‖ξ‖+‖ξ‖^2) := by
    rw [hμε]
    have hE₀ : ‖responseEffectivePair w C s y R h u v (t s : ℂ) (e s : ℂ) i j -
        (s : ℂ)^h*(A : ℂ)‖ ≤ K₀*s^(h+2) := by
      rw [hreal]
      simpa only [abs_of_pos hs] using hsj i j hij
    rw [responseUnifiedJoining_eq w C y s R h u v T E hh hn₁ h₁' i j hij]
    rw [responseUnifiedJoining_eq w C y s R h u v (t s : ℂ) (e s : ℂ) hh hn₀ h₀' i j hij] at hE₀
    let B₀ := fJ (i,j) q₀
    let B₁ := fJ (i,j) q₁
    change ‖(s : ℂ)^h*B₁-(s : ℂ)^h*(A : ℂ)‖ ≤ _
    rw [show (s : ℂ)^h*B₁-(s : ℂ)^h*(A : ℂ) =
      ((s : ℂ)^h*B₀-(s : ℂ)^h*(A : ℂ))+(s : ℂ)^h*(B₁-B₀) by ring]
    have hLip : ‖B₁-B₀‖ ≤
        if h = 1 then KJ*‖ξ‖ else KJ*(S*s^h) := by
      by_cases hOne : h = 1
      · rw [if_pos hOne]
        let q₂ : Params := (s,((e s : ℂ),T))
        have hq₂ : q₂ ∈ Metric.ball p ρ := by
          apply Metric.mem_ball.mpr
          have h0 := Metric.mem_ball.mp hq₀
          have h1 := Metric.mem_ball.mp hq₁
          simp only [q₀,q₁,q₂,Prod.dist_eq,max_lt_iff] at h0 h1 ⊢
          exact ⟨h0.1,h0.2.1,h1.2.2⟩
        have hd₂ : dist q₂ q₀ = ‖ξ‖ := by
          simp [q₂,q₀,ξ,Prod.dist_eq,Complex.dist_eq]
        have hf₂ : fJ (i,j) q₂ = B₁ := by
          simp [fJ,q₂,B₁,q₁,responseUnifiedJoining,hOne]
        have ht₂ := hJL (i,j) q₂ (hpJ' hq₂) q₀ (hpJ' hq₀)
        rwa [hf₂,hd₂] at ht₂
      · rw [if_neg hOne]
        exact (hJL (i,j) q₁ (hpJ' hq₁) q₀ (hpJ' hq₀)).trans
          (mul_le_mul_of_nonneg_left hmove hKJ)
    have hnorm : ‖(s : ℂ)^h*(B₁-B₀)‖ ≤
        KJ*S*s^(h+2)+KJ*(s*‖ξ‖) := by
      rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs]
      refine (mul_le_mul_of_nonneg_left hLip (pow_nonneg hs.le h)).trans ?_
      by_cases hone : h = 1
      · rw [if_pos hone,hone,pow_one]
        rw [show s*(KJ*‖ξ‖) = KJ*(s*‖ξ‖) by ring]
        exact le_add_of_nonneg_left (mul_nonneg (mul_nonneg hKJ hS) (pow_nonneg hs.le _))
      · rw [if_neg hone]
        have hh₂ : h+2 ≤ h+h := by omega
        have hpow : s^(h+h) ≤ s^(h+2) := pow_le_pow_of_le_one hs.le hs₁ hh₂
        rw [show s^h*(KJ*(S*s^h)) = KJ*S*s^(h+h) by rw [pow_add]; ring]
        exact (mul_le_mul_of_nonneg_left hpow (mul_nonneg hKJ hS)).trans
          (le_add_of_nonneg_right (mul_nonneg hKJ (by positivity)))
    refine (norm_add_le _ _).trans ((add_le_add hE₀ hnorm).trans ?_)
    have hK₁ : K₀+KJ*S ≤ K := by dsimp [K]; linarith [mul_nonneg hKD hS]
    have hK₂ : KJ ≤ K := by dsimp [K]; linarith [mul_nonneg hKD hS,mul_nonneg hKJ hS]
    nlinarith [mul_le_mul_of_nonneg_right hK₁ (pow_nonneg hs.le (h+2)),
      mul_le_mul_of_nonneg_right hK₂ (show 0 ≤ s*‖ξ‖ by positivity),
      mul_nonneg hK (sq_nonneg ‖ξ‖)]
  refine ⟨hT,hn₁,hQ₁,?_,?_,?_,?_,hJ iPlus iMinus hd,hJ iMinus iPlus hd.symm⟩
  · simpa only [q₁,abs_of_pos hs] using hQB
  · simpa only [q₁,abs_of_pos hs] using hFB
  · have hv := hD iPlus
    rw [hvelPlus] at hv
    simpa only [vStar, Complex.ofReal_neg, neg_mul, sub_neg_eq_add] using hv
  · have hv := hD iMinus
    rw [hvelMinus] at hv
    simpa only [vStar, mul_neg, neg_neg] using hv

/-- Uniform profile and physical row defect for both printed
complex offsets, on one and the same real tuned graph. -/
def ResponseUniformWaveEstimates (α C D x y : ℝ) (n m : ℤ) (u v : ℂ)
    (e t : ℝ → ℝ) (U : ℝ) (commonOffset : Bool := false) : Prop :=
  let h := m.natAbs
  let R := 1-n
  let w := Real.pi*α
  let k := Real.pi*(1-((n : ℝ)+(m : ℝ)*α))
  let vStar := 2*C*Real.sin k
  let A := leadingAmplitude α n m C D x y
  let ε := A / |A|
  ∃ P K : ℝ, 0 ≤ P ∧ 0 ≤ K ∧ ∀ᶠ s : ℝ in 𝓝[>] 0,
    ∃ iPlus iMinus : Fin 2, iPlus ≠ iMinus ∧
      resonantHarmonic h iMinus-resonantHarmonic h iPlus = m ∧
      ∀ (X Y : ℂ) (φ : ℝ) (σ : Bool), ‖X‖ ≤ U → ‖Y‖ ≤ U → X^2+Y^2 = 1 →
      let μ := |A| * s^h
      let T := responseOffset (t s) μ vStar Y σ
      let E := (e s : ℂ)+(μ : ℂ)*X
      let r := responseRatio X Y (ε : ℂ) σ
      let a := responseLiftCoefficients w C s y φ R h u v (if commonOffset then (t s : ℂ) else T) E r iPlus iMinus
      let W := fun j => harmonicWave w R h T j a
      let ρ := Reflection.phase ((m : ℝ)*φ)
      let V := fun l => (eastwardSiteEnergy α (restoringHops C D x y s)
        (φ : AddCircle PhasePeriod) l : ℂ)
      ∀ j : ℤ,
        ‖W j / complexCarrier T j - responseCarrier k ρ r j‖ ≤ P*s ∧
        ‖waveDefect (bondAt α C s φ u v) V E W j / complexCarrier T j‖ ≤
          K*s^(h+1)

/-- Uniform profile and physical row defect for both printed
complex offsets, on one and the same real tuned graph. -/
def SharpWaveEstimates (α C D x y : ℝ) (n m : ℤ) (u v : ℂ)
    (e t : ℝ → ℝ) (U : ℝ) (commonOffset : Bool := false) : Prop :=
  let h := m.natAbs
  let R := 1-n
  let w := Real.pi*α
  let k := Real.pi*(1-((n : ℝ)+(m : ℝ)*α))
  let vStar := 2*C*Real.sin k
  let A := leadingAmplitude α n m C D x y
  let ε := A / |A|
  ∃ P K : ℝ, 0 ≤ P ∧ 0 ≤ K ∧ ∀ᶠ s : ℝ in 𝓝[>] 0,
    ∃ iPlus iMinus : Fin 2, iPlus ≠ iMinus ∧
      resonantHarmonic h iMinus-resonantHarmonic h iPlus = m ∧
      ∀ (X Y : ℂ) (φ : ℝ) (σ : Bool), ‖X‖ ≤ U → ‖Y‖ ≤ U → X^2+Y^2 = 1 →
      let μ := |A| * s^h
      let T := responseOffset (t s) μ vStar Y σ
      let E := (e s : ℂ)+(μ : ℂ)*X
      let r := responseRatio X Y (ε : ℂ) σ
      let a := responseLiftCoefficients w C s y φ R h u v (if commonOffset then (t s : ℂ) else T) E r iPlus iMinus
      let W := fun j => harmonicWave w R h T j a
      let ρ := Reflection.phase ((m : ℝ)*φ)
      let V := fun l => (eastwardSiteEnergy α (restoringHops C D x y s)
        (φ : AddCircle PhasePeriod) l : ℂ)
      ∀ j : ℤ,
        ‖W j / complexCarrier T j - responseCarrier k ρ r j‖ ≤ P*s ∧
        ‖waveDefect (bondAt α C s φ u v) V E W j / complexCarrier T j‖ ≤
          K*(s^(h+2)+s*‖T-(t s : ℂ)‖+‖T-(t s : ℂ)‖^2)

set_option maxHeartbeats 1300000 in
theorem actual_waves_sharp_of_graph (α : ℝ) (hα : Irrational α)
    (n m : ℤ) (hh : 0 < m.natAbs) (C D x y : ℝ) (hC : 0 < C)
    (u v : ℂ) (hxu : u+v = (x : ℂ)) (hpu : u*v = ((C*D : ℝ) : ℂ))
    (hN₀ : 0 < (n : ℝ)+(m : ℝ)*α) (hN₁ : (n : ℝ)+(m : ℝ)*α < 1)
    (hA : leadingAmplitude α n m C D x y ≠ 0)
    (e t : ℝ → ℝ)
    (he : e 0 = rowFreeEnergy (Real.pi*α) (1-n) m.natAbs C 0) (ht : t 0 = 0)
    (heA : AnalyticAt ℝ e 0) (htA : AnalyticAt ℝ t 0)
    (htuned : ∀ᶠ s in 𝓝 0,
      let B := effectivePair α C y s (t s) (1-n) m.natAbs u v (e s)
      B 0 0 = (e s : ℂ) ∧ B 1 1 = (e s : ℂ))
    (U : ℝ) (hU : 1 ≤ U) :
    SharpWaveEstimates α C D x y n m u v e t U := by
  unfold SharpWaveEstimates
  intro h R w k vStar A ε
  obtain ⟨iPlus,iMinus,hd,horder,M,L,K,hM,hL,hK,hest⟩ :=
    actual_pair_sharp_of_graph α hα n m hh C D x y hC u v hxu hpu
      hN₀ hN₁ hA e t he ht heA htA htuned U hU
  have hv := (responseActual_order_speed α C n m hC hh hN₀ hN₁).1
  have hm : m = (h : ℤ) ∨ m = -(h : ℤ) := by
    change m = (m.natAbs : ℤ) ∨ m = -(m.natAbs : ℤ)
    omega
  have hcr : k = (R : ℝ)*Real.pi-(m : ℝ)*w := by dsimp [k,R,w]; push_cast; ring
  obtain ⟨ip,im,hn,hord,hkPlus,hkMinus⟩ := response_resonant_order w R m h hm
  have heq : iPlus = ip ∧ iMinus = im := by
    fin_cases iPlus <;> fin_cases iMinus <;> fin_cases ip <;> fin_cases im <;>
      first
      | exact False.elim (hd rfl)
      | exact False.elim (hn rfl)
      | exact ⟨rfl,rfl⟩
      | (change (h : ℤ)-0 = m at horder; change 0-(h : ℤ) = m at hord; omega)
      | (change 0-(h : ℤ) = m at horder; change (h : ℤ)-0 = m at hord; omega)
  have hk₁ : ∀ j : ℤ, Reflection.phase (harmonicMomentum w R h (resonantHarmonic h iPlus)*(j : ℝ)) =
      Reflection.phase ((j : ℝ)*k) := by rw [heq.1,hcr]; exact hkPlus
  have hk₂ : ∀ j : ℤ, Reflection.phase (harmonicMomentum w R h (resonantHarmonic h iMinus)*(j : ℝ)) =
      Reflection.phase (-(j : ℝ)*k) := by rw [heq.2,hcr]; exact hkMinus
  obtain ⟨hε₂,hε₁,-⟩ := response_eps_sign A hA
  have hεn : ‖(ε : ℂ)‖ = 1 := by rw [Complex.norm_real,Real.norm_eq_abs]; exact hε₁
  have hεp : (ε : ℂ)^2 = 1 := by exact_mod_cast hε₂
  let U' := 2*U
  let H := |y| + (‖u‖+‖v‖)*Real.exp 1
  let P := (Fintype.card (HarmonicInterior h) : ℝ)*4*L*U'
  let F := 4*M^h*L*U'*H
  let G := K*(1+U')
  refine ⟨P,2*F+2*G,by dsimp [P,U']; positivity,by dsimp [F,G,H,U']; positivity,?_⟩
  have hspos : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  filter_upwards [hspos,hest] with s hs hEs
  refine ⟨iPlus,iMinus,hd,horder,?_⟩
  intro X Y φ σ hX hY hXY
  let μ := |A| * s^h
  let T := responseOffset (t s) μ vStar Y σ
  let E := (e s : ℂ)+(μ : ℂ)*X
  let r := responseRatio X Y (ε : ℂ) σ
  let a := responseLiftCoefficients w C s y φ R h u v T E r iPlus iMinus
  let W := fun j => harmonicWave w R h T j a
  let ρ := Reflection.phase ((m : ℝ)*φ)
  let V := fun l => (eastwardSiteEnergy α (restoringHops C D x y s)
    (φ : AddCircle PhasePeriod) l : ℂ)
  have hR : ‖r‖ ≤ U' := by
    cases σ
    · dsimp only [r,responseRatio]
      rw [norm_mul,hεn,one_mul]
      have h := norm_sub_le X (Complex.I*Y)
      rw [norm_mul,Complex.norm_I,one_mul] at h
      exact h.trans (by dsimp [U']; linarith)
    · dsimp only [r,responseRatio]
      rw [norm_mul,hεn,one_mul]
      have h := norm_add_le X (Complex.I*Y)
      rw [norm_mul,Complex.norm_I,one_mul] at h
      exact h.trans (by dsimp [U']; linarith)
  obtain ⟨hT,hn₁,hsmall,hQ,hF,hentry⟩ := hEs.2 X Y σ hX hY
  let B := s^(h+2)+s*‖T-(t s : ℂ)‖+‖T-(t s : ℂ)‖^2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let K' := K*B/s^(h+1)
  have hK' : 0 ≤ K' := by dsimp [K']; positivity
  have hnormK : K'*|s|^(h+1) = K*B := by
    rw [abs_of_pos hs]
    exact div_mul_cancel₀ _ (pow_ne_zero _ hs.ne')
  have hentry' :
      let A₀ := responseEffectivePair w C s y R h u v T E
      let ξ := T-(t s : ℂ)
      ‖A₀ iPlus iPlus-(e s : ℂ)+(vStar : ℂ)*ξ‖ ≤ K'*|s|^(h+1) ∧
      ‖A₀ iMinus iMinus-(e s : ℂ)-(vStar : ℂ)*ξ‖ ≤ K'*|s|^(h+1) ∧
      ‖A₀ iPlus iMinus-(μ : ℂ)*(ε : ℂ)‖ ≤ K'*|s|^(h+1) ∧
      ‖A₀ iMinus iPlus-(μ : ℂ)*(ε : ℂ)‖ ≤ K'*|s|^(h+1) := by
    simpa only [hnormK,B] using hentry
  have hnull := responseEffectivePair_tpm_null_scaled w C y s (e s) (t s)
    μ vStar R h u v X Y (ε : ℂ) σ iPlus iMinus hd (ne_of_gt hv) hXY hεp K' U' hK' hR hentry'
  let G' := K'*(1+U')
  have hGK : G'*|s|^(h+1) = G*B := by
    calc
      _ = (K'*|s|^(h+1))*(1+U') := by dsimp [G']; ring
      _ = _ := by rw [hnormK]; dsimp [G]; ring
  have hQ' : ‖complexGuardQ w C s y R h u v T E‖ ≤ M*|s| := by
    simpa only [abs_of_pos hs] using hQ
  have hF' : ‖complexGuardF w C s y R h u v T E‖ ≤ L*|s| := by
    simpa only [abs_of_pos hs] using hF
  change ∀ j : ℤ, ‖W j / complexCarrier T j - responseCarrier k ρ r j‖ ≤ P*s ∧
    ‖waveDefect (bondAt α C s φ u v) V E W j / complexCarrier T j‖ ≤
      (2*F+2*G)*B
  intro j
  have hp := responseLift_profile w C s y φ k R h u v T E r iPlus iMinus M L U'
    hsmall hQ' hF' (by dsimp [U']; linarith) hR m horder hk₁ hk₂ j
  refine ⟨by simpa only [P,abs_of_pos hs] using hp,?_⟩
  have hdef := responseLift_total_defect α C D x y s φ R h u v T E r iPlus iMinus hd hh
    M L U' H G' hsmall hQ' hF' hn₁ (by dsimp [U']; linarith) hR
    (responseLaurentBand_bounded w y R h u v T hT) hnull j
  have hdef' : ‖waveDefect (bondAt α C s φ u v) V E W j /
      complexCarrier T j‖ ≤ 2*(F*s^(h+2))+2*(G*B) := by
    have hz : G'*s^(h+1) = G*B := by simpa only [abs_of_pos hs] using hGK
    have hdef₀ : ‖waveDefect (bondAt α C s φ u v) V E W j /
        complexCarrier T j‖ ≤ 2*(F*s^(h+2))+2*G'*s^(h+1) := by
      simpa only [F,abs_of_pos hs] using hdef
    rwa [mul_assoc 2 G', hz] at hdef₀
  have hsPow : s^(h+2) ≤ B := le_add_of_nonneg_right (sq_nonneg _) |>.trans' <|
    le_add_of_nonneg_right (by positivity)
  have hF₀ : 0 ≤ F := by dsimp [F,U',H]; positivity
  exact hdef'.trans (by nlinarith [mul_le_mul_of_nonneg_left hsPow hF₀])

end ExtendedHarper
