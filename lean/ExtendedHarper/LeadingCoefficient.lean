import Mathlib.Topology.Baire.Lemmas
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import ExtendedHarper.CancellationGeometry
import ExtendedHarper.ForwardResponse
import ExtendedHarper.HarmonicSchur

/-! The leading reflection coefficient `A` of (3.2) and its vanishing criterion (Lemma
3.1), and the crossing argument of Proposition 6.2: enlarge the chain bond `C` at fixed
product `C D`, then cross a single plane of the signed numerator. -/

noncomputable section
open Set Finset
open scoped BigOperators
namespace ExtendedHarper

/-- Increasing the chain bond at fixed diagonal product strictly enlarges
the admissible axial bounds and makes the other diagonal subordinate. -/
theorem cancellation_increase_chain {C C' D x y : ℝ}
    (hC : 0 < C) (hCC' : C < C') (hD : |D| ≤ C)
    (hx : |x| ≤ C + D) (hy : |y| ≤ C + D) :
    let D' := C * D / C'
    C' * D' = C * D ∧ |D'| < C' ∧ |x| < C' + D' ∧ |y| < C' + D' := by
  dsimp only
  have hC' : 0 < C' := hC.trans hCC'
  have hfrac : D / C' < 1 := (div_lt_iff₀ hC').2 (by
    rw [one_mul]; exact (le_abs_self D).trans_lt (hD.trans_lt hCC'))
  have he : C' + C * D / C' - (C + D) = (C' - C) * (1 - D / C') := by
    field_simp
    ring
  have hsum : C + D < C' + C * D / C' :=
    sub_pos.mp (he.symm ▸ mul_pos (sub_pos.mpr hCC') (sub_pos.mpr hfrac))
  refine ⟨?_, ?_, hx.trans_lt hsum, hy.trans_lt hsum⟩
  · field_simp
  · rw [abs_div, abs_mul, abs_of_pos hC, abs_of_pos hC', div_lt_iff₀ hC']
    calc
      C * |D| ≤ C * C := mul_le_mul_of_nonneg_left hD hC.le
      _ < C' * C' := by nlinarith [mul_pos (sub_pos.mpr hCC') (show 0 < C' + C by positivity)]

/-- The numerator factors in the conjugate-root chart are equations of
planes with unit coefficient of the axial strength y. -/
def cancellationPlanes {ι : Type*} [Fintype ι]
    (c s : ι → ℝ) (p : (ℝ × ℝ) × ℝ) : ℝ :=
  ∏ j, (p.2 + p.1.1 * c j - p.1.2 * s j)

private theorem dense_ne_linear_on_plane {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) :
    Dense {p : ℝ × ℝ | p.1 * a - p.2 * b ≠ 0} := by
  rw [dense_iff_inter_open]
  intro V hV hn
  obtain ⟨p,hp⟩ := hn
  rcases h with ha | hb
  · let W := {u : ℝ | (u,p.2) ∈ V}
    have hW : IsOpen W := hV.preimage (continuous_id.prodMk continuous_const)
    have hpW : p.1 ∈ W := hp
    obtain ⟨u,hu,huW⟩ := (dense_compl_singleton (p.2*b/a)).exists_mem_open hW ⟨_,hpW⟩
    refine ⟨(u,p.2), huW, ?_⟩
    intro hzero
    apply hu
    rw [mem_singleton_iff,eq_div_iff ha]
    exact sub_eq_zero.mp hzero
  · let W := {u : ℝ | (p.1,u) ∈ V}
    have hW : IsOpen W := hV.preimage (continuous_const.prodMk continuous_id)
    have hpW : p.2 ∈ W := hp
    obtain ⟨u,hu,huW⟩ := (dense_compl_singleton (p.1*a/b)).exists_mem_open hW ⟨_,hpW⟩
    refine ⟨(p.1,u), huW, ?_⟩
    intro hzero
    apply hu
    rw [mem_singleton_iff,eq_div_iff hb]
    exact (sub_eq_zero.mp hzero).symm

private theorem cross_one_factor {V : Set ℝ} (hV : IsOpen V)
    {z : ℝ} (hz : z ∈ V) {Q : ℝ → ℝ} (hQ : Continuous Q) (hq : Q z ≠ 0) :
    ∃ u ∈ V, ∃ v ∈ V, ((u-z)*Q u)*((v-z)*Q v) < 0 := by
  let W := V ∩ {x | 0 < Q x*Q z}
  have hW : IsOpen W := hV.inter (isOpen_lt continuous_const (hQ.mul continuous_const))
  obtain ⟨r,hr,hrW⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds ⟨hz, mul_self_pos.mpr hq⟩)
  let u := z-r/2
  let v := z+r/2
  have hu : u ∈ W := by
    apply hrW
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    dsimp [u]
    constructor <;> linarith
  have hv : v ∈ W := by
    apply hrW
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    dsimp [v]
    constructor <;> linarith
  have hs := mul_pos (show 0 < Q u * Q z from hu.2) (show 0 < Q v * Q z from hv.2)
  change 0 < (Q u*Q z)*(Q v*Q z) at hs
  rw [show (Q u*Q z)*(Q v*Q z) = (Q u*Q v)*(Q z)^2 by ring] at hs
  refine ⟨u,hu.1,v,hv.1,?_⟩
  rw [show ((u-z)*Q u)*((v-z)*Q v) = ((u-z)*(v-z))*(Q u*Q v) by ring]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by dsimp [u]; linarith)
    (by dsimp [v]; linarith)) (pos_of_mul_pos_left hs (sq_nonneg (Q z)))

/-- Move along one zero plane, avoiding its intersections with all the
other planes, then cross transversally by changing only y. -/
theorem cancellationPlanes_cross {ι : Type*} [Fintype ι]
    (c s : ι → ℝ) (hinj : Function.Injective (fun i => (c i, s i)))
    {U : Set ((ℝ × ℝ) × ℝ)} (hU : IsOpen U) {p : (ℝ × ℝ) × ℝ} (hp : p ∈ U)
    (hz : cancellationPlanes c s p = 0) :
    ∃ u ∈ U, ∃ v ∈ U, cancellationPlanes c s u * cancellationPlanes c s v < 0 := by
  classical
  obtain ⟨i,hi⟩ : ∃ i, p.2 + p.1.1 * c i - p.1.2 * s i = 0 := by
    simpa only [cancellationPlanes, Finset.prod_eq_zero_iff, Finset.mem_univ,
      true_and] using hz
  let chart (z : ℝ × ℝ) : (ℝ × ℝ) × ℝ := (z, -(z.1 * c i) + z.2 * s i)
  let V := chart ⁻¹' U
  have hV : IsOpen V := hU.preimage (by fun_prop)
  have hpV : p.1 ∈ V := by
    change chart p.1 ∈ U
    have he : chart p.1 = p := Prod.ext rfl (by dsimp [chart]; linarith only [hi])
    rwa [he]
  let S (j : ι) := {z : ℝ × ℝ | z.1 * (c j - c i) - z.2 * (s j - s i) ≠ 0}
  have hd : Dense (⋂ j ∈ (Finset.univ.erase i : Finset ι), S j) := by
    refine dense_biInter_of_isOpen (S := ((Finset.univ.erase i : Finset ι) : Set ι)) ?_ ?_ ?_
    · intro j hj
      exact isOpen_ne_fun (by fun_prop) continuous_const
    · exact (Finset.finite_toSet _).countable
    · intro j hj
      refine dense_ne_linear_on_plane ?_
      by_contra! hh
      exact (Finset.mem_erase.mp hj).1 (hinj (Prod.ext (sub_eq_zero.mp hh.1) (sub_eq_zero.mp hh.2)))
  obtain ⟨q,hq,hqV⟩ := hd.exists_mem_open hV ⟨_,hpV⟩
  let z := (chart q).2
  let W := {y : ℝ | (q,y) ∈ U}
  have hW : IsOpen W := hU.preimage (continuous_const.prodMk continuous_id)
  have hzW : z ∈ W := hqV
  let Q (y : ℝ) := ∏ j ∈ Finset.univ.erase i, (y + q.1 * c j - q.2 * s j)
  have hQ : Continuous Q := continuous_finsetProd _ (fun _ _ => by fun_prop)
  have hnQ : Q z ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    have hh := mem_iInter₂.mp hq j hj
    change q.1 * (c j - c i) - q.2 * (s j - s i) ≠ 0 at hh
    simpa only [z, chart, show -(q.1*c i)+q.2*s i+q.1*c j-q.2*s j =
      q.1 * (c j - c i) - q.2 * (s j - s i) by ring] using hh
  obtain ⟨u,hu,v,hv,hs⟩ := cross_one_factor hW hzW hQ hnQ
  have he (y : ℝ) : cancellationPlanes c s (q,y) = (y-z)*Q y := by
    unfold cancellationPlanes
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    dsimp [z, chart, Q]
    ring
  exact ⟨(q,u),hu,(q,v),hv,by simpa only [he] using hs⟩

private theorem irrational_int_coeff {α : ℝ} (hα : Irrational α) {p q : ℤ}
    (h : (p : ℝ)*α = q) : p = 0 := by
  by_contra hne
  apply hα
  refine ⟨(q : ℚ)/(p : ℚ),?_⟩
  rw [Rat.cast_div,Rat.cast_intCast,Rat.cast_intCast]
  exact (div_eq_iff (Int.cast_ne_zero.mpr hne)).mpr (by linarith only [h, mul_comm α (p : ℝ)])

theorem cancellation_angle_injective {α : ℝ} (hα : Irrational α)
    (R : ℤ) (h : ℕ) :
    Function.Injective (fun j : Fin h =>
      let θ := Reflection.midpointAngle (Real.pi*α) R h j.val
      (Real.cos θ, Real.sin θ)) := by
  intro i j hij
  let θ₁ := Reflection.midpointAngle (Real.pi*α) R h i.val
  let θ₂ := Reflection.midpointAngle (Real.pi*α) R h j.val
  have hphase : Reflection.phase θ₁ = Reflection.phase θ₂ := by
    simp only [Reflection.phase, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      show Real.cos θ₁ = Real.cos θ₂ from congrArg Prod.fst hij,
      show Real.sin θ₁ = Real.sin θ₂ from congrArg Prod.snd hij]
  obtain ⟨q,hq⟩ := Complex.exp_eq_exp_iff_exists_int.mp hphase
  have hm := congrArg Complex.im hq
  simp [Complex.mul_im] at hm
  have he : (((i.val : ℤ)-j.val : ℤ) : ℝ)*α = q := by
    apply mul_right_cancel₀ Real.pi_ne_zero
    dsimp [θ₁,θ₂,Reflection.midpointAngle] at hm
    push_cast
    linear_combination (1/2 : ℝ)*hm
  have he0 := irrational_int_coeff hα (q := q) he
  apply Fin.ext
  omega

/-- The numerator of the leading reflection coefficient (3.2): the product
of the forward crossings `L(θ_ν) = y + u e^{iθ_ν} + v e^{-iθ_ν}` at the
midpoint angles, for roots `u + v = x`, `u v = C D`. -/
def leadingNumerator (α y : ℝ) (R : ℤ) (h : ℕ) (u v : ℂ) : ℂ :=
  ∏ j ∈ range h, Reflection.markFactor u v y (Reflection.midpointAngle (Real.pi*α) R h j)

/-- The denominator of (3.2): the product of the intermediate detunings
`Δ_ν = E₀ - E_ν`, `1 ≤ ν < h`. -/
def leadingDenominator (α : ℝ) (R : ℤ) (h : ℕ) (C : ℝ) : ℝ :=
  ∏ j ∈ range (h-1),
    (rowFreeEnergy (Real.pi*α) R h C 0-rowFreeEnergy (Real.pi*α) R h C ((j : ℤ)+1))

/-- The leading reflection coefficient `A` of (3.2), with `h = |m|` and
`R = 1-n`, evaluated at one choice of the roots of `z² - x z + C D`.
`leadingAmplitude_eq_product` shows that every choice of roots gives
this value, which is real (Lemma 3.1). -/
def leadingAmplitude (α : ℝ) (n m : ℤ) (C D x y : ℝ) : ℝ :=
  (leadingNumerator α y (1-n) m.natAbs (Reflection.exists_reflection_roots x (C*D)).choose
      (Reflection.exists_reflection_roots x (C*D)).choose_spec.choose /
    (leadingDenominator α (1-n) m.natAbs C : ℂ)).re

/-- Step 3 of Lemma 3.1: the crossings at opposite midpoints multiply to
`𝒫(θ_ν)` and the unpaired middle crossing is `y + (-1)^R x`, so the
numerator is real and does not depend on the choice of roots. -/
theorem leadingNumerator_eq_paired (α x y P : ℝ) (R : ℤ) (h : ℕ) (u v : ℂ)
    (hs : u+v = (x : ℂ)) (hp : u*v = (P : ℂ)) :
    leadingNumerator α y R h u v =
      (((y+(-1 : ℝ)^R*x)^(h%2) * ∏ j ∈ range (h/2),
        Reflection.restoredMark x y P (Reflection.midpointAngle (Real.pi*α) R h j) : ℝ) : ℂ) := by
  unfold leadingNumerator
  rw [← Fin.prod_univ_eq_prod_range (fun j => Reflection.markFactor u v y
      (Reflection.midpointAngle (Real.pi*α) R h j)) h,
    Reflection.midpoint_factor_product (Real.pi*α) R h x y P u v hs hp]
  push_cast
  rfl

/-- Each detuning is rescaled by C'/C, so the h-1 intermediate
denominators have exactly the indicated positive scaling for C,C'>0. -/
theorem cancellation_detuning_scaling (α : ℝ) (R : ℤ) (h : ℕ)
    (C C' : ℝ) (hC : C ≠ 0) :
    (∏ j ∈ range (h-1),
      (rowFreeEnergy (Real.pi*α) R h C' 0-rowFreeEnergy (Real.pi*α) R h C' ((j : ℤ)+1))) =
    (C'/C)^(h-1) * ∏ j ∈ range (h-1),
      (rowFreeEnergy (Real.pi*α) R h C 0-rowFreeEnergy (Real.pi*α) R h C ((j : ℤ)+1)) := by
  have he (j : ℕ) :
      rowFreeEnergy (Real.pi*α) R h C' 0-rowFreeEnergy (Real.pi*α) R h C' ((j : ℤ)+1) =
        (C'/C)*(rowFreeEnergy (Real.pi*α) R h C 0 -
          rowFreeEnergy (Real.pi*α) R h C ((j : ℤ)+1)) := by
    unfold rowFreeEnergy
    field_simp
  simp_rw [he]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_range]

/-- No intermediate detuning vanishes at irrational flux. -/
theorem leadingDenominator_ne_zero (α : ℝ) (hα : Irrational α) (R : ℤ)
    (h : ℕ) (C : ℝ) (hC : C ≠ 0) :
    leadingDenominator α R h C ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj hz
  have hj' := mem_range.mp hj
  have he := (rowFreeEnergy_eq_at_resonance_iff α hα R h C hC ((j : ℤ)+1)).mp
    (sub_eq_zero.mp hz).symm
  omega

/-- The real value of (3.2): the paired numerator over the detunings. -/
theorem amplitude_formula (α : ℝ) (n m : ℤ) (C D x y : ℝ) :
    let R := 1-n
    let h := m.natAbs
    let w := Real.pi*α
    leadingAmplitude α n m C D x y =
      ((y+(-1 : ℝ)^R*x)^(h%2)*∏ j ∈ range (h/2),
        Reflection.restoredMark x y (C*D) (Reflection.midpointAngle w R h j)) /
        leadingDenominator α R h C := by
  dsimp only
  obtain ⟨hs, hp⟩ := (Reflection.exists_reflection_roots x (C*D)).choose_spec.choose_spec
  unfold leadingAmplitude
  rw [leadingNumerator_eq_paired α x y (C*D) (1-n) m.natAbs _ _ hs hp,
    ← Complex.ofReal_div, Complex.ofReal_re]

/-- Lemma 3.1, (3.2): for either ordering of the roots `u + v = x`,
`u v = C D`, the product formula gives the real coefficient `A`. -/
theorem leadingAmplitude_eq_product (α : ℝ) (n m : ℤ) (C D x y : ℝ) (u v : ℂ)
    (hs : u+v = (x : ℂ)) (hp : u*v = ((C*D : ℝ) : ℂ)) :
    (leadingAmplitude α n m C D x y : ℂ) =
      leadingNumerator α y (1-n) m.natAbs u v / (leadingDenominator α (1-n) m.natAbs C : ℂ) := by
  rw [amplitude_formula, leadingNumerator_eq_paired α x y (C*D) (1-n) m.natAbs u v hs hp,
    Complex.ofReal_div]

/-- Lemma 3.1: `A` vanishes exactly when `𝒫(θ_ν) = 0` for some `0 ≤ ν < h`. -/
theorem leadingAmplitude_ne_zero_iff (α : ℝ) (hα : Irrational α) (n m : ℤ)
    (C D x y : ℝ) (hC : C ≠ 0) :
    leadingAmplitude α n m C D x y ≠ 0 ↔
      ∀ j < m.natAbs, Reflection.restoredMark x y (C*D)
        (Reflection.midpointAngle (Real.pi*α) (1-n) m.natAbs j) ≠ 0 := by
  obtain ⟨u, v, hs, hp⟩ := Reflection.exists_reflection_roots x (C*D)
  have hA := leadingAmplitude_eq_product α n m C D x y u v hs hp
  have hd : (leadingDenominator α (1-n) m.natAbs C : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (leadingDenominator_ne_zero α hα (1-n) m.natAbs C hC)
  have hN := Reflection.midpoint_factor_product_ne_zero_iff (Real.pi*α) (1-n) m.natAbs
    x y (C*D) u v hs hp
  have hfin : leadingNumerator α y (1-n) m.natAbs u v =
      ∏ j : Fin m.natAbs, Reflection.markFactor u v y
        (Reflection.midpointAngle (Real.pi*α) (1-n) m.natAbs j.val) := by
    unfold leadingNumerator
    exact (Fin.prod_univ_eq_prod_range (fun j => Reflection.markFactor u v y
      (Reflection.midpointAngle (Real.pi*α) (1-n) m.natAbs j)) m.natAbs).symm
  rw [← hN, ← hfin]
  constructor
  · intro hne hz
    apply hne
    exact_mod_cast (show (leadingAmplitude α n m C D x y : ℂ) = 0 by
      rw [hA, hz, zero_div])
  · intro hne hz
    apply hne
    have h0 : leadingNumerator α y (1-n) m.natAbs u v /
        (leadingDenominator α (1-n) m.natAbs C : ℂ) = 0 := by
      rw [← hA, hz, Complex.ofReal_zero]
    exact (div_eq_zero_iff.mp h0).resolve_right hd

/-- At fixed x, y and diagonal product, a change of the positive chain
strength just scales every nonzero intermediate detuning. -/
theorem cancellation_preserve_zero (α : ℝ) (hα : Irrational α) (n m : ℤ)
    (hh : 0 < m.natAbs) {C C' D D' x y : ℝ} (hC : C ≠ 0) (hC' : C' ≠ 0)
    (hP : C' * D' = C * D) :
    leadingAmplitude α n m C' D' x y = 0 ↔
      leadingAmplitude α n m C D x y = 0 := by
  rw [amplitude_formula α n m C, amplitude_formula α n m C', hP]
  have hscale : leadingDenominator α (1-n) m.natAbs C' =
      (C'/C)^(m.natAbs-1) * leadingDenominator α (1-n) m.natAbs C :=
    cancellation_detuning_scaling α (1-n) m.natAbs C C' hC
  have hden := leadingDenominator_ne_zero α hα (1-n) m.natAbs C hC
  rw [hscale,div_eq_zero_iff,div_eq_zero_iff]
  simp only [hden, mul_ne_zero (pow_ne_zero _ (div_ne_zero hC' hC)) hden, or_false]

private theorem pair_positive (α : ℝ) (hα : Irrational α) (R : ℤ)
    {h j : ℕ} (hj : j < h/2) (x P y : ℝ) (hd : 4*P < x^2) :
    0 < Reflection.restoredMark x y P (Reflection.midpointAngle (Real.pi*α) R h j) := by
  let θ := Reflection.midpointAngle (Real.pi*α) R h j
  have hc := pairedCos_sq_lt_one hα R hj
  change Real.cos θ ^ 2 < 1 at hc
  have ht := Real.sin_sq_add_cos_sq θ
  have hs : 0 < Real.sin θ ^ 2 := by linarith
  have he : Reflection.restoredMark x y P θ =
      (y + x * Real.cos θ)^2 + (x^2-4*P)*Real.sin θ^2 := by
    unfold Reflection.restoredMark
    linear_combination -(x^2)*ht
  change 0 < Reflection.restoredMark x y P θ
  rw [he]
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (sub_pos.mpr hd) hs)

private theorem real_root_cross (α : ℝ) (hα : Irrational α) (n m : ℤ)
    (hh : 0 < m.natAbs) (C D x y : ℝ) (hC : 0 < C) (hreal : 4*(C*D) < x^2)
    {V : Set ℝ} (hV : IsOpen V) (hy : y ∈ V)
    (hz : leadingAmplitude α n m C D x y = 0) :
    ∃ u ∈ V, ∃ v ∈ V,
      leadingAmplitude α n m C D x u *
        leadingAmplitude α n m C D x v < 0 := by
  let h := m.natAbs
  let R := 1-n
  let Q (z : ℝ) := (∏ j ∈ range (h/2),
    Reflection.restoredMark x z (C*D) (Reflection.midpointAngle (Real.pi*α) R h j)) /
      leadingDenominator α R h C
  have hQ : Continuous Q := (continuous_finsetProd _ fun j _ => by
    unfold Reflection.restoredMark
    fun_prop).div_const _
  have hnQ (z : ℝ) : Q z ≠ 0 := div_ne_zero (Finset.prod_ne_zero_iff.mpr fun j hj =>
    (pair_positive α hα R (mem_range.mp hj) x (C*D) z hreal).ne')
    (leadingDenominator_ne_zero α hα R h C hC.ne')
  have he (z : ℝ) : leadingAmplitude α n m C D x z =
      (z+(-1 : ℝ)^R*x)^(h%2) * Q z := by
    rw [amplitude_formula α n m C]
    exact mul_div_assoc _ _ _
  have hy0 := (mul_eq_zero.mp ((he y).symm.trans hz)).resolve_right (hnQ y)
  have hm : h%2 = 1 := by
    by_contra hne
    have h0 : h%2 = 0 := by omega
    simp [h0] at hy0
  have hz0 : y + (-1 : ℝ)^R*x = 0 := by simpa only [hm,pow_one] using hy0
  have hfactor (z : ℝ) : leadingAmplitude α n m C D x z = (z-y)*Q z := by
    rw [he,hm,pow_one]
    congr 1
    linarith only [hz0]
  simpa only [← hfactor] using cross_one_factor hV hy hQ (hnQ y)

private theorem conjugate_factor (x t y θ : ℝ) :
    Reflection.markFactor (((x : ℂ) + (t : ℂ)*Complex.I)/2)
      (((x : ℂ) - (t : ℂ)*Complex.I)/2) y θ =
        ((y + x * Real.cos θ - t * Real.sin θ : ℝ) : ℂ) := by
  rw [Reflection.markFactor, div_eq_mul_inv ((↑x - ↑t * Complex.I) / 2),
    Reflection.phase_inv]
  simp only [Reflection.phase, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_neg,
    Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul]
  linear_combination (↑t * ↑(Real.sin θ) : ℂ) * Complex.I_sq

private theorem planes_formula (α : ℝ) (hα : Irrational α) (n m : ℤ)
    (hh : 0 < m.natAbs) (C x t y : ℝ) (hC : C ≠ 0) :
    let R := 1-n
    let h := m.natAbs
    let θ := fun j : Fin h => Reflection.midpointAngle (Real.pi*α) R h j.val
    leadingAmplitude α n m C ((x^2+t^2)/(4*C)) x y =
      cancellationPlanes (fun j => Real.cos (θ j)) (fun j => Real.sin (θ j)) ((x,t),y) /
        leadingDenominator α R h C := by
  dsimp only
  let u : ℂ := ((x : ℂ) + (t : ℂ)*Complex.I)/2
  let v : ℂ := ((x : ℂ) - (t : ℂ)*Complex.I)/2
  have hsum : u+v = (x : ℂ) := by dsimp [u,v]; ring
  have hP : C * ((x^2+t^2)/(4*C)) = (x^2+t^2)/4 := by
    field_simp
  have hprod : u*v = ((C*((x^2+t^2)/(4*C)) : ℝ) : ℂ) := by
    rw [hP]
    push_cast
    dsimp [u,v]
    linear_combination -((t : ℂ)^2/4) * Complex.I_sq
  rw [amplitude_formula α n m C]
  congr 1
  have he := Reflection.midpoint_factor_product (Real.pi*α) (1-n) m.natAbs x y _ u v hsum hprod
  simp_rw [show ∀ θ, Reflection.markFactor u v y θ = _ from conjugate_factor x t y] at he
  apply Complex.ofReal_injective
  simpa only [cancellationPlanes, Complex.ofReal_prod, Complex.ofReal_mul,
    Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_zpow, Complex.ofReal_neg,
    Complex.ofReal_one] using he.symm

/-- In the strict admissible region, either the odd central factor or a
single conjugate-chart plane gives nearby opposite amplitudes. -/
theorem cancellation_cross_strict (α : ℝ) (hα : Irrational α) (n m : ℤ)
    (hh : 0 < m.natAbs) (C D x y : ℝ) (hC : 0 < C)
    {V : Set ((ℝ × ℝ) × ℝ)} (hV : IsOpen V) (hv : ((x,D),y) ∈ V)
    (hz : leadingAmplitude α n m C D x y = 0) :
    let A := fun z : (ℝ × ℝ) × ℝ => leadingAmplitude α n m C z.1.2 z.1.1 z.2
    ∃ u ∈ V, ∃ v ∈ V, A u * A v < 0 := by
  dsimp only
  by_cases hreal : 4*(C*D) < x^2
  · let embed (z : ℝ) := ((x,D),z)
    have hW : IsOpen (embed ⁻¹' V) := hV.preimage (by fun_prop)
    obtain ⟨u,hu,v,hv,hs⟩ := real_root_cross α hα n m hh C D x y hC hreal hW hv hz
    exact ⟨embed u,hu,embed v,hv,hs⟩
  · let t := Real.sqrt (4*(C*D)-x^2)
    have ht : t^2 = 4*(C*D)-x^2 := Real.sq_sqrt (sub_nonneg.mpr (le_of_not_gt hreal))
    let embed (z : (ℝ × ℝ) × ℝ) := ((z.1.1,(z.1.1^2+z.1.2^2)/(4*C)),z.2)
    have hW : IsOpen (embed ⁻¹' V) := hV.preimage (by fun_prop)
    have hD : (x^2+t^2)/(4*C) = D := by
      apply (div_eq_iff (by positivity)).2
      linarith only [ht, show 4*(C*D) = D*(4*C) by ring]
    have hp : ((x,t),y) ∈ embed ⁻¹' V := by
      change ((x,(x^2+t^2)/(4*C)),y) ∈ V
      rwa [hD]
    let θ := fun j : Fin m.natAbs =>
      Reflection.midpointAngle (Real.pi*α) (1-n) m.natAbs j.val
    let P := cancellationPlanes (fun j => Real.cos (θ j)) (fun j => Real.sin (θ j))
    let den := leadingDenominator α (1-n) m.natAbs C
    have hden : den ≠ 0 := leadingDenominator_ne_zero α hα _ _ _ hC.ne'
    have he (z : (ℝ × ℝ) × ℝ) :
        leadingAmplitude α n m C (embed z).1.2 (embed z).1.1 (embed z).2 =
          P z / den := planes_formula α hα n m hh C z.1.1 z.1.2 z.2 hC.ne'
    have hpZ : P ((x,t),y) = 0 := by
      have he' := he ((x,t),y)
      change leadingAmplitude α n m C ((x^2+t^2)/(4*C)) x y = _ at he'
      rwa [hD,hz,eq_comm,div_eq_zero_iff,or_iff_left hden] at he'
    obtain ⟨u,hu,v,hv,hs⟩ := cancellationPlanes_cross _ _
      (cancellation_angle_injective hα (1-n) m.natAbs) hW hp hpZ
    refine ⟨embed u,hu,embed v,hv,?_⟩
    rw [he,he,div_mul_div_comm]
    exact div_neg_of_neg_of_pos hs (mul_self_pos.mpr hden)

/-- With a preliminary arbitrarily small increase of C at fixed CD,
both signs occur in every open neighborhood of a closed-bound cancellation.
The witnesses obey the strict bounds. -/
theorem cancellation_both_signs_closedBounds (α : ℝ) (hα : Irrational α)
    (n m : ℤ) (hh : 0 < m.natAbs) (C D x y : ℝ) (hC : 0 < C)
    (hD : |D| ≤ C) (hx : |x| ≤ C+D) (hy : |y| ≤ C+D)
    (hzero : leadingAmplitude α n m C D x y = 0)
    {U : Set (ℝ × ((ℝ × ℝ) × ℝ))} (hU : IsOpen U) (hz : (C,((x,D),y)) ∈ U) :
    let good := fun p : ℝ × ((ℝ × ℝ) × ℝ) =>
      0 < p.1 ∧ |p.2.1.2| < p.1 ∧ |p.2.1.1| < p.1+p.2.1.2 ∧ |p.2.2| < p.1+p.2.1.2
    let A := fun p : ℝ × ((ℝ × ℝ) × ℝ) =>
      leadingAmplitude α n m p.1 p.2.1.2 p.2.1.1 p.2.2
    (∃ u ∈ U, good u ∧ 0 < A u) ∧ (∃ v ∈ U, good v ∧ A v < 0) := by
  dsimp only
  let curve (q : ℝ) := (q,((x,C*D/q),y))
  have hc : ContinuousAt curve C := continuousAt_id.prodMk
    (continuousAt_const.prodMk (continuousAt_const.div continuousAt_id hC.ne') |>.prodMk continuousAt_const)
  have hCurve : curve C ∈ U := by
    have he : C*D/C = D := by field_simp
    simpa [curve,he] using hz
  obtain ⟨r,hr,hrU⟩ := Metric.mem_nhds_iff.mp (hc (hU.mem_nhds hCurve))
  let C' := C+r/2
  have hCC' : C < C' := by dsimp [C']; linarith
  have hC' := hC.trans hCC'
  have hpU : curve C' ∈ U := by
    apply hrU
    rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr hCC')]
    dsimp [C']
    linarith
  let D' := C*D/C'
  obtain ⟨hprod,hD',hx',hy'⟩ := cancellation_increase_chain hC hCC' hD hx hy
  have hzero' := (cancellation_preserve_zero α hα n m hh hC.ne' hC'.ne' hprod).mpr hzero
  let V : Set ((ℝ × ℝ) × ℝ) := {z | (C',z) ∈ U} ∩
    {z | |z.1.2| < C' ∧ |z.1.1| < C'+z.1.2 ∧ |z.2| < C'+z.1.2}
  have ha := isOpen_lt (f := fun z : (ℝ × ℝ) × ℝ => |z.1.2|) (g := fun _ => C')
    (by fun_prop) continuous_const
  have hb := isOpen_lt (f := fun z : (ℝ × ℝ) × ℝ => |z.1.1|)
    (g := fun z => C'+z.1.2) (by fun_prop) (by fun_prop)
  have hd := isOpen_lt (f := fun z : (ℝ × ℝ) × ℝ => |z.2|)
    (g := fun z => C'+z.1.2) (by fun_prop) (by fun_prop)
  have hV : IsOpen V := (hU.preimage (continuous_const.prodMk continuous_id)).inter
    (ha.inter (hb.inter hd))
  obtain ⟨u,hu,v,hv,hs⟩ := cancellation_cross_strict α hα n m hh C' D' x y hC' hV
    ⟨hpU,hD',hx',hy'⟩ hzero'
  rcases mul_neg_iff.mp hs with hp|hp
  · exact ⟨⟨(C',u),hu.1,⟨hC',hu.2⟩,hp.1⟩,⟨(C',v),hv.1,⟨hC',hv.2⟩,hp.2⟩⟩
  · exact ⟨⟨(C',v),hv.1,⟨hC',hv.2⟩,hp.2⟩,⟨(C',u),hu.1,⟨hC',hu.2⟩,hp.1⟩⟩

end ExtendedHarper
