import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.NumberTheory.Real.Irrational
import ExtendedHarper.JMInvariantSplittingDichotomy

/-! Uniform Cesàro convergence along the irrational rotation, from bounded character
sums and uniform trigonometric approximation. -/

noncomputable section
namespace ExtendedHarper
open Finset MeasureTheory Filter
open scoped BigOperators Topology

variable {T : ℝ} [Fact (0 < T)]

/-- Finite orbit average, expressed directly on the additive phase circle. -/
def jmRotationAverage (a : AddCircle T) (f : AddCircle T → ℂ) (N : ℕ)
    (p : AddCircle T) : ℂ :=
  (∑ j ∈ range N, f (p + j • a)) / (N : ℂ)

omit [Fact (0 < T)] in
private theorem jm_fourier_translate (k : ℤ) (p a : AddCircle T) :
    fourier k (p+a) = fourier k p * fourier k a := by
  simp only [fourier_apply,zsmul_add,AddCircle.toCircle_add,Circle.coe_mul]

omit [Fact (0 < T)] in
private theorem jm_fourier_norm (k : ℤ) (p : AddCircle T) : ‖fourier k p‖ = 1 := by
  rw [fourier_apply]
  exact Circle.norm_coe _

omit [Fact (0 < T)] in
private theorem jm_fourier_iterate (k : ℤ) (a : AddCircle T) (j : ℕ) :
    fourier k (j • a) = (fourier k a)^j := by
  induction j with
  | zero => simp
  | succ j ih => rw [succ_nsmul,jm_fourier_translate,ih,pow_succ]

private theorem jm_fourier_ne_one (a : ℝ) (ha : Irrational (a/T)) (k : ℤ) (hk : k ≠ 0) :
    fourier k (a : AddCircle T) ≠ 1 := by
  intro h
  have hz : k • (a : AddCircle T) = 0 := by
    apply AddCircle.injective_toCircle (Fact.out : 0 < T).ne'
    apply Subtype.ext
    simpa only [← fourier_apply, fourier_zero'] using h
  rw [← QuotientAddGroup.mk_zsmul, AddCircle.coe_eq_zero_iff] at hz
  obtain ⟨l,hl⟩ := hz
  simp only [zsmul_eq_mul] at hl
  have hirr := ha.intCast_mul hk
  apply hirr.ne_int l
  rw [← mul_div_assoc]
  apply (div_eq_iff (Fact.out : 0 < T).ne').mpr
  simpa only [mul_comm] using hl.symm

private theorem jm_fourier_integral_zero (k : ℤ) (a : AddCircle T)
    (ha : fourier k a ≠ 1) :
    (∫ p : AddCircle T, fourier k p ∂AddCircle.haarAddCircle) = 0 := by
  have h := integral_add_right_eq_self (μ := AddCircle.haarAddCircle) (fourier k) a
  simp_rw [jm_fourier_translate] at h
  rw [integral_mul_const] at h
  let I := ∫ p : AddCircle T, fourier k p ∂AddCircle.haarAddCircle
  change I*fourier k a = I at h
  exact (mul_eq_zero.mp (show I*(fourier k a-1) = 0 by rw [mul_sub,mul_one,h,sub_self])).resolve_right
    (sub_ne_zero.mpr ha)

private def jmUniformAverage (a : AddCircle T) (f : C(AddCircle T, ℂ)) : Prop :=
  ∀ ε > (0 : ℝ), ∃ N₀ : ℕ, ∀ p : AddCircle T, ∀ N ≥ N₀,
    ‖jmRotationAverage a f N p - (∫ x, f x ∂AddCircle.haarAddCircle)‖ ≤ ε

private theorem jmUniformAverage_fourier (a : ℝ) (ha : Irrational (a/T)) (k : ℤ) :
    jmUniformAverage (a : AddCircle T) (fourier k) := by
  intro ε hε
  by_cases hk : k = 0
  · subst k
    refine ⟨1,?_⟩
    intro p N hN
    have hNz : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    simpa only [jmRotationAverage,fourier_zero,Finset.sum_const,Finset.card_range,
      nsmul_eq_mul,mul_one,div_self hNz,integral_const,probReal_univ,one_smul,sub_self,norm_zero]
      using hε.le
  · let z := fourier k (a : AddCircle T)
    have hzne : z ≠ 1 := jm_fourier_ne_one a ha k hk
    have hz : ‖z‖ = 1 := jm_fourier_norm k _
    have hden : 0 < ‖z-1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzne)
    let M : ℝ := 2 / ‖z-1‖
    obtain ⟨N₀,hN₀⟩ := exists_nat_gt (M / ε)
    refine ⟨max 1 N₀,?_⟩
    intro p N hN
    have hNp : (0 : ℝ) < N := by
      exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one ((le_max_left _ _).trans hN))
    have hNN : (N₀ : ℝ) ≤ N := by exact_mod_cast ((le_max_right 1 N₀).trans hN)
    rw [jm_fourier_integral_zero k (a : AddCircle T) hzne,sub_zero]
    unfold jmRotationAverage
    simp_rw [jm_fourier_translate,jm_fourier_iterate]
    change ‖(∑ j ∈ range N, fourier k p * z^j) / (N : ℂ)‖ ≤ ε
    rw [← Finset.mul_sum, geom_sum_eq hzne, norm_div,norm_mul,jm_fourier_norm,
      one_mul,norm_div, Complex.norm_natCast]
    apply (div_le_iff₀ hNp).mpr
    have hnum : ‖z^N-1‖ ≤ 2 := by
      calc
        _ ≤ ‖z^N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = _ := by norm_num [norm_pow,hz]
    have hM : M ≤ ε * (N : ℝ) := by
      have hh := (div_lt_iff₀ hε).mp (hN₀.trans_le hNN)
      nlinarith
    exact (div_le_div_of_nonneg_right hnum hden.le).trans hM

private theorem jm_continuous_integrable (f : C(AddCircle T, ℂ)) :
    Integrable f AddCircle.haarAddCircle :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- Haar averaging on the compact phase circle has norm at most one. -/
theorem jm_haarMean_norm_le (f : C(AddCircle T, ℂ)) :
    ‖∫ p, f p ∂AddCircle.haarAddCircle‖ ≤ ‖f‖ := by
  simpa only [probReal_univ,mul_one] using
    (norm_integral_le_of_norm_le_const
      (μ := (AddCircle.haarAddCircle : Measure (AddCircle T)))
      (Filter.Eventually.of_forall (fun p => f.norm_coe_le_norm p)))

private theorem jmRotationAverage_norm_le (a : AddCircle T)
    (f : C(AddCircle T, ℂ)) (N : ℕ) (hN : 0 < N) (p : AddCircle T) :
    ‖jmRotationAverage a f N p‖ ≤ ‖f‖ := by
  rw [jmRotationAverage,norm_div,Complex.norm_natCast]
  apply (div_le_iff₀ (by exact_mod_cast hN)).mpr
  calc
    _ ≤ ∑ j ∈ range N, ‖f (p+j • a)‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ range N, ‖f‖ := sum_le_sum (fun j _ => f.norm_coe_le_norm _)
    _ = _ := by simp [nsmul_eq_mul,mul_comm]

private def jmRotationError (a : AddCircle T) (f : C(AddCircle T, ℂ))
    (N : ℕ) (p : AddCircle T) : ℂ :=
  jmRotationAverage a f N p - ∫ x, f x ∂AddCircle.haarAddCircle

private theorem jmRotationError_add (a : AddCircle T) (f g : C(AddCircle T, ℂ))
    (N : ℕ) (p : AddCircle T) :
    jmRotationError a (f+g) N p =
      jmRotationError a f N p + jmRotationError a g N p := by
  simp only [jmRotationError,jmRotationAverage,ContinuousMap.add_apply,
    Finset.sum_add_distrib,add_div,integral_add (jm_continuous_integrable f)
      (jm_continuous_integrable g)]
  ring

private theorem jmRotationError_smul (a : AddCircle T) (c : ℂ)
    (f : C(AddCircle T, ℂ)) (N : ℕ) (p : AddCircle T) :
    jmRotationError a (c • f) N p = c * jmRotationError a f N p := by
  simp only [jmRotationError,jmRotationAverage,ContinuousMap.smul_apply,smul_eq_mul,
    ← Finset.mul_sum,integral_const_mul,mul_div_assoc,mul_sub]

private theorem jmUniformAverage_span (a : ℝ) (ha : Irrational (a/T))
    {f : C(AddCircle T, ℂ)} (hf : f ∈ Submodule.span ℂ (Set.range (fourier (T := T)))) :
    jmUniformAverage (a : AddCircle T) f := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨k,rfl⟩ := hg
    exact jmUniformAverage_fourier a ha k
  | zero =>
    intro ε hε
    exact ⟨0,fun p N _ => by simp [jmRotationAverage,hε.le]⟩
  | add f g hf hg hF hG =>
    intro ε hε
    obtain ⟨N₁,h₁⟩ := hF (ε/2) (by positivity)
    obtain ⟨N₂,h₂⟩ := hG (ε/2) (by positivity)
    refine ⟨max N₁ N₂,?_⟩
    intro p N hN
    change ‖jmRotationError (a : AddCircle T) (f+g) N p‖ ≤ _
    rw [jmRotationError_add]
    have h₁' : ‖jmRotationError (a : AddCircle T) f N p‖ ≤ ε/2 :=
      h₁ p N ((le_max_left _ _).trans hN)
    have h₂' : ‖jmRotationError (a : AddCircle T) g N p‖ ≤ ε/2 :=
      h₂ p N ((le_max_right _ _).trans hN)
    exact (norm_add_le _ _).trans ((add_le_add h₁' h₂').trans_eq (by ring))
  | smul c f hf hF =>
    intro ε hε
    obtain ⟨N₀,h₀⟩ := hF (ε/(‖c‖+1)) (by positivity)
    refine ⟨N₀,?_⟩
    intro p N hN
    change ‖jmRotationError (a : AddCircle T) (c • f) N p‖ ≤ _
    rw [jmRotationError_smul,norm_mul]
    refine (mul_le_mul_of_nonneg_left (h₀ p N hN) (norm_nonneg _)).trans ?_
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith

/-- Uniform convergence of Cesàro averages to the normalized Haar mean
for every continuous complex observable and any irrational rotation. -/
theorem jm_uniform_rotation_average_complex (a : ℝ) (ha : Irrational (a/T))
    (f : C(AddCircle T, ℂ)) (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ p : AddCircle T, ∀ N ≥ N₀,
      ‖jmRotationAverage (a : AddCircle T) f N p -
        (∫ x, f x ∂AddCircle.haarAddCircle)‖ ≤ ε := by
  let S := Submodule.span ℂ (Set.range (fourier (T := T)))
  have hf : f ∈ closure (S : Set C(AddCircle T, ℂ)) := by
    change f ∈ S.topologicalClosure
    simp [S,span_fourier_closure_eq_top]
  obtain ⟨g,hg,hfg⟩ := Metric.mem_closure_iff.mp hf (ε/4) (by positivity)
  obtain ⟨N₀,hgN⟩ := jmUniformAverage_span a ha hg (ε/2) (by positivity)
  refine ⟨max 1 N₀,?_⟩
  intro p N hN
  have hNp : 0 < N := lt_of_lt_of_le Nat.zero_lt_one ((le_max_left _ _).trans hN)
  have he := hgN p N ((le_max_right _ _).trans hN)
  have hclose : ‖f-g‖ ≤ ε/4 := by simpa only [dist_eq_norm] using hfg.le
  change ‖jmRotationError (a : AddCircle T) f N p‖ ≤ _
  have hsum : f = (f-g)+g := by rw [sub_add_cancel]
  nth_rw 1 [hsum]
  rw [jmRotationError_add]
  apply (norm_add_le _ _).trans
  have herr : ‖jmRotationError (a : AddCircle T) (f-g) N p‖ ≤ ε/2 := by
    unfold jmRotationError
    refine (norm_sub_le _ _).trans ?_
    linarith [jmRotationAverage_norm_le (a : AddCircle T) (f-g) N hNp p,
      jm_haarMean_norm_le (f-g)]
  exact (add_le_add herr he).trans (by ring_nf; exact le_rfl)

omit [Fact (0 < T)] in
private theorem jm_rotation_iterate (a p : AddCircle T) (j : ℕ) :
    (fun x : AddCircle T => x+a)^[j] p = p+j • a := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply',ih,succ_nsmul,add_assoc]

/-- The scalar real-valued criterion in the compact phase splitting
bridge follows from continuity and irrationality; no averaging hypothesis
is left in that criterion. -/
theorem jm_uniform_rotation_average_real (a : ℝ) (ha : Irrational (a/T))
    (f : AddCircle T → ℝ) (hf : Continuous f) (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ p : AddCircle T, ∀ N ≥ N₀,
      |((∑ j ∈ range N, f ((fun x : AddCircle T => x+(a : AddCircle T))^[j] p)) / (N : ℝ)) -
        (∫ x, f x ∂AddCircle.haarAddCircle)| ≤ ε := by
  let g : C(AddCircle T, ℂ) := ⟨fun p => (f p : ℂ),Complex.continuous_ofReal.comp hf⟩
  obtain ⟨N₀,hN₀⟩ := jm_uniform_rotation_average_complex a ha g ε hε
  refine ⟨N₀,?_⟩
  intro p N hN
  have havg : jmRotationAverage (a : AddCircle T) g N p =
      Complex.ofReal ((∑ j ∈ range N, f (p+j • (a : AddCircle T))) / (N : ℝ)) := by
    unfold jmRotationAverage
    dsimp only [g,ContinuousMap.coe_mk]
    push_cast
    rfl
  have hg := hN₀ p N hN
  have hi : (∫ x, g x ∂AddCircle.haarAddCircle) =
      Complex.ofReal (∫ x, f x ∂AddCircle.haarAddCircle) := by
    exact integral_complex_ofReal (f := f) (μ := AddCircle.haarAddCircle)
  rw [havg,hi,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hg
  simpa only [jm_rotation_iterate] using hg

/-- The invariant-splitting bridge on the irrational phase circle, using
only the positive Haar mean of its continuous expansion observable. -/
def jmStepDichotomy_of_irrational_phase_split (a : ℝ) (ha : Irrational (a/T))
    (φ : AddCircle T) (A : AddCircle T → ℂ × ℂ → ℂ × ℂ)
    (hA : ∀ p (c : ℂ) z, A p (c • z) = c • A p z)
    (hdet : ∀ p x y, jmWedge (A p x) (A p y) = jmWedge x y)
    (P Q : AddCircle T → (ℂ × ℂ →L[ℂ] ℂ × ℂ))
    (hP : ∀ p, jmRankOneProjection (P p)) (hQ : ∀ p, jmRankOneProjection (Q p))
    (hPQ : ∀ p z, P p z + Q p z = z)
    (hPA : ∀ p z, P (p+(a : AddCircle T)) (A p z) = A p (P p z))
    (hQA : ∀ p z, Q (p+(a : AddCircle T)) (A p z) = A p (Q p z))
    (hPc : Continuous P) (hQc : Continuous Q)
    (f : AddCircle T → ℝ) (hfc : Continuous f)
    (hf : ∀ p u, ‖u‖ = 1 → Q p u = u → f p = Real.log ‖A p u‖)
    (hmean : 0 < ∫ x, f x ∂AddCircle.haarAddCircle) :
    JMStepDichotomy (fun n : ℤ => A (φ+n • (a : AddCircle T))) := by
  refine jmStepDichotomy_of_compact_phase_split (fun p => p+(a : AddCircle T))
    (fun n : ℤ => φ+n • (a : AddCircle T)) ?_ A hA hdet P Q hP hQ hPQ hPA hQA hPc hQc f hfc hf
    _ hmean (fun ε hε => jm_uniform_rotation_average_real a ha f hfc ε hε)
  intro m j
  rw [jm_rotation_iterate,add_zsmul,add_assoc,natCast_zsmul]

end ExtendedHarper
