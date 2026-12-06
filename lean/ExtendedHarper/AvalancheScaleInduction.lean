import ExtendedHarper.AvalancheIteration
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Numerical part of the scale induction: propagate the center
(2L_{2N}-L_N), compose intermediate steps, and track the summable drift. -/

noncomputable section
namespace ExtendedHarper
open Filter Topology
set_option maxHeartbeats 1100000

def avalancheScaleCenter (L : ℕ → ℝ) (n : ℕ) : ℝ :=
  2*L (n+n)-L n

def AvalancheScaleBridge (L : ℕ → ℝ) (n m : ℕ) (e : ℝ) : Prop :=
  |L m-avalancheScaleCenter L n| ≤ e ∧ |L (m+m)-avalancheScaleCenter L n| ≤ e

theorem AvalancheScaleBridge.center_le {L : ℕ → ℝ} {n m : ℕ} {e : ℝ}
    (h : AvalancheScaleBridge L n m e) :
    |avalancheScaleCenter L m-avalancheScaleCenter L n| ≤ 3*e := by
  have he : avalancheScaleCenter L m-avalancheScaleCenter L n =
      2*(L (m+m)-avalancheScaleCenter L n)-(L m-avalancheScaleCenter L n) := by
    unfold avalancheScaleCenter
    ring
  rw [he]
  have hp : |2*(L (m+m)-avalancheScaleCenter L n)| ≤ 2*e := by
    rw [abs_mul,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left h.2 (by norm_num)
  exact (abs_sub ..).trans ((add_le_add hp h.1).trans_eq (by ring))

theorem AvalancheScaleBridge.trans {L : ℕ → ℝ} {n m t : ℕ} {e f : ℝ}
    (h₁ : AvalancheScaleBridge L n m e) (h₂ : AvalancheScaleBridge L m t f) :
    AvalancheScaleBridge L n t (f+3*e) := by
  have h (u : ℕ) (hu : |L u-avalancheScaleCenter L m| ≤ f) :
      |L u-avalancheScaleCenter L n| ≤ f+3*e := by
    rw [show L u-avalancheScaleCenter L n =
      (L u-avalancheScaleCenter L m)+(avalancheScaleCenter L m-avalancheScaleCenter L n) by ring]
    exact (abs_add_le ..).trans (add_le_add hu h₁.center_le)
  exact ⟨h t h₂.1,h (t+t) h₂.2⟩

theorem AvalancheScaleBridge.flat {L : ℕ → ℝ} {n m : ℕ} {e : ℝ}
    (h : AvalancheScaleBridge L n m e) :
    |L (m+m)-L m| ≤ 2*e := by
  rw [show L (m+m)-L m =
    (L (m+m)-avalancheScaleCenter L n)-(L m-avalancheScaleCenter L n) by ring]
  exact (abs_sub ..).trans ((add_le_add h.2 h.1).trans_eq (by ring))

theorem AvalancheScaleBridge.guard {L : ℕ → ℝ} {n m : ℕ} {κ e : ℝ}
    (h : AvalancheScaleBridge L n m e) (he : 2*e ≤ 10*κ)
    (hn : 100*κ+e ≤ avalancheScaleCenter L n) :
    100*κ ≤ L m ∧ (9/10 : ℝ)*L m ≤ L (m+m) := by
  have hp := (abs_le.mp h.1).1
  have hf := (abs_le.mp h.flat).1
  constructor <;> linarith only [hp,hf,he,hn]

theorem avalanche_scale_center_drift {L : ℕ → ℝ} (N : ℕ → ℕ) (e : ℕ → ℝ)
    (h : ∀ i, AvalancheScaleBridge L (N i) (N (i+1)) (e i)) (j : ℕ) :
    |avalancheScaleCenter L (N j)-avalancheScaleCenter L (N 0)| ≤
      3*(∑ i ∈ Finset.range j, e i) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show avalancheScaleCenter L (N (j+1))-avalancheScaleCenter L (N 0) =
      (avalancheScaleCenter L (N (j+1))-avalancheScaleCenter L (N j))+
      (avalancheScaleCenter L (N j)-avalancheScaleCenter L (N 0)) by ring, Finset.sum_range_succ]
    exact (abs_add_le ..).trans ((add_le_add (h j).center_le ih).trans_eq (by ring))

theorem avalanche_scale_center_limit {L : ℕ → ℝ} {l C r : ℝ} (N : ℕ → ℕ)
    (hN : Tendsto N atTop atTop) (hl : Tendsto L atTop (𝓝 l))
    (hC : 0 ≤ C) (hr : 0 ≤ r) (hr₁ : r < 1)
    (h : ∀ i, AvalancheScaleBridge L (N i) (N (i+1)) (C*r^i)) :
    |l-avalancheScaleCenter L (N 0)| ≤ 3*C/(1-r) := by
  have hd : Tendsto (fun i => N i+N i) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_add_right ..) hN
  have hc : Tendsto (fun i => avalancheScaleCenter L (N i)) atTop (𝓝 l) := by
    simpa only [show 2*l-l = l by ring,avalancheScaleCenter,Function.comp_def] using
      (((hl.comp hd).const_mul 2).sub (hl.comp hN))
  have hlim := (hc.sub_const (avalancheScaleCenter L (N 0))).abs
  apply le_of_tendsto hlim
  filter_upwards with j
  refine (avalanche_scale_center_drift N _ h j).trans ?_
  simp only [← Finset.mul_sum, ← mul_assoc]
  have hg : (∑ i ∈ Finset.range j, r^i) ≤ 1/(1-r) := by
    rw [geom_sum_eq hr₁.ne,show (r^j-1)/(r-1) = (1-r^j)/(1-r) by
      rw [← neg_div_neg_eq]; ring]
    exact div_le_div_of_nonneg_right (sub_le_self _ (pow_nonneg hr _)) (sub_nonneg.mpr hr₁.le)
  have hh := mul_le_mul_of_nonneg_left hg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hC)
  rw [div_eq_mul_inv,one_mul] at hh
  exact hh

#print axioms avalanche_scale_center_limit
end ExtendedHarper
