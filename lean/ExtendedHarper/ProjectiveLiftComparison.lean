import ExtendedHarper.CircleSuspensionGluing
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecificLimits.Basic

/-! The bounded-error comparison (DFZ (3.10)): two normalized angle
lifts of projective trajectories either coincide modulo one throughout
or never meet modulo one. -/

noncomputable section
open Set Filter Topology
namespace ExtendedHarper
set_option maxHeartbeats 1250000

private theorem angleDiff_integer {x y : ℝ}
    (h : (x : AddCircle (1 : ℝ)) = (y : AddCircle (1 : ℝ))) :
    ∃ k : ℤ, x-y = (k : ℝ) := by
  have he : ((x-y : ℝ) : AddCircle (1 : ℝ)) = 0 := by rw [AddCircle.coe_sub,h,sub_self]
  obtain ⟨k,hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp he
  exact ⟨k,by simpa using hk.symm⟩

private theorem angle_coe_eq_of_diff_int {x y : ℝ} {k : ℤ} (h : x-y = (k : ℝ)) :
    (x : AddCircle (1 : ℝ)) = (y : AddCircle (1 : ℝ)) := by
  have he : ((x-y : ℝ) : AddCircle (1 : ℝ)) = 0 :=
    (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨k,by simpa using h.symm⟩
  exact sub_eq_zero.mp (by simpa only [AddCircle.coe_sub] using he)

/-- On the nonnegative half-line, the difference of angle increments
is bounded by one turn (one period of the projective circle). -/
theorem projectiveLift_increments_close {g f : ℝ → ℝ}
    (hg : ContinuousOn g (Ici 0)) (hf : ContinuousOn f (Ici 0))
    (h : (∀ t ≥ 0, (g t : AddCircle (1 : ℝ)) = (f t : AddCircle (1 : ℝ))) ∨
      (∀ t ≥ 0, (g t : AddCircle (1 : ℝ)) ≠ (f t : AddCircle (1 : ℝ)))) :
    ∀ t ≥ 0, |(g t-g 0)-(f t-f 0)| ≤ 1 := by
  let d := fun t => g t-f t
  have hd : ContinuousOn d (Ici 0) := hg.sub hf
  have hpre : IsPreconnected (Ici (0 : ℝ)) := isPreconnected_Ici
  have h0 : (0 : ℝ) ∈ Ici (0 : ℝ) := by simp
  have he (t : ℝ) : (g t-g 0)-(f t-f 0) = d t-d 0 := by unfold d; ring
  intro t ht
  rw [he]
  rcases h with ha|ha
  · obtain ⟨k,hk⟩ := angleDiff_integer (ha 0 le_rfl)
    obtain ⟨l,hl⟩ := angleDiff_integer (ha t ht)
    change d 0 = (k : ℝ) at hk
    change d t = (l : ℝ) at hl
    have hkl : k = l := by
      rcases lt_trichotomy k l with hs|hs|hs
      · exfalso
        have hkl₁ : (k : ℝ)+1 ≤ (l : ℝ) := by exact_mod_cast (show k+1 ≤ l by omega)
        obtain ⟨z,hz,hzval⟩ := hpre.intermediate_value h0 ht hd
          (show (k : ℝ)+1/2 ∈ Icc (d 0) (d t) from ⟨by linarith,by linarith⟩)
        obtain ⟨m,hm⟩ := angleDiff_integer (ha z hz)
        change d z = (m : ℝ) at hm
        have hm₀ : (k : ℝ) < (m : ℝ) := by linarith
        have hm₁ : (k : ℝ)+1 ≤ (m : ℝ) := by exact_mod_cast (show k+1 ≤ m by exact_mod_cast hm₀)
        linarith
      · exact hs
      · exfalso
        have hlk : (l : ℝ)+1 ≤ (k : ℝ) := by exact_mod_cast (show l+1 ≤ k by omega)
        obtain ⟨z,hz,hzval⟩ := hpre.intermediate_value ht h0 hd
          (show (l : ℝ)+1/2 ∈ Icc (d t) (d 0) from ⟨by linarith,by linarith⟩)
        obtain ⟨m,hm⟩ := angleDiff_integer (ha z hz)
        change d z = (m : ℝ) at hm
        have hm₀ : (l : ℝ) < (m : ℝ) := by linarith
        have hm₁ : (l : ℝ)+1 ≤ (m : ℝ) := by exact_mod_cast (show l+1 ≤ m by exact_mod_cast hm₀)
        linarith
    simp [hk,hl,hkl]
  · let k := ⌊d 0⌋
    have hk₀ : (k : ℝ) ≤ d 0 := Int.floor_le _
    have hk₁ : d 0 < (k : ℝ)+1 := Int.lt_floor_add_one _
    have ht₀ : (k : ℝ) < d t := by
      by_contra! hz
      obtain ⟨z,hz',hzval⟩ := hpre.intermediate_value ht h0 hd (show (k : ℝ) ∈ Icc (d t) (d 0) from ⟨hz,hk₀⟩)
      exact ha z hz' (angle_coe_eq_of_diff_int hzval)
    have ht₁ : d t < (k : ℝ)+1 := by
      by_contra! hz
      obtain ⟨z,hz',hzval⟩ := hpre.intermediate_value h0 ht hd
        (show (k : ℝ)+1 ∈ Icc (d 0) (d t) from ⟨hk₁.le,hz⟩)
      have hi : d z = ((k+1 : ℤ) : ℝ) := by simpa using hzval
      exact ha z hz' (angle_coe_eq_of_diff_int hi)
    rw [abs_le]
    constructor <;> linarith

#print axioms projectiveLift_increments_close
end ExtendedHarper
