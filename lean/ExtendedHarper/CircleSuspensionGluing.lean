import ExtendedHarper.SchwartzmanCircle

/-! Extend the strip version of a suspension map across its seam,
so the lifted integer-time drift applies on the covering plane. -/

noncomputable section
open Filter Set Topology
namespace ExtendedHarper
set_option maxHeartbeats 1050000

def circleSuspensionExtend (α : ℝ) (F : ℝ × ℝ → AddCircle (1 : ℝ)) (z : ℝ × ℝ) :
    AddCircle (1 : ℝ) :=
  F (z.1+(⌊z.2⌋ : ℝ)*α,z.2-(⌊z.2⌋ : ℝ))

theorem circleSuspensionExtend_on_strip (α : ℝ) (F : ℝ × ℝ → AddCircle (1 : ℝ))
    (hseam : ∀ x, F (x,1) = F (x+α,0))
    (n : ℤ) (z : ℝ × ℝ) (hz : z.2 ∈ Icc (n : ℝ) ((n : ℝ)+1)) :
    circleSuspensionExtend α F z = F (z.1+(n : ℝ)*α,z.2-(n : ℝ)) := by
  by_cases h : z.2 < (n : ℝ)+1
  · rw [circleSuspensionExtend,Int.floor_eq_iff.mpr ⟨hz.1,h⟩]
  · have he : z.2 = (n : ℝ)+1 := le_antisymm hz.2 (le_of_not_gt h)
    unfold circleSuspensionExtend
    rw [he,Int.floor_add_one,Int.floor_intCast,Int.cast_add,Int.cast_one,sub_self,
      show (n : ℝ)+1-n = 1 by ring,hseam,
      show z.1+((n : ℝ)+1)*α = z.1+(n : ℝ)*α+α by ring]

theorem circleSuspensionExtend_continuous (α : ℝ) (F : ℝ × ℝ → AddCircle (1 : ℝ))
    (hF : ContinuousOn F (Set.univ ×ˢ Icc (0 : ℝ) 1))
    (hseam : ∀ x, F (x,1) = F (x+α,0)) :
    Continuous (circleSuspensionExtend α F) := by
  let S (n : ℤ) : Set (ℝ × ℝ) := Set.univ ×ˢ Icc (n : ℝ) ((n : ℝ)+1)
  have hc (n : ℤ) : ContinuousOn (circleSuspensionExtend α F) (S n) := by
    let G := fun z : ℝ × ℝ => (z.1+(n : ℝ)*α,z.2-(n : ℝ))
    have hg : Continuous G :=
      (continuous_fst.add continuous_const).prodMk (continuous_snd.sub continuous_const)
    have hm : MapsTo G (S n) (Set.univ ×ˢ Icc (0 : ℝ) 1) := by
      intro z hz
      exact ⟨mem_univ _,⟨sub_nonneg.mpr hz.2.1,by linarith [hz.2.2]⟩⟩
    exact (hF.comp hg.continuousOn hm).congr (fun z hz => circleSuspensionExtend_on_strip α F hseam n z hz.2)
  have hclosed (n : ℤ) : IsClosed (S n) := isClosed_univ.prod isClosed_Icc
  apply continuous_iff_continuousAt.mpr
  intro z
  let n := ⌊z.2⌋
  let V : Set (ℝ × ℝ) := Set.univ ×ˢ Ioo ((n : ℝ)-1) ((n : ℝ)+1)
  have hz : z ∈ V := ⟨mem_univ _,⟨by linarith [Int.floor_le z.2],Int.lt_floor_add_one z.2⟩⟩
  have hm : V ⊆ S (n-1) ∪ S n := by
    intro w hw
    by_cases hh : w.2 ≤ (n : ℝ)
    · left
      refine ⟨mem_univ _,?_⟩
      push_cast
      exact ⟨hw.2.1.le,by linarith⟩
    · right
      exact ⟨mem_univ _,⟨le_of_not_ge hh,hw.2.2.le⟩⟩
  have hu := (hc (n-1)).union_of_isClosed (hc n) (hclosed (n-1)) (hclosed n)
  exact (hu z (hm hz)).continuousAt
    (mem_of_superset ((isOpen_univ.prod isOpen_Ioo).mem_nhds hz) hm)

theorem circleSuspensionExtend_periodic (α : ℝ) (F : ℝ × ℝ → AddCircle (1 : ℝ))
    (hp : ∀ x t, F (x+1,t) = F (x,t)) (x t : ℝ) :
    circleSuspensionExtend α F (x+1,t) = circleSuspensionExtend α F (x,t) := by
  unfold circleSuspensionExtend
  rw [show (x+1)+(⌊t⌋ : ℝ)*α = (x+(⌊t⌋ : ℝ)*α)+1 by ring,hp]

theorem circleSuspensionExtend_flow (α : ℝ) (F : ℝ × ℝ → AddCircle (1 : ℝ))
    (x t : ℝ) :
    circleSuspensionExtend α F (x,t+1) = circleSuspensionExtend α F (x+α,t) := by
  change F (x+(⌊t+1⌋ : ℝ)*α,t+1-(⌊t+1⌋ : ℝ)) =
    F (x+α+(⌊t⌋ : ℝ)*α,t-(⌊t⌋ : ℝ))
  rw [Int.floor_add_one,Int.cast_add,Int.cast_one,
    show x+((⌊t⌋ : ℝ)+1)*α = x+α+(⌊t⌋ : ℝ)*α by ring,
    show t+1-((⌊t⌋ : ℝ)+1) = t-(⌊t⌋ : ℝ) by ring]

#print axioms circleSuspensionExtend_continuous
end ExtendedHarper
