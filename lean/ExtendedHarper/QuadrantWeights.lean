import ExtendedHarper.Operator

/-! Site weights and midpoint weights (the midpoint is stored doubled to
keep its coordinates integral). -/

noncomputable section
namespace ExtendedHarper
set_option maxHeartbeats 1200000

def quadrantWeight (p : Site) : ℝ :=
  if p = 0 then 0 else if p.1 = 0 ∨ p.2 = 0 then 1/2
  else if (0 < p.1 ↔ 0 < p.2) then 1 else 0

def midpointWeight (p v : Site) : ℝ := quadrantWeight (p+p+v)

theorem quadrantWeight_bounds (p : Site) : 0 ≤ quadrantWeight p ∧ quadrantWeight p ≤ 1 := by
  unfold quadrantWeight
  split_ifs <;> norm_num

theorem midpointWeight_reverse (p v : Site) : midpointWeight (p+v) (-v) = midpointWeight p v := by
  unfold midpointWeight
  congr 1
  abel

theorem quadrantWeight_swap (p : Site) : quadrantWeight p.swap = quadrantWeight p := by
  obtain ⟨a,b⟩ := p
  simp [quadrantWeight,or_comm,iff_comm,and_comm]

theorem midpointWeight_swap (p v : Site) : midpointWeight p.swap v.swap = midpointWeight p v := by
  unfold midpointWeight
  exact quadrantWeight_swap (p+p+v)

theorem midpointWeight_offAxes (p v : Site) (hp₁ : p.1 ≠ 0) (hp₂ : p.2 ≠ 0)
    (hv₁ : |v.1| ≤ 1) (hv₂ : |v.2| ≤ 1) : midpointWeight p v = quadrantWeight p := by
  obtain ⟨ha,hb⟩ := abs_le.mp hv₁
  obtain ⟨hc,hd⟩ := abs_le.mp hv₂
  have h₁ : (p+p+v).1 ≠ 0 := by simp only [Prod.fst_add]; omega
  have h₂ : (p+p+v).2 ≠ 0 := by simp only [Prod.snd_add]; omega
  have hs₁ : 0 < (p+p+v).1 ↔ 0 < p.1 := by simp only [Prod.fst_add]; omega
  have hs₂ : 0 < (p+p+v).2 ↔ 0 < p.2 := by simp only [Prod.snd_add]; omega
  have hp₀ : p ≠ 0 := fun h => hp₁ (by rw [h]; rfl)
  have hq₀ : p+p+v ≠ 0 := fun h => h₁ (by rw [h]; rfl)
  simp only [midpointWeight,quadrantWeight,hp₀,hq₀,if_false,h₁,h₂,hp₁,hp₂,or_self,hs₁,hs₂]

theorem midpointWeight_horizontal_axis (k : ℤ) (hk : k ≠ 0) (v : Site) (hv : |v.1| ≤ 1) :
    midpointWeight (k,0) v =
      if v.2 = 0 then 1/2 else if (0 < k ↔ 0 < v.2) then 1 else 0 := by
  obtain ⟨ha,hb⟩ := abs_le.mp hv
  unfold midpointWeight quadrantWeight
  have h₁ : (((k,0) : Site)+(k,0)+v).1 ≠ 0 := by simp only [Prod.fst_add]; omega
  have h₀ : (((k,0) : Site)+(k,0)+v) ≠ 0 := fun h => h₁ (by rw [h]; rfl)
  have hp : 0 < (((k,0) : Site)+(k,0)+v).1 ↔ 0 < k := by simp only [Prod.fst_add]; omega
  simp only [h₀,h₁,if_false,false_or,hp,Prod.snd_add,zero_add]

theorem midpointWeight_vertical_axis (k : ℤ) (hk : k ≠ 0) (v : Site) (hv : |v.2| ≤ 1) :
    midpointWeight (0,k) v =
      if v.1 = 0 then 1/2 else if (0 < k ↔ 0 < v.1) then 1 else 0 := by
  change midpointWeight ((k,0) : Site).swap v = _
  simpa only [Prod.swap_swap,Prod.snd_swap] using
    (midpointWeight_swap ((k,0) : Site) v.swap).trans (midpointWeight_horizontal_axis k hk v.swap hv)

theorem midpointWeight_atOrigin (v : Site) : midpointWeight 0 v = quadrantWeight v := by
  simp [midpointWeight]

#print axioms midpointWeight_offAxes
#print axioms midpointWeight_horizontal_axis
end ExtendedHarper
