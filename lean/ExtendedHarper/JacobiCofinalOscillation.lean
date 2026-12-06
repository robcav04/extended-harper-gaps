import ExtendedHarper.JacobiCountLimit

/-! Choose nonzero terminal lengths at the fixed energy. Isolated zero
nodes do not force a change of the energy in the gap-label argument. -/

noncomputable section
open Filter Set Topology
namespace ExtendedHarper

/-- If a Dirichlet node vanishes, advance one site. -/
def jacobiNonzeroTerminalLength (u : ℕ → ℝ) (N : ℕ) : ℕ :=
  if u N = 0 then N+1 else N

theorem jacobiNonzeroTerminalLength_atTop (u : ℕ → ℝ) :
    Tendsto (jacobiNonzeroTerminalLength u) atTop atTop := by
  apply tendsto_atTop_mono (f := id) _ tendsto_id
  intro N
  unfold jacobiNonzeroTerminalLength
  split <;> simp

theorem jacobiNonzeroTerminalLength_nonzero (u : ℕ → ℝ)
    (hu : ∀ N, u N = 0 → u (N+1) ≠ 0) (N : ℕ) :
    u (jacobiNonzeroTerminalLength u N) ≠ 0 := by
  unfold jacobiNonzeroTerminalLength
  split
  · exact hu N (by assumption)
  · assumption

private theorem above_sum_eq_card (N : ℕ) (f : Fin N → ℝ) (E : ℝ) :
    (∑ i : Fin N, if E < f i then (1 : ℝ) else 0) = ({i : Fin N | E < f i}.ncard : ℝ) := by
  rw [Set.ncard_eq_toFinset_card' ({i : Fin N | E < f i} : Set (Fin N))]
  simp only [Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,nsmul_eq_mul,mul_one]
  have h : ((Finset.univ : Finset (Fin N)).filter fun i => E < f i) =
      ({i : Fin N | E < f i} : Set (Fin N)).toFinset := by
    ext i
    simp
  rw [h]

private theorem above_empirical_card (α : ℝ) (t : Hoppings) (N : ℕ) (E : ℝ) (φ : AddCircle PhasePeriod) :
    rowEmpiricalAbove α t N E φ =
      ({i : Fin N | E < jacobiFiniteEigenvalues (eastwardFiniteBond α t φ)
          (eastwardFiniteSite α t φ) N i}.ncard : ℝ)/(N : ℝ) := by
  unfold rowEmpiricalAbove
  rw [← above_sum_eq_card]
  congr 1
  have h := congrArg (fun a : Multiset ℝ => (a.map (fun x => if E < x then (1 : ℝ) else 0)).sum)
    (eastwardCompressedEigenvalues_multiset α t N φ)
  simpa only [Multiset.map_map,Function.comp_def,Finset.sum] using h

/-- A bounded winding-count error on cofinal lengths determines the
finite-volume fraction of eigenvalues above the fixed energy there. -/
theorem rowEmpiricalAbove_tendsto_on_cofinal_lengths (α : ℝ) (t : Hoppings)
    (E : ℝ) (φ : AddCircle PhasePeriod) (L : ℕ → ℕ)
    (hL : Tendsto L atTop atTop) {B ρ : ℝ}
    (hb : ∀ N, |({i : Fin (L N) | E < jacobiFiniteEigenvalues
        (eastwardFiniteBond α t φ) (eastwardFiniteSite α t φ) (L N) i}.ncard : ℝ) -
        (L N : ℝ)*ρ| ≤ B) :
    Tendsto (fun N => rowEmpiricalAbove α t (L N) E φ) atTop (𝓝 ρ) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (g := fun N => B/(L N : ℝ)) (Eventually.of_forall fun _ => dist_nonneg) ?_ ?_
  · filter_upwards [hL.eventually (eventually_gt_atTop 0)] with N hN
    have hn : (0 : ℝ) < (L N : ℝ) := Nat.cast_pos.mpr hN
    rw [above_empirical_card,Real.dist_eq,div_sub' _,abs_div,abs_of_pos hn] <;> try exact hn.ne'
    exact div_le_div_of_nonneg_right (hb N) hn.le
  · simpa [div_eq_mul_inv] using
      ((tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hL)).const_mul B)

#print axioms rowEmpiricalAbove_tendsto_on_cofinal_lengths
end ExtendedHarper
