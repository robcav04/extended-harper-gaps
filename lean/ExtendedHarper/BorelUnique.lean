import ExtendedHarper.BorelLimit

/-! The bounded Borel calculus does not depend on the chosen continuous approximations.
-/

noncomputable section
namespace ExtendedHarper
open Set Filter Topology MeasureTheory
open scoped ContinuousFunctionalCalculus ENNReal

/-- Independence of the continuous approximations: if two uniformly
bounded sequences both approximate the same bounded Borel function in
site L² and have strong limits, those limits agree as operators. -/
theorem borel_real_unique (α : ℝ) (t : Hoppings)
    (f : spectrum ℝ (hamiltonian α t) → ℝ) (hf : Measurable f)
    (g k : ℕ → C(spectrum ℝ (hamiltonian α t),ℝ))
    (B D : PlaneOperator) (M N P : ℝ)
    (hfb : ∀ x, |f x| ≤ M) (hgb : ∀ n x, |g n x| ≤ N) (hkb : ∀ n x, |k n x| ≤ P)
    (hga : Tendsto (fun n => ∫ x, (f x-g n x)^2 ∂siteMeasure (hamiltonian α t)
      (hamiltonian_selfAdjoint α t)) atTop (𝓝 0))
    (hka : Tendsto (fun n => ∫ x, (f x-k n x)^2 ∂siteMeasure (hamiltonian α t)
      (hamiltonian_selfAdjoint α t)) atTop (𝓝 0))
    (hgs : ∀ v : Plane, Tendsto (fun n => cfcHom (hamiltonian_selfAdjoint α t) (g n) v)
      atTop (𝓝 (B v)))
    (hks : ∀ v : Plane, Tendsto (fun n => cfcHom (hamiltonian_selfAdjoint α t) (k n) v)
      atTop (𝓝 (D v))) : B = D := by
  let H := hamiltonian α t
  let hH := hamiltonian_selfAdjoint α t
  have hs := ((hgs origin).sub (hks origin)).norm.pow 2
  have ht := (hga.const_mul 2).add (hka.const_mul 2)
  have hts : Tendsto (fun n => 2*(∫ x, (f x-g n x)^2 ∂siteMeasure H hH)+
      2*(∫ x, (f x-k n x)^2 ∂siteMeasure H hH)) atTop (𝓝 0) := by simpa using ht
  have hsq : ‖B origin-D origin‖^2 ≤ 0 := le_of_tendsto_of_tendsto' hs hts
    (fun n => borel_mixed_column_bound H hH f hf (g n) (k n)
      M N P hfb (hgb n) (hkb n))
  have hO : B origin = D origin :=
    sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))))
  have hpoint (p : Site) : B (siteVector p) = D (siteVector p) := by
    let W := magneticHop (-α) (-p)
    have hcomm (r : ℕ → C(spectrum ℝ H,ℝ)) (n : ℕ) :
        Commute (cfcHom hH (r n)) W :=
      IsSelfAdjoint.commute_cfcHom hH hH (hamiltonian_opposite_commute α t (-p)) (r n)
    have he (r : ℕ → C(spectrum ℝ H,ℝ)) (n : ℕ) :
        cfcHom hH (r n) (siteVector p) = W (cfcHom hH (r n) origin) := by
      rw [← opposite_hop_origin α p]
      exact congrArg (fun A : PlaneOperator => A origin) (hcomm r n).eq
    have hB : B (siteVector p) = W (B origin) :=
      tendsto_nhds_unique (hgs (siteVector p)) (by
        simpa only [he, Function.comp_def] using (W.continuous.tendsto _).comp (hgs origin))
    have hD : D (siteVector p) = W (D origin) :=
      tendsto_nhds_unique (hks (siteVector p)) (by
        simpa only [he, Function.comp_def] using (W.continuous.tendsto _).comp (hks origin))
    rw [hB,hD,hO]
  apply ContinuousLinearMap.ext
  intro v
  have hBase (p : Site) : B (lp.single 2 p (v p)) = D (lp.single 2 p (v p)) := by
    have hs : (lp.single 2 p (v p) : Plane) = (v p) • siteVector p := by
      rw [siteVector, ← lp.single_smul, smul_eq_mul, mul_one]
    rw [hs,map_smul,map_smul,hpoint]
  have h₁ := (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) v).map B B.continuous
  have h₂ := (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) v).map D D.continuous
  have hh : (⇑B ∘ fun p => lp.single 2 p (v p)) =
      (⇑D ∘ fun p => lp.single 2 p (v p)) := funext hBase
  exact h₁.unique (hh.symm ▸ h₂)

end ExtendedHarper

