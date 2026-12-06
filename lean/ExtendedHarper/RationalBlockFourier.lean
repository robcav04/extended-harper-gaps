import ExtendedHarper.RationalEastBounds
import Mathlib.LinearAlgebra.Vandermonde

/-! The finite Fourier matrix exchanges the shift and clock. With flux
reversed and wraps exchanged it swaps the axes without swapping the two
diagonal hopping strengths. -/

noncomputable section
namespace ExtendedHarper
open scoped Matrix

def blockFourierKernel (p : ℤ) (q : ℕ) (j k : ℤ) : ℂ :=
  Reflection.phase (-(2*(j : ℝ)*(k : ℝ)*Real.pi*rationalFlux p q))

theorem blockFourierKernel_comm (p : ℤ) (q : ℕ) (j k : ℤ) :
    blockFourierKernel p q j k = blockFourierKernel p q k j := by
  unfold blockFourierKernel
  congr 1
  ring

theorem blockFourierKernel_reduce (p : ℤ) (q : ℕ) (hq : 0 < q) (j k : ℤ) :
    blockFourierKernel p q ((blockIndex q hq j).val : ℤ) k = blockFourierKernel p q j k := by
  obtain ⟨a,ha⟩ := (blockIndex_eq_cast_iff q hq j (blockIndex q hq j)).mp rfl
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  conv_rhs => rw [ha]
  unfold blockFourierKernel rationalFlux
  have htwopi := Reflection.phase_int_twopi (-a*k*p)
  rw [show -(2*((((blockIndex q hq j).val : ℤ)+a*(q : ℤ) : ℤ) : ℝ)*(k : ℝ)*Real.pi*((p : ℝ)/(q : ℝ))) =
      -(2*(((blockIndex q hq j).val : ℤ) : ℝ)*(k : ℝ)*Real.pi*((p : ℝ)/(q : ℝ))) +
        ((-a*k*p : ℤ) : ℝ)*(2*Real.pi) by push_cast; field_simp; ring,
    Reflection.phase_add,htwopi,mul_one]

def rationalFourierMatrix (p : ℤ) (q : ℕ) : Matrix (Fin q) (Fin q) ℂ :=
  fun j k => blockFourierKernel p q (j.val : ℤ) (k.val : ℤ)

theorem rationalFourierMatrix_det_ne_zero (p : ℤ) (q : ℕ) (hq : 0 < q)
    (hpq : Int.gcd (q : ℤ) p = 1) : (rationalFourierMatrix p q).det ≠ 0 := by
  let ω := Reflection.phase (2*Real.pi*rationalFlux p q)
  have hω : IsPrimitiveRoot ω⁻¹ q := (rationalWrapRoot_primitive p q hq hpq).inv
  have hF : rationalFourierMatrix p q = Matrix.vandermonde (fun j : Fin q => ω⁻¹ ^ j.val) := by
    ext j k
    simp only [rationalFourierMatrix,blockFourierKernel,Matrix.vandermonde_apply,ω,
      Reflection.phase_inv,Reflection.phase_pow,Int.cast_natCast]
    congr 1
    ring
  rw [hF,Matrix.det_vandermonde_ne_zero_iff]
  intro j k h
  exact Fin.ext (hω.pow_inj j.isLt k.isLt h)

theorem rationalBlockHop_fourier_swap (p : ℤ) (q : ℕ) (hq : 0 < q) (θ φ : ℝ) (v : Site) :
    rationalBlockHop p q hq θ φ v * rationalFourierMatrix p q =
      rationalFourierMatrix p q * rationalBlockHop (-p) q hq φ θ v.swap := by
  ext j k
  let l := blockIndex q hq ((j.val : ℤ)+v.1)
  let m := blockIndex q hq ((k.val : ℤ)-v.2)
  rw [Matrix.mul_apply,Matrix.mul_apply,Finset.sum_eq_single_of_mem l (Finset.mem_univ l)]
  · rw [Finset.sum_eq_single_of_mem m (Finset.mem_univ m)]
    · unfold rationalBlockHop
      have hl : blockIndex q hq ((j.val : ℤ)+v.1) = l := rfl
      have hm : blockIndex q hq ((m.val : ℤ)+v.2) = k :=
        (blockIndex_shift_iff q hq m k v.2).mpr rfl
      simp only [Prod.fst_swap]
      rw [ite_eq_left hl,ite_eq_left hm]
      unfold rationalFourierMatrix
      have hl' : blockFourierKernel p q (l.val : ℤ) (k.val : ℤ) =
          blockFourierKernel p q ((j.val : ℤ)+v.1) (k.val : ℤ) :=
        blockFourierKernel_reduce p q hq _ _
      have hm' : blockFourierKernel p q (j.val : ℤ) (m.val : ℤ) =
          blockFourierKernel p q (j.val : ℤ) ((k.val : ℤ)-v.2) := by
        rw [blockFourierKernel_comm p q _ (m.val : ℤ), show (m.val : ℤ) =
            ((blockIndex q hq ((k.val : ℤ)-v.2)).val : ℤ) from rfl,
          blockFourierKernel_reduce,blockFourierKernel_comm]
      have hm'' : blockHopPhase (rationalFlux (-p) q) φ θ (m.val : ℤ) v.swap =
          blockHopPhase (rationalFlux (-p) q) φ θ ((k.val : ℤ)-v.2) v.swap :=
        blockHopPhase_site_reduce (-p) q hq _ _ _ _
      rw [hl',hm',hm'']
      unfold blockHopPhase blockFourierKernel rationalFlux
      rw [← Reflection.phase_add,← Reflection.phase_add]
      congr 1
      simp only [Prod.fst_swap,Prod.snd_swap]
      push_cast
      ring
    · intro b _ hb
      have hh : blockIndex q hq ((b.val : ℤ)+v.2) ≠ k := by
        exact fun he => (Ne.symm hb) ((blockIndex_shift_iff q hq b k v.2).mp he)
      simp only [rationalBlockHop,Prod.fst_swap,ite_eq_right hh,mul_zero]
  · intro b _ hb
    have hh : blockIndex q hq ((j.val : ℤ)+v.1) ≠ b := Ne.symm hb
    simp only [rationalBlockHop,ite_eq_right hh,zero_mul]

def swapAxialHops (t : Hoppings) : Hoppings :=
  ⟨t.north,t.east,t.southeast,t.northeast⟩

theorem rationalMagneticBlock_fourier_swap (p : ℤ) (q : ℕ) (hq : 0 < q)
    (θ φ : ℝ) (t : Hoppings) :
    rationalMagneticBlock p q hq θ φ t * rationalFourierMatrix p q =
      rationalFourierMatrix p q * rationalMagneticBlock (-p) q hq φ θ (swapAxialHops t) := by
  have he (r : ℝ) (v : Site) :
      rationalBlockPair p q hq θ φ r v * rationalFourierMatrix p q =
      rationalFourierMatrix p q * rationalBlockPair (-p) q hq φ θ r v.swap := by
    have hv : (-v).swap = -v.swap := rfl
    simp only [rationalBlockPair,Matrix.smul_mul,Matrix.mul_smul,Matrix.add_mul,Matrix.mul_add,
      rationalBlockHop_fourier_swap,hv]
  simp only [rationalMagneticBlock,swapAxialHops,Matrix.add_mul,Matrix.mul_add,he]
  have h₁ : ((1,0) : Site).swap = (0,1) := rfl
  have h₂ : ((0,1) : Site).swap = (1,0) := rfl
  have h₃ : ((1,-1) : Site).swap = -((1,-1) : Site) := rfl
  have h₄ : ((1,1) : Site).swap = (1,1) := rfl
  rw [h₁,h₂,h₃,h₄]
  have hneg (r : ℝ) :
      rationalBlockPair (-p) q hq φ θ r (-((1,-1) : Site)) =
      rationalBlockPair (-p) q hq φ θ r (1,-1) := by
    simp only [rationalBlockPair,neg_neg]
    rw [add_comm]
  rw [hneg]
  abel

theorem rationalCharacteristic_fourier_swap (p : ℤ) (q : ℕ) (hq : 0 < q)
    (hpq : Int.gcd (q : ℤ) p = 1) (θ φ : ℝ) (t : Hoppings) (z : ℂ) :
    rationalCharacteristic p q hq θ φ t z =
      rationalCharacteristic (-p) q hq φ θ (swapAxialHops t) z := by
  let F := rationalFourierMatrix p q
  have h :
      (z • (1 : Matrix (Fin q) (Fin q) ℂ)-rationalMagneticBlock p q hq θ φ t) * F =
      F * (z • (1 : Matrix (Fin q) (Fin q) ℂ)-rationalMagneticBlock (-p) q hq φ θ (swapAxialHops t)) := by
    unfold F
    simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,
      Matrix.mul_one,rationalMagneticBlock_fourier_swap]
  have he := congrArg Matrix.det h
  simp only [Matrix.det_mul] at he
  unfold rationalCharacteristic
  apply mul_right_cancel₀ (rationalFourierMatrix_det_ne_zero p q hq hpq)
  exact he.trans (mul_comm _ _)

theorem windingCoefficient_fourier_swap (p : ℤ) (q : ℕ) (hq : 0 < q)
    (hpq : Int.gcd (q : ℤ) p = 1) (t : Hoppings) (z : ℂ) (u v : ℤ)
    (hu : u ∈ windingRange q) (hv : v ∈ windingRange q) :
    windingCoefficient p q hq t z u v =
      windingCoefficient (-p) q hq (swapAxialHops t) z v u := by
  apply winding_two_variable_unique (windingRange q) _ _ _ u v hu hv
  intro θ φ
  have h := rationalCharacteristic_fourier_swap p q hq hpq θ φ t z
  rw [rationalCharacteristic_winding_range,rationalCharacteristic_winding_range] at h
  conv_rhs => rw [Finset.sum_comm]
  simpa only [add_comm ((_:ℝ)*φ)] using h

theorem windingCoefficient_north_bound (p : ℤ) (q : ℕ) (hq : 0 < q)
    (hpq : Int.gcd (q : ℤ) p = 1) {C D x y s : ℝ} (hC : 0 < C) (hD : |D| ≤ C)
    (hy : |y| ≤ C+D) (hs : s ∈ Set.Icc 0 1) (z : ℂ) :
    ‖windingCoefficient p q hq (restoringHops C D x y s) z 0 (q : ℤ)‖ ≤ 2*C^q := by
  rw [windingCoefficient_fourier_swap p q hq hpq _ z 0 (q : ℤ)
    (Finset.mem_Icc.mpr (by omega)) (Finset.mem_Icc.mpr (by omega))]
  exact windingCoefficient_east_bound (-p) q hq (by simpa using hpq) hC hD hy hs z

#print axioms rationalCharacteristic_fourier_swap
#print axioms windingCoefficient_north_bound

end ExtendedHarper
