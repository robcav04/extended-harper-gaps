import ExtendedHarper.RationalPlaneSpectrum
import ExtendedHarper.RationalPrintedLog
import ExtendedHarper.GapMaximum
import ExtendedHarper.FluxSiteContinuity
import Mathlib.GroupTheory.Perm.Fin
import ExtendedHarper.PeriodicOrbitThouless
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! The unit axial rational example of §5. Chambers' winding expression
uses the actual rational magnetic block, with both wrap angles free. -/

noncomputable section
namespace ExtendedHarper
open MeasureTheory Filter Set Topology
open scoped Matrix

def unitAxialSquare : Hoppings := ⟨1,1,0,0⟩

private theorem axial_blockSiteShift_one (q : ℕ) (hq : 0 < q) :
    blockSiteShift q hq 1 = finRotate q := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  ext j
  rw [finRotate_apply]
  have hj : ((blockSiteShift (n+1) hq 1 j).val : ℤ) = ((j.val : ℤ)+1) % ((n+1 : ℕ) : ℤ) :=
    blockIndex_val (n+1) hq _
  apply Int.ofNat_inj.mp
  rw [hj,Fin.val_add_one]
  split_ifs with h
  · subst j
    simp [Fin.val_last]
  · have hn := Fin.val_lt_last h
    rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast Nat.succ_lt_succ hn)]
    norm_num

private theorem axial_shift_sign_prod (q : ℕ) (hq : 0 < q) :
    Equiv.Perm.sign (blockSiteShift q hq 1) • ((-1 : ℂ)^q) = (-1 : ℂ) := by
  rw [axial_blockSiteShift_one,sign_finRotate,Units.smul_def]
  rw [zsmul_eq_mul,Units.val_pow_eq_pow_val,Int.cast_pow]
  norm_num
  rw [← pow_add]
  have he : q-1+q = 2*(q-1)+1 := by omega
  rw [he,pow_succ,pow_mul]
  norm_num

private theorem axial_winding_east (p : ℤ) (q : ℕ) (hq : 0 < q) (z : ℂ) :
    windingCoefficient p q hq unitAxialSquare z (q : ℤ) 0 = -1 := by
  have hφ (φ : ℝ) : (∑ v ∈ windingRange q, windingCoefficient p q hq unitAxialSquare z (q : ℤ) v *
      Reflection.phase ((v : ℝ)*φ)) = -1 := by
    have h := eastCircuit_eq_highest_east p q hq 0 0 1 1 1 φ z
    rw [show restoringHops 0 0 1 1 1 = unitAxialSquare by norm_num [restoringHops,unitAxialSquare]] at h
    simpa only [eastCircuitBond,one_mul,Complex.ofReal_one,Complex.ofReal_zero,
      zero_mul,mul_zero,add_zero,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
      axial_shift_sign_prod q hq] using h
  have h0 : (0 : ℤ) ∈ windingRange q := Finset.mem_Icc.mpr (by omega)
  have he := momentum_extract (windingRange q)
    (windingCoefficient p q hq unitAxialSquare z (q : ℤ)) 0 h0
  simp only [hφ, neg_zero,Int.cast_zero,zero_mul] at he
  let := freeMomentum_probability
  simpa [Reflection.phase, integral_const] using he.symm

private theorem axial_winding_north (p : ℤ) (q : ℕ) (hq : 0 < q)
    (hpq : Int.gcd (q : ℤ) p = 1) (z : ℂ) :
    windingCoefficient p q hq unitAxialSquare z 0 (q : ℤ) = -1 := by
  rw [windingCoefficient_fourier_swap p q hq hpq _ z 0 (q : ℤ)
    (Finset.mem_Icc.mpr (by omega)) (Finset.mem_Icc.mpr (by omega))]
  exact axial_winding_east (-p) q hq z

private theorem axial_whole_windings_sum {A : Type*} [AddCommMonoid A] (q : ℕ) (hq : 0 < q)
    (f : ℤ → A) :
    (∑ i ∈ wholeWindingPowers q, f i) = f (-(q : ℤ))+f 0+f (q : ℤ) := by
  have h₁ : -(q : ℤ) ∉ ({0,(q : ℤ)} : Finset ℤ) := by
    simp only [Finset.mem_insert,Finset.mem_singleton]
    omega
  have h₂ : (0 : ℤ) ∉ ({(q : ℤ)} : Finset ℤ) := by
    simp only [Finset.mem_singleton]
    omega
  rw [wholeWindingPowers,Finset.sum_insert h₁,Finset.sum_insert h₂,Finset.sum_singleton,add_assoc]

def axialChambersCentral (p : ℤ) (q : ℕ) (hq : 0 < q) (E : ℝ) : ℝ :=
  (rationalCharacteristic p q hq 0 0 unitAxialSquare (E : ℂ)).re + 4

/-- In the distributed-wrap convention, (X_U=e^{iqθ}), (X_V=e^{iqφ}).
The real Chambers function is independent of the two angles. -/
theorem unitAxialSquare_chambers (p : ℤ) (q : ℕ) (hq : 0 < q)
    (hpq : Int.gcd (q : ℤ) p = 1) (E θ φ : ℝ) :
    rationalCharacteristic p q hq θ φ unitAxialSquare (E : ℂ) =
      ((axialChambersCentral p q hq E - 2*(Real.cos ((q : ℝ)*θ) +
        Real.cos ((q : ℝ)*φ)) : ℝ) : ℂ) := by
  let w := windingCoefficient p q hq unitAxialSquare (E : ℂ)
  have he : w (q : ℤ) 0 = -1 := axial_winding_east p q hq _
  have hn : w 0 (q : ℤ) = -1 := axial_winding_north p q hq hpq _
  have hw : w (-(q : ℤ)) 0 = -1 := by
    rw [show w (-(q : ℤ)) 0 = windingCoefficient p q hq unitAxialSquare (E : ℂ) (-(q : ℤ)) 0 from rfl,
      windingCoefficient_reverse_real p q hq _ E _ _ (Finset.mem_Icc.mpr (by omega))
        (Finset.mem_Icc.mpr (by omega)),neg_neg,neg_zero]
    change star (w (q : ℤ) 0) = -1
    rw [he]; simp
  have hs : w 0 (-(q : ℤ)) = -1 := by
    rw [show w 0 (-(q : ℤ)) = windingCoefficient p q hq unitAxialSquare (E : ℂ) 0 (-(q : ℤ)) from rfl,
      windingCoefficient_reverse_real p q hq _ E _ _ (Finset.mem_Icc.mpr (by omega))
        (Finset.mem_Icc.mpr (by omega)),neg_neg,neg_zero]
    change star (w 0 (q : ℤ)) = -1
    rw [hn]; simp
  have h₁ : w (-(q : ℤ)) (-(q : ℤ)) = 0 := by
    apply norm_eq_zero.mp
    simpa [w,unitAxialSquare,windingDisplacement,zero_pow hq.ne'] using
      windingCoefficient_corner_norm p q hq unitAxialSquare (E : ℂ) (0,0) (by decide) (by decide)
  have h₂ : w (-(q : ℤ)) (q : ℤ) = 0 := by
    apply norm_eq_zero.mp
    simpa [w,unitAxialSquare,windingDisplacement,zero_pow hq.ne'] using
      windingCoefficient_corner_norm p q hq unitAxialSquare (E : ℂ) (0,2) (by decide) (by decide)
  have h₃ : w (q : ℤ) (-(q : ℤ)) = 0 := by
    apply norm_eq_zero.mp
    simpa [w,unitAxialSquare,windingDisplacement,zero_pow hq.ne'] using
      windingCoefficient_corner_norm p q hq unitAxialSquare (E : ℂ) (2,0) (by decide) (by decide)
  have h₄ : w (q : ℤ) (q : ℤ) = 0 := by
    apply norm_eq_zero.mp
    simpa [w,unitAxialSquare,windingDisplacement,zero_pow hq.ne'] using
      windingCoefficient_corner_norm p q hq unitAxialSquare (E : ℂ) (2,2) (by decide) (by decide)
  have hd (a b : ℝ) : rationalCharacteristic p q hq a b unitAxialSquare (E : ℂ) =
      w 0 0 - (2 : ℂ)*((Real.cos ((q : ℝ)*a) : ℂ) + (Real.cos ((q : ℝ)*b) : ℂ)) := by
    rw [rationalCharacteristic_whole_windings p q hq hpq]
    change (∑ u ∈ wholeWindingPowers q, ∑ v ∈ wholeWindingPowers q,
      w u v * Reflection.phase ((u : ℝ)*a+(v : ℝ)*b)) = _
    simp only [axial_whole_windings_sum q hq,he,hn,hw,hs,h₁,h₂,h₃,h₄,zero_mul,
      Int.cast_zero,Int.cast_natCast,Int.cast_neg,neg_mul,zero_add,add_zero]
    have hzero : Reflection.phase 0 = 1 := by simp [Reflection.phase]
    rw [hzero]
    have hcos (x : ℝ) : Reflection.phase x + Reflection.phase (-x) = (2 : ℂ) * (Real.cos x : ℂ) := by
      rw [← Reflection.phase_inv, Reflection.phase_add_inverse]
    linear_combination -(hcos ((q : ℝ)*a)) - (hcos ((q : ℝ)*b))
  have hre : ((axialChambersCentral p q hq E : ℝ) : ℂ) = w 0 0 := by
    have h0 := hd 0 0
    simp only [mul_zero,Real.cos_zero,Complex.ofReal_one] at h0
    have hi : (rationalCharacteristic p q hq 0 0 unitAxialSquare (E : ℂ)).im = 0 := by
      have hi := congrArg Complex.im (rationalCharacteristic_star_real p q hq 0 0 unitAxialSquare E)
      change (starRingEnd ℂ _).im = _ at hi
      simp only [Complex.conj_im] at hi
      linarith
    apply Complex.ext
    · have h := congrArg Complex.re h0
      dsimp [axialChambersCentral]
      norm_num [Complex.sub_re,Complex.mul_re,Complex.add_re,Complex.add_im] at h ⊢
      linarith
    · have h := congrArg Complex.im h0
      norm_num [Complex.sub_im,Complex.mul_im,Complex.add_re,Complex.add_im] at h ⊢
      linarith
  rw [hd]
  push_cast
  rw [hre]

#print axioms unitAxialSquare_chambers

theorem axialChambersCentral_differentiable (p : ℤ) (q : ℕ) (hq : 0 < q) :
    Differentiable ℝ (axialChambersCentral p q hq) := by
  let V := rationalMagneticBlock p q hq 0 0 unitAxialSquare
  have he (E : ℝ) : rationalCharacteristic p q hq 0 0 unitAxialSquare (E : ℂ) =
      V.charpoly.eval (E : ℂ) := by
    rw [Matrix.eval_charpoly]
    unfold rationalCharacteristic
    congr 1
    ext i j
    by_cases h : i = j <;> simp [Matrix.scalar_apply,h,V]
  unfold axialChambersCentral
  simp_rw [he]
  exact (Complex.differentiable_re.comp ((V.charpoly.differentiable.restrictScalars ℝ).comp
    Complex.differentiable_ofReal)).add_const 4

theorem unitAxialSquare_spectrum_iff_chambers (p : ℤ) (q : ℕ) (hq : 0 < q)
    (hpq : Int.gcd (q : ℤ) p = 1) (E : ℝ) :
    (E : ℂ) ∈ spectrum ℂ (hamiltonian (rationalFlux p q) unitAxialSquare) ↔
      axialChambersCentral p q hq E ∈ Icc (-4 : ℝ) 4 := by
  rw [rationalPlane_spectrum_iff p q hq]
  constructor
  · rintro ⟨θ,φ,hzero⟩
    rw [unitAxialSquare_chambers p q hq hpq] at hzero
    have he : axialChambersCentral p q hq E =
        2*(Real.cos ((q : ℝ)*θ)+Real.cos ((q : ℝ)*φ)) :=
      sub_eq_zero.mp (Complex.ofReal_eq_zero.mp hzero)
    rw [he]
    constructor <;> linarith only [Real.neg_one_le_cos ((q : ℝ)*θ),Real.neg_one_le_cos ((q : ℝ)*φ),
      Real.cos_le_one ((q : ℝ)*θ),Real.cos_le_one ((q : ℝ)*φ)]
  · intro h
    let a := axialChambersCentral p q hq E / 4
    have ha : Real.cos (Real.arccos a) = a :=
      Real.cos_arccos (by dsimp [a]; linarith [h.1]) (by dsimp [a]; linarith [h.2])
    have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    let θ := Real.arccos a / q
    refine ⟨θ,θ,?_⟩
    rw [unitAxialSquare_chambers p q hq hpq, show (q : ℝ)*θ = Real.arccos a by
      dsimp [θ]; field_simp,ha]
    simp [a]
    ring_nf

/-- Both endpoints map to the same edge of the Chambers target interval,
and the determinant has one sign throughout the gap for every wrap. -/
theorem unitAxialSquare_chambers_gap_side (p : ℤ) (q : ℕ) (hq : 0 < q)
    (hpq : Int.gcd (q : ℤ) p = 1) {l r : ℝ} (hlr : l < r)
    (hl : (l : ℂ) ∈ spectrum ℂ (hamiltonian (rationalFlux p q) unitAxialSquare))
    (hr : (r : ℂ) ∈ spectrum ℂ (hamiltonian (rationalFlux p q) unitAxialSquare))
    (hg : ∀ e ∈ Ioo l r, (e : ℂ) ∉ spectrum ℂ (hamiltonian (rationalFlux p q) unitAxialSquare)) :
    let P := axialChambersCentral p q hq
    (P l = 4 ∧ P r = 4 ∧ ∀ e ∈ Ioo l r, 4 < P e ∧
      ∀ θ φ, 0 < (rationalCharacteristic p q hq θ φ unitAxialSquare (e : ℂ)).re) ∨
    (P l = -4 ∧ P r = -4 ∧ ∀ e ∈ Ioo l r, P e < -4 ∧
      ∀ θ φ, (rationalCharacteristic p q hq θ φ unitAxialSquare (e : ℂ)).re < 0) := by
  let P := axialChambersCentral p q hq
  have hc : Continuous P := (axialChambersCentral_differentiable p q hq).continuous
  have hI (e : ℝ) (he : e ∈ Ioo l r) : P e < -4 ∨ 4 < P e := by
    have hh := hg e he
    rw [unitAxialSquare_spectrum_iff_chambers p q hq hpq] at hh
    simp only [mem_Icc,not_and_or,not_le] at hh
    exact hh
  have hNoMix (x y : ℝ) (hx : x ∈ Ioo l r) (hy : y ∈ Ioo l r) (hX : P x < -4)
      (hY : 4 < P y) : False := by
    have hconn := (isPreconnected_Ioo.image P hc.continuousOn).ordConnected (s := P '' Ioo l r)
    have h0 : 0 ∈ P '' Ioo l r :=
      hconn.out (mem_image_of_mem P hx) (mem_image_of_mem P hy) ⟨by linarith,by linarith⟩
    obtain ⟨e,he,hez⟩ := h0
    rcases hI e he with hh | hh <;> linarith only [hh,hez]
  let m := (l+r)/2
  have hm : m ∈ Ioo l r := ⟨by dsimp [m]; linarith,by dsimp [m]; linarith⟩
  have hL : P l ∈ Icc (-4 : ℝ) 4 := (unitAxialSquare_spectrum_iff_chambers p q hq hpq _).mp hl
  have hR : P r ∈ Icc (-4 : ℝ) 4 := (unitAxialSquare_spectrum_iff_chambers p q hq hpq _).mp hr
  have hAtEdge {s : Set ℝ} (hs : IsClosed s) (hall : ∀ e ∈ Ioo l r, P e ∈ s)
      (x : ℝ) (hx : x ∈ Icc l r) : P x ∈ s := by
    have hx' : x ∈ closure (Ioo l r) := by rwa [closure_Ioo hlr.ne]
    let : (𝓝[Ioo l r] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx'
    exact hs.mem_of_tendsto hc.continuousAt.continuousWithinAt
      (eventually_mem_nhdsWithin.mono hall)
  rcases hI m hm with hneg | hpos
  · right
    have hh (e : ℝ) (he : e ∈ Ioo l r) : P e < -4 :=
      (hI e he).resolve_right (hNoMix m e hm he hneg)
    have he := hAtEdge isClosed_Iic (fun e he => (hh e he).le)
    refine ⟨le_antisymm (he l ⟨le_rfl,hlr.le⟩) hL.1,le_antisymm (he r ⟨hlr.le,le_rfl⟩) hR.1,?_⟩
    intro e he'
    refine ⟨hh e he', fun θ φ => ?_⟩
    rw [unitAxialSquare_chambers p q hq hpq,Complex.ofReal_re]
    exact sub_neg.mpr (lt_of_lt_of_le (hh e he') (by
      linarith [Real.neg_one_le_cos ((q : ℝ)*θ),Real.neg_one_le_cos ((q : ℝ)*φ)]))
  · left
    have hh (e : ℝ) (he : e ∈ Ioo l r) : 4 < P e :=
      (hI e he).resolve_left (fun h => hNoMix e m he hm h hpos)
    have he := hAtEdge isClosed_Ici (fun e he => (hh e he).le)
    refine ⟨le_antisymm hL.2 (he l ⟨le_rfl,hlr.le⟩),le_antisymm hR.2 (he r ⟨hlr.le,le_rfl⟩),?_⟩
    intro e he'
    refine ⟨hh e he', fun θ φ => ?_⟩
    rw [unitAxialSquare_chambers p q hq hpq,Complex.ofReal_re]
    exact sub_pos.mpr (lt_of_le_of_lt (by
      linarith [Real.cos_le_one ((q : ℝ)*θ),Real.cos_le_one ((q : ℝ)*φ)]) (hh e he'))

theorem unitAxialSquare_chambers_gap_hasCritical (p : ℤ) (q : ℕ) (hq : 0 < q)
    (hpq : Int.gcd (q : ℤ) p = 1) {l r : ℝ} (hlr : l < r)
    (hl : (l : ℂ) ∈ spectrum ℂ (hamiltonian (rationalFlux p q) unitAxialSquare))
    (hr : (r : ℂ) ∈ spectrum ℂ (hamiltonian (rationalFlux p q) unitAxialSquare))
    (hg : ∀ e ∈ Ioo l r, (e : ℂ) ∉ spectrum ℂ (hamiltonian (rationalFlux p q) unitAxialSquare)) :
    ∃ E ∈ Ioo l r, deriv (axialChambersCentral p q hq) E = 0 := by
  have he := unitAxialSquare_chambers_gap_side p q hq hpq hlr hl hr hg
  dsimp only at he
  apply exists_deriv_eq_zero hlr (axialChambersCentral_differentiable p q hq).continuous.continuousOn
  rcases he with h | h <;> exact h.1.trans h.2.1.symm

#print axioms unitAxialSquare_chambers_gap_hasCritical

/-- The real wrap correction in the boundary-torus coordinates (the
first angle is already a period wrap, the second is a phase). -/
def axialChambersWrap (q : ℕ) (k : BlochTorus) : ℝ :=
  2*((fourier 1 k.1).re+(fourier (q : ℤ) k.2).re)

theorem continuous_axialChambersWrap (q : ℕ) : Continuous (axialChambersWrap q) := by
  exact continuous_const.mul ((Complex.continuous_re.comp ((fourier 1).continuous.comp continuous_fst)).add
    (Complex.continuous_re.comp ((fourier (q : ℤ)).continuous.comp continuous_snd)))

private theorem axialChambersWrap_repr (q : ℕ) (u v : ℝ) :
    axialChambersWrap q (⟨(u : AddCircle PhasePeriod),(v : AddCircle PhasePeriod)⟩) =
      2*(Real.cos u+Real.cos ((q : ℝ)*v)) := by
  unfold axialChambersWrap
  rw [phase_fourier_real,phase_fourier_real]
  simp [Reflection.phase,Complex.exp_re]

theorem axialChambersWrap_abs_le (q : ℕ) (k : BlochTorus) : |axialChambersWrap q k| ≤ 4 := by
  rcases k with ⟨u,v⟩
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk_surjective u
  obtain ⟨b,rfl⟩ := QuotientAddGroup.mk_surjective v
  rw [axialChambersWrap_repr,abs_le]
  constructor <;> linarith only [Real.neg_one_le_cos a,Real.neg_one_le_cos ((q : ℝ)*b),
    Real.cos_le_one a,Real.cos_le_one ((q : ℝ)*b)]

theorem unitAxialSquare_chambers_boundary (p : ℤ) (q : ℕ) (hq : 0 < q)
    (hpq : Int.gcd (q : ℤ) p = 1) (E : ℝ) (k : BlochTorus) :
    ((E : ℂ) • 1 - boundaryTorusBlock p q hq unitAxialSquare k.1 k.2).det =
      ((axialChambersCentral p q hq E - axialChambersWrap q k : ℝ) : ℂ) := by
  rcases k with ⟨u,v⟩
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk_surjective u
  obtain ⟨b,rfl⟩ := QuotientAddGroup.mk_surjective v
  have ha : (q : ℝ)*(a/q) = a := by
    have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    field_simp
  rw [axialChambersWrap_repr,boundaryTorusBlock_real,boundaryCircleBlock_real,← ha,
    rationalBoundaryBlock_residual_det,unitAxialSquare_chambers p q hq hpq,ha]

theorem unitAxialSquare_blochEigenvalue_mem_spectrum (p : ℤ) (q : ℕ) (hq : 0 < q)
    (j : Fin q) (k : BlochTorus) :
    (blochEigenvalue p q hq unitAxialSquare j k : ℂ) ∈
      spectrum ℂ (hamiltonian (rationalFlux p q) unitAxialSquare) := by
  let E := blochEigenvalue p q hq unitAxialSquare j k
  have hd : ((E : ℂ) • 1 - boundaryTorusBlock p q hq unitAxialSquare k.1 k.2).det = 0 := by
    rw [blochEigenvalue_det_product]
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp only [E,sub_self]
  rw [rationalPlane_spectrum_iff p q hq]
  rcases k with ⟨u,v⟩
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk_surjective u
  obtain ⟨b,rfl⟩ := QuotientAddGroup.mk_surjective v
  have ha : (q : ℝ)*(a/q) = a := by
    have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    field_simp
  rw [boundaryTorusBlock_real,boundaryCircleBlock_real,← ha,rationalBoundaryBlock_residual_det] at hd
  exact ⟨a/q,b,hd⟩

/-- The period-height scalar function of the Chambers central polynomial. -/
def axialChambersHeight (q : ℕ) (x : ℝ) : ℝ :=
  ∫ k, Real.log |x-axialChambersWrap q k| ∂blochHaar

/-- At a gap energy the vertical-cutoff log potential is the actual mean
log determinant, with no contribution from the unit bond normalization. -/
theorem unitAxialSquare_chambers_height_on_gap (p : ℤ) (q : ℕ) (hq : 0 < q)
    (hpq : Int.gcd (q : ℤ) p = 1) {l r E : ℝ}
    (hgap : ∀ u ∈ Ioo l r, (u : ℂ) ∉ spectrum ℂ
      (hamiltonian (rationalFlux p q) unitAxialSquare))
    (hE : E ∈ Ioo l r) :
    let H := hamiltonian (rationalFlux p q) unitAxialSquare
    (q : ℝ)*gapLogPotential H (hamiltonian_selfAdjoint (rationalFlux p q) unitAxialSquare) E =
      axialChambersHeight q (axialChambersCentral p q hq E) := by
  let H := hamiltonian (rationalFlux p q) unitAxialSquare
  let hH := hamiltonian_selfAdjoint (rationalFlux p q) unitAxialSquare
  let δ := min (E-l) (r-E)
  have hδ : 0 < δ := lt_min (sub_pos.mpr hE.1) (sub_pos.mpr hE.2)
  have hdist (e : ℝ) (he : e ∉ Ioo l r) : δ ≤ |E-e| := by
    by_cases h : e ≤ l
    · rw [abs_of_pos (by linarith [hE.1])]
      exact (min_le_left _ _).trans (by linarith)
    · have h' : r ≤ e := not_lt.mp (fun hh => he ⟨lt_of_not_ge h,hh⟩)
      rw [abs_of_neg (by linarith [hE.2])]
      exact (min_le_right _ _).trans (by linarith)
  let f (e : ℝ) := Real.log (max δ |E-e|)
  have hf : Continuous f := ((continuous_const (y := δ)).max
    ((continuous_const (y := E)).sub continuous_id).abs).log (fun e =>
      (hδ.trans_le (le_max_left _ _)).ne')
  have hsite : gapLogPotential H hH E = ∫ e, f e ∂siteEnergyMeasure H hH := by
    rw [siteEnergyMeasure,integral_map continuous_subtype_val.aemeasurable hf.aestronglyMeasurable,
      gapLogPotential]
    apply integral_congr_ae
    filter_upwards with e
    have he : (e : ℝ) ∉ Ioo l r := fun h =>
      real_not_mem_spectrum_of_complex (hgap e h) e.property
    simp only [f,max_eq_right (hdist e he)]
  change (q : ℝ)*gapLogPotential H hH E = _
  rw [hsite,siteEnergyMeasure_eq_blochEnergyMeasure p q hq,integral_blochEnergyMeasure p q hq _ _ hf,
    ← mul_assoc,mul_inv_cancel₀ (by exact_mod_cast hq.ne' : (q : ℝ) ≠ 0),one_mul,
    ← integral_finsetSum _ (fun j _ => integrable_blochEigenvalue_comp p q hq _ j f hf)]
  unfold axialChambersHeight
  apply integral_congr_ae
  filter_upwards with k
  have hdist' (j : Fin q) : δ ≤ |E - blochEigenvalue p q hq unitAxialSquare j k| :=
    hdist _ (fun hi => (hgap _ hi) (unitAxialSquare_blochEigenvalue_mem_spectrum p q hq j k))
  have hd := (unitAxialSquare_chambers_boundary p q hq hpq E k).symm
  rw [blochEigenvalue_det_product] at hd
  have hh := congrArg norm hd
  simp only [Complex.norm_real,Real.norm_eq_abs,norm_prod,← Complex.ofReal_sub] at hh
  rw [hh,Real.log_prod]
  · simp only [f,max_eq_right (hdist' _)]
  · intro j _
    exact (hδ.trans_le (hdist' j)).ne'

/-- Differentiate the scalar wrap mean by dividing by the determinant
argument. A uniform separation from the interval [-4,4] dominates the
derivative on a full neighborhood of the parameter. -/
theorem axialChambersHeight_hasDerivAt (q : ℕ) (x : ℝ) (hx : 4 < |x|) :
    HasDerivAt (axialChambersHeight q)
      (∫ k, (x-axialChambersWrap q k)⁻¹ ∂blochHaar) x := by
  let δ := (|x|-4)/2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hsep (k : BlochTorus) (u : ℝ) (hu : u ∈ Metric.ball x δ) :
      δ ≤ |u-axialChambersWrap q k| := by
    have hu' : |u-x| < δ := by simpa only [Metric.mem_ball,Real.dist_eq] using hu
    have htri₁ : |x| ≤ |u-x|+|u| := by
      simpa [show x-u+u=x by ring,abs_sub_comm x u] using abs_add_le (x-u) u
    have htri₂ : |u| ≤ |u-axialChambersWrap q k|+|axialChambersWrap q k| := by
      simpa using abs_add_le (u-axialChambersWrap q k) (axialChambersWrap q k)
    dsimp [δ] at *
    linarith only [hu',htri₁,htri₂,axialChambersWrap_abs_le q k]
  let f (u : ℝ) (k : BlochTorus) := Real.log |u-axialChambersWrap q k|
  let g (u : ℝ) (k : BlochTorus) := (u-axialChambersWrap q k)⁻¹
  have hW := continuous_axialChambersWrap q
  have hfm (u : ℝ) : AEStronglyMeasurable (f u) blochHaar :=
    (Real.measurable_log.comp ((continuous_const.sub hW).abs.measurable)).aestronglyMeasurable
  have hgm : AEStronglyMeasurable (g x) blochHaar :=
    ((continuous_const.sub hW).measurable.inv).aestronglyMeasurable
  have hnz (k : BlochTorus) (u : ℝ) (hu : u ∈ Metric.ball x δ) : u-axialChambersWrap q k ≠ 0 :=
    abs_pos.mp (hδ.trans_le (hsep k u hu))
  have hfi : Integrable (f x) blochHaar :=
    (((continuous_const.sub hW).abs.log (fun k => abs_ne_zero.mpr (hnz k x (Metric.mem_ball_self hδ)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  have hdom : ∀ᵐ k ∂blochHaar, ∀ u ∈ Metric.ball x δ, ‖g u k‖ ≤ δ⁻¹ :=
    Eventually.of_forall (fun k u hu => by
      dsimp [g]
      rw [abs_inv]
      exact inv_anti₀ hδ (hsep k u hu))
  have hdiff : ∀ᵐ k ∂blochHaar, ∀ u ∈ Metric.ball x δ, HasDerivAt (fun y => f y k) (g u k) u :=
    Eventually.of_forall (fun k u hu => by
      have h := (Real.hasDerivAt_log (hnz k u hu)).comp u
        ((hasDerivAt_id u).sub_const (axialChambersWrap q k))
      simpa only [f,g,Function.comp_def,id_eq,mul_one,Real.log_abs] using h)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds x hδ)
    (Eventually.of_forall hfm) hfi hgm hdom (integrable_const δ⁻¹) hdiff).2

private theorem axialChambersHeight_derivative_ne_zero (q : ℕ) (x : ℝ) (hx : 4 < |x|) :
    (∫ k, (x-axialChambersWrap q k)⁻¹ ∂blochHaar) ≠ 0 := by
  have hu (k : BlochTorus) := abs_le.mp (axialChambersWrap_abs_le q k)
  have hs : x < -4 ∨ 4 < x := by
    by_contra! h
    exact hx.not_ge (abs_le.mpr ⟨h.1,h.2⟩)
  let g (k : BlochTorus) := (x-axialChambersWrap q k)⁻¹
  have hg : Continuous g := (continuous_const.sub (continuous_axialChambersWrap q)).inv₀
    (fun k he => by
      change x-axialChambersWrap q k = 0 at he
      rcases hs with hs | hs <;> linarith only [he,hs,(hu k).1,(hu k).2])
  have hi : Integrable g blochHaar := hg.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hpos {f : BlochTorus → ℝ} (hif : Integrable f blochHaar) (hp : ∀ k, 0 < f k) :
      0 < ∫ k, f k ∂blochHaar := by
    rw [integral_pos_iff_support_of_nonneg (fun k => (hp k).le) hif]
    suffices Function.support f = univ by simp [this]
    ext k
    simp [Function.mem_support,(hp k).ne']
  change (∫ k, g k ∂blochHaar) ≠ 0
  rcases hs with hn | hp
  · have hh := hpos (f := fun k => -g k) hi.neg (fun k => neg_pos.mpr (inv_lt_zero'.mpr (by
      linarith only [hn,(hu k).1] : x-axialChambersWrap q k < 0)))
    rw [integral_neg] at hh
    exact (neg_pos.mp hh).ne
  · exact (hpos (f := g) hi (fun k => inv_pos.mpr (by linarith only [hp,(hu k).2] : 0 < x-axialChambersWrap q k))).ne'

theorem unitAxialSquare_chambers_gap_derivative (p : ℤ) (q : ℕ) (hq : 0 < q)
    (hpq : Int.gcd (q : ℤ) p = 1) {l r E : ℝ}
    (hg : ∀ e ∈ Ioo l r, (e : ℂ) ∉ spectrum ℂ (hamiltonian (rationalFlux p q) unitAxialSquare))
    (hE : E ∈ Ioo l r) :
    let H := hamiltonian (rationalFlux p q) unitAxialSquare
    let P := axialChambersCentral p q hq
    (q : ℝ)*planeRealGreen H E =
      (∫ k, (P E-axialChambersWrap q k)⁻¹ ∂blochHaar)*deriv P E := by
  let H := hamiltonian (rationalFlux p q) unitAxialSquare
  let hH := hamiltonian_selfAdjoint (rationalFlux p q) unitAxialSquare
  let P := axialChambersCentral p q hq
  have hPE : 4 < |P E| := by
    have hn := hg E hE
    rw [unitAxialSquare_spectrum_iff_chambers p q hq hpq] at hn
    exact lt_of_not_ge (fun h => hn (abs_le.mp h))
  have hm := (axialChambersHeight_hasDerivAt q (P E) hPE).comp E
    ((axialChambersCentral_differentiable p q hq E).hasDerivAt)
  have hmain := (gapLogPotential_hasDerivAt hH hg hE).const_mul (q : ℝ)
  refine hmain.unique (hm.congr_of_eventuallyEq ?_)
  filter_upwards [Ioo_mem_nhds hE.1 hE.2] with u hu
  exact unitAxialSquare_chambers_height_on_gap p q hq hpq hg hu

/-- The same critical point found by Rolle is the sole critical point
and strictly maximizes the period height over the open gap. -/
theorem unitAxialSquare_chambers_gap_unique_peak (p : ℤ) (q : ℕ) (hq : 0 < q)
    (hpq : Int.gcd (q : ℤ) p = 1) {l r : ℝ} (hlr : l < r)
    (hl : (l : ℂ) ∈ spectrum ℂ (hamiltonian (rationalFlux p q) unitAxialSquare))
    (hr : (r : ℂ) ∈ spectrum ℂ (hamiltonian (rationalFlux p q) unitAxialSquare))
    (hg : ∀ e ∈ Ioo l r, (e : ℂ) ∉ spectrum ℂ (hamiltonian (rationalFlux p q) unitAxialSquare)) :
    let P := axialChambersCentral p q hq
    ∃ E ∈ Ioo l r, deriv P E = 0 ∧
      ∀ u ∈ Ioo l r, u ≠ E → deriv P u ≠ 0 ∧
        axialChambersHeight q (P u) < axialChambersHeight q (P E) := by
  let H := hamiltonian (rationalFlux p q) unitAxialSquare
  let hH := hamiltonian_selfAdjoint (rationalFlux p q) unitAxialSquare
  let U := gapLogPotential H hH
  let P := axialChambersCentral p q hq
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hG (u : ℝ) (hu : u ∈ Ioo l r) : deriv P u = 0 ↔ planeRealGreen H u = 0 := by
    have he : (q : ℝ)*planeRealGreen H u =
        (∫ k, (P u-axialChambersWrap q k)⁻¹ ∂blochHaar)*deriv P u :=
      unitAxialSquare_chambers_gap_derivative p q hq hpq hg hu
    have hpu : 4 < |P u| := by
      have hh := hg u hu
      rw [unitAxialSquare_spectrum_iff_chambers p q hq hpq] at hh
      exact lt_of_not_ge (fun h => hh (abs_le.mp h))
    have hn := axialChambersHeight_derivative_ne_zero q (P u) hpu
    constructor <;> intro h
    · rw [h,mul_zero] at he
      exact (mul_eq_zero.mp he).resolve_left hq'.ne'
    · rw [h,mul_zero] at he
      exact (mul_eq_zero.mp he.symm).resolve_left hn
  obtain ⟨E,hE,hEd⟩ := unitAxialSquare_chambers_gap_hasCritical p q hq hpq hlr hl hr hg
  have hEG := (hG E hE).mp hEd
  refine ⟨E,hE,hEd,?_⟩
  intro u hu hne
  have hanti := planeRealGreen_strictAntiOn_gap hH hg
  have huniq : deriv P u ≠ 0 := fun hd => hne (hanti.injOn hu hE ((hG u hu).mp hd |>.trans hEG.symm))
  refine ⟨huniq,?_⟩
  rw [← unitAxialSquare_chambers_height_on_gap p q hq hpq hg hu,
    ← unitAxialSquare_chambers_height_on_gap p q hq hpq hg hE]
  apply mul_lt_mul_of_pos_left _ hq'
  change U u < U E
  have hconc : StrictConcaveOn ℝ (Ioo l r) U := gapLogPotential_strictConcaveOn hH hg
  have hderiv : HasDerivAt U 0 E := by
    rw [← hEG]
    exact gapLogPotential_hasDerivAt hH hg hE
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hp := hconc.lt_slope_of_hasDerivAt hu hE hlt hderiv
    rw [slope_def_field] at hp
    exact sub_pos.mp (by simpa using (lt_div_iff₀ (sub_pos.mpr hlt)).mp hp)
  · have hn := hconc.slope_lt_of_hasDerivAt hE hu hgt hderiv
    rw [slope_def_field] at hn
    exact sub_neg.mp (by simpa using (div_lt_iff₀ (sub_pos.mpr hgt)).mp hn)

#print axioms unitAxialSquare_chambers_height_on_gap
#print axioms unitAxialSquare_chambers_gap_derivative
#print axioms unitAxialSquare_chambers_gap_unique_peak

private theorem unitAxialSquare_bond_one (α : ℝ) (φ : AddCircle PhasePeriod) (j : ℤ) :
    eastwardBond α unitAxialSquare φ j = 1 := by
  unfold eastwardBond
  simp only [unitAxialSquare,Complex.ofReal_one,Complex.ofReal_zero,zero_mul,add_zero]

local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)
local notation "𝕋" => AddCircle PhasePeriod

/-- The actual horizontal slice is a degree-two Laurent polynomial
after clearing one negative power, with both extreme coefficients −1. -/
private theorem axialChambersWrap_laurent (q : ℕ) (x : ℝ) (ψ φ : 𝕋) :
    ((x-axialChambersWrap q (ψ,φ) : ℝ) : ℂ) =
      windingLaurent (-1) (((x-2*(fourier (q : ℤ) φ).re : ℝ) : ℂ))
        (-1) (fourier 1 ψ) := by
  let w : ℂ := fourier 1 ψ
  have hnorm : ‖w‖ = 1 := by
    change ‖fourier 1 ψ‖ = 1
    rw [fourier_one,Circle.norm_coe]
  have hconj : w⁻¹+w = ((2*w.re : ℝ) : ℂ) := by
    rw [Complex.inv_eq_conj hnorm]
    apply Complex.ext
    · simp; ring
    · simp
  unfold windingLaurent axialChambersWrap
  change ((x-2*(w.re+(fourier (q : ℤ) φ).re) : ℝ) : ℂ) =
    (-1)*w⁻¹ + (((x-2*(fourier (q : ℤ) φ).re : ℝ) : ℂ)) + (-1)*w
  push_cast
  push_cast at hconj
  linear_combination hconj

private theorem axialChambersWrap_log_laurent (q : ℕ) (x : ℝ) (ψ φ : 𝕋) :
    Real.log |x-axialChambersWrap q (ψ,φ)| =
      Real.log ‖windingLaurent (-1) (((x-2*(fourier (q : ℤ) φ).re : ℝ) : ℂ))
        (-1) (fourier 1 ψ)‖ := by
  rw [← axialChambersWrap_laurent q x ψ φ,Complex.norm_real,Real.norm_eq_abs]

/-- Both singular real energies and gaps have a finite, genuine
two-phase logarithmic integral. Slice Jensen gives a uniform lower
bound of zero, and the uniform upper pointwise bound controls the
integral of the absolute value. -/
theorem axialChambersHeight_integrable (q : ℕ) (x : ℝ) :
    Integrable (fun k => Real.log |x-axialChambersWrap q k|) blochHaar := by
  let F (k : BlochTorus) := Real.log |x-axialChambersWrap q k|
  have hF : AEStronglyMeasurable F blochHaar :=
    (Real.measurable_log.comp (continuous_const.sub (continuous_axialChambersWrap q)).abs.measurable).aestronglyMeasurable
  have hi (φ : 𝕋) : Integrable (fun ψ => F (ψ,φ)) μ₀ := by
    simp_rw [F,axialChambersWrap_log_laurent]
    exact windingLaurent_log_one_integrable _ _ _
  have hmid (φ : 𝕋) : 0 ≤ ∫ ψ, F (ψ,φ) ∂μ₀ := by
    simp_rw [F,axialChambersWrap_log_laurent]
    rw [fourier_one_integral_circleAverage (fun w => Real.log ‖windingLaurent (-1)
      (((x-2*(fourier (q : ℤ) φ).re : ℝ) : ℂ)) (-1) w‖)]
    simpa using windingLaurent_jensen_high (-1)
      (((x-2*(fourier (q : ℤ) φ).re : ℝ) : ℂ)) (-1) (by norm_num)
  let K := max 1 (|x|+4)
  let M := Real.log K
  have hK : 1 ≤ K := le_max_left _ _
  have hM : 0 ≤ M := Real.log_nonneg hK
  have hbound (k : BlochTorus) : F k ≤ M := by
    by_cases h : x-axialChambersWrap q k = 0
    · simpa [F,h] using hM
    · apply Real.log_le_log (abs_pos.mpr h)
      have htri : |x-axialChambersWrap q k| ≤ |x|+|axialChambersWrap q k| := by
        simpa [sub_eq_add_neg] using abs_add_le x (-axialChambersWrap q k)
      calc
        _ ≤ |x|+|axialChambersWrap q k| := htri
        _ ≤ |x|+4 := by linarith only [axialChambersWrap_abs_le q k]
        _ ≤ K := le_max_right _ _
  refine (integrable_prod_iff' hF).mpr ⟨Eventually.of_forall hi,?_⟩
  have hMeas : AEStronglyMeasurable (fun φ : 𝕋 => ∫ ψ, ‖F (ψ,φ)‖ ∂μ₀) μ₀ :=
    hF.norm.prod_swap.integral_prod_right'
  apply Integrable.of_bound hMeas (2*M)
  filter_upwards with φ
  rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  have hm : (∫ ψ, ‖F (ψ,φ)‖ ∂μ₀) ≤ ∫ ψ, 2*M-F (ψ,φ) ∂μ₀ := by
    apply integral_mono (hi φ).norm ((integrable_const (2*M)).sub (hi φ))
    intro ψ
    change ‖F (ψ,φ)‖ ≤ 2*M-F (ψ,φ)
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith only [hM,hbound (ψ,φ)]
  rw [integral_sub (integrable_const _) (hi φ)] at hm
  simp [integral_const,Measure.real] at hm
  simp only [Real.norm_eq_abs]
  linarith only [hm,hmid φ]

/-- The set of singular wraps at a fixed real energy is negligible,
although no gap hypothesis is made. -/
theorem axialChambersWrap_ae_ne (q : ℕ) (x : ℝ) :
    ∀ᵐ k ∂blochHaar, x-axialChambersWrap q k ≠ 0 := by
  let P (k : BlochTorus) : Prop := x-axialChambersWrap q k ≠ 0
  have hm : MeasurableSet {k | P k} :=
    (isOpen_ne_fun (continuous_const.sub (continuous_axialChambersWrap q)) continuous_const).measurableSet
  have hs : ∀ᵐ φ ∂μ₀, ∀ᵐ ψ ∂μ₀, P (ψ,φ) := by
    filter_upwards with φ
    have hh := windingLaurent_one_ae_ne_zero (-1)
      (((x-2*(fourier (q : ℤ) φ).re : ℝ) : ℂ)) (-1) (by norm_num)
    filter_upwards [hh] with ψ hψ
    change x-axialChambersWrap q (ψ,φ) ≠ 0
    intro he
    apply hψ
    rw [← axialChambersWrap_laurent q x ψ φ,he,Complex.ofReal_zero]
  exact (Measure.ae_prod_iff_ae_ae (μ := μ₀) (ν := μ₀) hm).mpr
    ((Measure.ae_ae_comm (μ := μ₀) (ν := μ₀) (p := fun ψ φ => P (ψ,φ)) hm).mpr hs)

/-- The axial period-height identity on the real axis, including bands
and band edges. The zero-log-bond Jensen term is absent because the
ordinary axial rows have unit bonds. -/
theorem unitAxialSquare_chambers_height_periodLyapunov_real (p : ℤ) (q : ℕ) (hq : 0 < q)
    (hpq : Int.gcd (q : ℤ) p = 1) (E : ℝ) :
    axialChambersHeight q (axialChambersCentral p q hq E) =
      ∫ φ, Real.log
        (spectralRadius ℂ (weightedJacobiPeriod (fun _ => 1)
          (eastwardSiteEnergy (rationalFlux p q) unitAxialSquare φ) (E : ℂ) q)).toReal ∂μ₀ := by
  let T (k : BlochTorus) :=
    Real.log ‖((E : ℂ) • 1-boundaryTorusBlock p q hq unitAxialSquare k.1 k.2).det‖
  have hT (k : BlochTorus) :
      T k = Real.log |axialChambersCentral p q hq E-axialChambersWrap q k| := by
    unfold T
    rw [unitAxialSquare_chambers_boundary p q hq hpq,Complex.norm_real,Real.norm_eq_abs]
  have hi : Integrable T blochHaar :=
    (axialChambersHeight_integrable q _).congr (Eventually.of_forall fun k => (hT k).symm)
  have hmean : axialChambersHeight q (axialChambersCentral p q hq E) = ∫ k, T k ∂blochHaar := by
    unfold axialChambersHeight
    simp_rw [hT]
  rw [hmean,integral_prod_symm T hi]
  apply integral_congr_ae
  filter_upwards with φ
  change (∫ ψ : 𝕋, Real.log ‖((E : ℂ) • 1-
    boundaryTorusBlock p q hq unitAxialSquare ψ φ).det‖ ∂μ₀) = _
  rw [periodicPhysicalBloch_logdet_circleAverage]
  simp_rw [unitAxialSquare_bond_one,norm_one]
  rw [periodicJacobi_logdet_mean q hq _ _ _ (fun _ => zero_lt_one) (fun _ => rfl)]
  simp

#print axioms axialChambersHeight_integrable
#print axioms axialChambersWrap_ae_ne
#print axioms unitAxialSquare_chambers_height_periodLyapunov_real

/-- The period-height is the phase-averaged period Lyapunov growth of the
ordinary axial rows. All bonds are one so the Jensen bond term vanishes. -/
theorem unitAxialSquare_chambers_height_periodLyapunov (p : ℤ) (q : ℕ) (hq : 0 < q)
    (hpq : Int.gcd (q : ℤ) p = 1) {l r E : ℝ}
    (hg : ∀ u ∈ Ioo l r, (u : ℂ) ∉ spectrum ℂ (hamiltonian (rationalFlux p q) unitAxialSquare))
    (hE : E ∈ Ioo l r) :
    axialChambersHeight q (axialChambersCentral p q hq E) =
      ∫ φ, Real.log
        (spectralRadius ℂ (weightedJacobiPeriod (fun _ => 1)
          (eastwardSiteEnergy (rationalFlux p q) unitAxialSquare φ) (E : ℂ) q)).toReal
        ∂(@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos) := by
  have _ := hg E hE
  exact unitAxialSquare_chambers_height_periodLyapunov_real p q hq hpq E

#print axioms unitAxialSquare_chambers_height_periodLyapunov

/-- The phase at which the axial magnetic ring has a single cut after
the diagonal shear. The horizontal angle is zero. -/
def axialCutAngle (p : ℤ) (q : ℕ) : ℝ :=
  -Real.pi-Real.pi*rationalFlux p q*((q : ℝ)-1)

def axialCutChirp (p : ℤ) (q : ℕ) (j : ℤ) : ℂ :=
  Reflection.phase (Real.pi*rationalFlux p q*(j : ℝ)*((j : ℝ)-(q : ℝ)))

private theorem axialCutChirp_periodic (p : ℤ) (q : ℕ) (hq : 0 < q) :
    Function.Periodic (axialCutChirp p q) (q : ℤ) := by
  intro j
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  unfold axialCutChirp
  rw [show Real.pi*rationalFlux p q*((j+(q : ℤ) : ℤ) : ℝ)*
          (((j+(q : ℤ) : ℤ) : ℝ)-(q : ℝ)) =
      Real.pi*rationalFlux p q*(j : ℝ)*((j : ℝ)-(q : ℝ)) + ((p*j : ℤ) : ℝ)*(2*Real.pi) by
      unfold rationalFlux
      push_cast
      field_simp
      ring]
  rw [Reflection.phase_add,Reflection.phase_int_twopi,mul_one]

private theorem axialCutChirp_reduce (p : ℤ) (q : ℕ) (hq : 0 < q) (j k : ℤ) :
    axialCutChirp p q (((blockIndex q hq j).val : ℤ)+k) = axialCutChirp p q (j+k) := by
  obtain ⟨a,ha⟩ := (blockIndex_eq_cast_iff q hq j (blockIndex q hq j)).mp rfl
  conv_rhs => rw [ha,show (((blockIndex q hq j).val : ℤ)+a*(q : ℤ))+k =
        (((blockIndex q hq j).val : ℤ)+k)+a • (q : ℤ) by simp [add_left_comm,add_comm]]
  exact ((axialCutChirp_periodic p q hq).zsmul a _).symm

private theorem axialCutAngle_full_wrap (p : ℤ) (q : ℕ) (hq : 0 < q)
    (hpq : Int.gcd (q : ℤ) p = 1) :
    Real.cos ((q : ℝ)*axialCutAngle p q) = -1 := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have he : (q : ℝ)*axialCutAngle p q = ((-(q : ℤ)-p*((q : ℤ)-1) : ℤ) : ℝ)*Real.pi := by
    unfold axialCutAngle rationalFlux
    push_cast
    field_simp
  have hodd : Odd (-(q : ℤ)-p*((q : ℤ)-1)) := by
    have heo : ¬ (Even (q : ℤ) ∧ Even p) := by
      rintro ⟨ha,hb⟩
      have ha' : ((2 : ℕ) : ℤ) ∣ (q : ℤ) := by rwa [even_iff_two_dvd] at ha
      have hb' : ((2 : ℕ) : ℤ) ∣ p := by rwa [even_iff_two_dvd] at hb
      have hn := Int.dvd_gcd ha' hb'
      rw [hpq] at hn
      omega
    by_cases hqEven : Even (q : ℤ)
    · have hpOdd : Odd p := by
        rw [Int.odd_iff]
        by_contra hh
        have hb : Even p := Int.even_iff.mpr (by omega)
        exact heo ⟨hqEven,hb⟩
      have hb : Odd ((q : ℤ)-1) := hqEven.sub_odd odd_one
      exact hqEven.neg.sub_odd (hpOdd.mul hb)
    · have hqOdd : Odd (q : ℤ) := by rw [Int.odd_iff]; rw [Int.even_iff] at hqEven; omega
      have hb : Even ((q : ℤ)-1) := hqOdd.sub_odd odd_one
      exact hqOdd.neg.sub_even (hb.mul_left p)
  rw [he,Real.cos_int_mul_pi,hodd.neg_one_zpow]

private theorem axialCutChirp_step (p : ℤ) (q : ℕ) (j : ℤ) :
    axialCutChirp p q (j+1) = -Reflection.phase
      (axialCutAngle p q+2*Real.pi*rationalFlux p q*(j : ℝ))*axialCutChirp p q j := by
  have hπ : Reflection.phase Real.pi = -1 := by
    apply Complex.ext <;> simp [Reflection.phase]
  unfold axialCutChirp
  rw [show Real.pi*rationalFlux p q*((j+1 : ℤ) : ℝ)*(((j+1 : ℤ) : ℝ)-(q : ℝ)) =
      Real.pi+(axialCutAngle p q+2*Real.pi*rationalFlux p q*(j : ℝ)) +
        Real.pi*rationalFlux p q*(j : ℝ)*((j : ℝ)-(q : ℝ)) by
      unfold axialCutAngle
      push_cast
      ring,Reflection.phase_add,Reflection.phase_add,hπ,neg_one_mul]

private def axialCutBasis (p : ℤ) (q : ℕ) : Matrix (Fin q) (Fin q) ℂ :=
  fun j k => axialCutChirp p q ((j.val : ℤ)+(k.val : ℤ))

private theorem axialCutBasis_det_ne_zero (p : ℤ) (q : ℕ) (hq : 0 < q)
    (hpq : Int.gcd (q : ℤ) p = 1) :
    (axialCutBasis p q).det ≠ 0 := by
  let D := Matrix.diagonal (fun j : Fin q => axialCutChirp p q (j.val : ℤ))
  have he : axialCutBasis p q = D * rationalFourierMatrix (-p) q * D := by
    ext j k
    unfold D
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
    unfold rationalFourierMatrix blockFourierKernel axialCutBasis axialCutChirp rationalFlux
    rw [← Reflection.phase_add,← Reflection.phase_add]
    congr 1
    push_cast
    ring
  have hD : D.det ≠ 0 := by
    unfold D
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr (fun j _ => Complex.exp_ne_zero _)
  rw [he,Matrix.det_mul,Matrix.det_mul]
  exact mul_ne_zero (mul_ne_zero hD
    (rationalFourierMatrix_det_ne_zero (-p) q hq (by simpa using hpq))) hD

/-- The two nearest-neighbor entries in the sheared cyclic gauge. The
forward bond in column zero vanishes exactly, so the cycle is a cut path
(in the vertex order 1, ..., q−1, 0). -/
def axialCutPath (p : ℤ) (q : ℕ) (hq : 0 < q) : Matrix (Fin q) (Fin q) ℂ :=
  fun j k =>
    (if j = blockIndex q hq ((k.val : ℤ)+1) then
      1-Reflection.phase (-(2*Real.pi*rationalFlux p q*(k.val : ℝ))) else 0) +
    (if j = blockIndex q hq ((k.val : ℤ)-1) then
      1-Reflection.phase (2*Real.pi*rationalFlux p q*((k.val : ℝ)-1)) else 0)

private theorem axialCutBasis_mul_cutPath (p : ℤ) (q : ℕ) (hq : 0 < q) (j k : Fin q) :
    let β := 2*Real.pi*rationalFlux p q
    let n := (j.val : ℤ)+(k.val : ℤ)
    (axialCutBasis p q * axialCutPath p q hq) j k =
      axialCutChirp p q (n+1)*(1-Reflection.phase (- (β*(k.val : ℝ)))) +
      axialCutChirp p q (n-1)*(1-Reflection.phase (β*((k.val : ℝ)-1))) := by
  dsimp only
  rw [Matrix.mul_apply]
  simp only [axialCutPath, mul_add,Finset.sum_add_distrib, mul_ite, mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true, axialCutBasis]
  rw [add_comm (j.val : ℤ),axialCutChirp_reduce,add_comm (j.val : ℤ),axialCutChirp_reduce]
  rw [show (k.val : ℤ)+1+(j.val : ℤ) = (j.val : ℤ)+(k.val : ℤ)+1 by ring,
    show (k.val : ℤ)-1+(j.val : ℤ) = (j.val : ℤ)+(k.val : ℤ)-1 by ring]

private theorem axialBlockHop_mul_basis (p : ℤ) (q : ℕ) (hq : 0 < q) (v : Site) (j k : Fin q) :
    (rationalBlockHop p q hq 0 (axialCutAngle p q) v * axialCutBasis p q) j k =
      blockHopPhase (rationalFlux p q) 0 (axialCutAngle p q) (j.val : ℤ) v *
        axialCutChirp p q ((j.val : ℤ)+v.1+(k.val : ℤ)) := by
  change ((rationalBlockHop p q hq 0 (axialCutAngle p q) v).mulVec (fun l => axialCutBasis p q l k)) j = _
  rw [rationalBlockHop_apply]
  unfold axialCutBasis
  rw [axialCutChirp_reduce]

private theorem unitAxialSquare_intertwines_cutPath (p : ℤ) (q : ℕ) (hq : 0 < q) :
    rationalMagneticBlock p q hq 0 (axialCutAngle p q) unitAxialSquare * axialCutBasis p q =
      axialCutBasis p q * axialCutPath p q hq := by
  ext j k
  rw [axialCutBasis_mul_cutPath]
  simp only [rationalMagneticBlock,unitAxialSquare,rationalBlockPair,Complex.ofReal_one,Complex.ofReal_zero,
    one_smul,zero_smul,add_zero,Matrix.add_mul,Matrix.add_apply,axialBlockHop_mul_basis]
  let β := 2*Real.pi*rationalFlux p q
  let Φ := axialCutAngle p q
  let n := (j.val : ℤ)+(k.val : ℤ)
  have hE : blockHopPhase (rationalFlux p q) 0 Φ (j.val : ℤ) (1,0) = 1 := by
    norm_num [blockHopPhase,Reflection.phase]
  have hE' : blockHopPhase (rationalFlux p q) 0 Φ (j.val : ℤ) (-(1,0)) = 1 := by
    norm_num [blockHopPhase,Reflection.phase]
  have hV : blockHopPhase (rationalFlux p q) 0 Φ (j.val : ℤ) (0,1) =
      Reflection.phase (Φ+β*(j.val : ℝ)) := by
    unfold blockHopPhase
    norm_num
    congr 1
    dsimp [β]
    ring
  have hV' : blockHopPhase (rationalFlux p q) 0 Φ (j.val : ℤ) (-(0,1)) =
      Reflection.phase (-(Φ+β*(j.val : ℝ))) := by
    unfold blockHopPhase
    norm_num
    congr 1
    dsimp [β]
    ring
  rw [hE,hE',hV,hV',one_mul,one_mul]
  change axialCutChirp p q ((j.val : ℤ)+1+(k.val : ℤ))+
      axialCutChirp p q ((j.val : ℤ)+(-1)+(k.val : ℤ))+
      (Reflection.phase (Φ+β*(j.val : ℝ))*axialCutChirp p q n +
      Reflection.phase (-(Φ+β*(j.val : ℝ)))*axialCutChirp p q n) =
      axialCutChirp p q (n+1)*(1-Reflection.phase (-(β*(k.val : ℝ)))) +
      axialCutChirp p q (n-1)*(1-Reflection.phase (β*((k.val : ℝ)-1)))
  rw [show (j.val : ℤ)+1+(k.val : ℤ) = n+1 by dsimp [n]; ring,
    show (j.val : ℤ)+(-1)+(k.val : ℤ) = n-1 by dsimp [n]; ring]
  have he₁ : Reflection.phase (Φ+β*(j.val : ℝ))*axialCutChirp p q n =
      -Reflection.phase (-(β*(k.val : ℝ)))*axialCutChirp p q (n+1) := by
    rw [axialCutChirp_step,← mul_assoc,neg_mul_neg,← Reflection.phase_add]
    congr 2
    dsimp [n,Φ,β]
    push_cast
    ring
  have he₂ : Reflection.phase (-(Φ+β*(j.val : ℝ)))*axialCutChirp p q n =
      -Reflection.phase (β*((k.val : ℝ)-1))*axialCutChirp p q (n-1) := by
    nth_rw 1 [show n = (n-1)+1 by ring]
    rw [axialCutChirp_step,← mul_assoc,mul_neg,← Reflection.phase_add]
    congr 2
    dsimp [n,Φ,β]
    push_cast
    ring
  rw [he₁,he₂]
  ring

/-- In the sheared cut gauge, Chambers' central polynomial is the
characteristic determinant of exactly the open path. -/
theorem unitAxialSquare_chambers_eq_cutPath_det (p : ℤ) (q : ℕ) (hq : 0 < q)
    (hpq : Int.gcd (q : ℤ) p = 1) (E : ℝ) :
    (axialChambersCentral p q hq E : ℂ) =
      ((E : ℂ) • 1-axialCutPath p q hq).det := by
  let F := axialCutBasis p q
  let M := rationalMagneticBlock p q hq 0 (axialCutAngle p q) unitAxialSquare
  let K := axialCutPath p q hq
  have he : ((E : ℂ) • 1-M)*F = F*((E : ℂ) • 1-K) := by
    simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.one_mul,Matrix.mul_one,M,F,K,unitAxialSquare_intertwines_cutPath]
  have hd := congrArg Matrix.det he
  simp only [Matrix.det_mul] at hd
  have hd' : rationalCharacteristic p q hq 0 (axialCutAngle p q) unitAxialSquare (E : ℂ) =
      ((E : ℂ) • 1-K).det := by
    apply mul_right_cancel₀ (axialCutBasis_det_ne_zero p q hq hpq)
    exact hd.trans (mul_comm _ _)
  rw [unitAxialSquare_chambers p q hq hpq,axialCutAngle_full_wrap p q hq hpq] at hd'
  simpa using hd'

#print axioms unitAxialSquare_chambers_eq_cutPath_det

/-- Relabel the vertices so that the missing bond is between the last
and the first vertex. This makes the transformed matrix tridiagonal. -/
def axialCutPathLineOrder (p : ℤ) (q : ℕ) (hq : 0 < q) : Matrix (Fin q) (Fin q) ℂ :=
  (axialCutPath p q hq).submatrix (blockSiteShift q hq 1) (blockSiteShift q hq 1)

theorem axialCutPathLineOrder_zero_of_not_adjacent (p : ℤ) (q : ℕ) (hq : 0 < q)
    (j k : Fin q) (h₁ : j.val ≠ k.val+1) (h₂ : k.val ≠ j.val+1) :
    axialCutPathLineOrder p q hq j k = 0 := by
  let S := blockSiteShift q hq 1
  let β := 2*Real.pi*rationalFlux p q
  have hShift (d : ℤ) :
      blockIndex q hq (((S k).val : ℤ)+d) = S (blockIndex q hq ((k.val : ℤ)+d)) := by
    unfold S blockSiteShift
    dsimp only [Equiv.coe_fn_mk]
    rw [blockIndex_add_compatible,blockIndex_add_compatible]
    congr 1
    ring
  have hj : (j.val : ℤ) < (q : ℤ) := by exact_mod_cast j.isLt
  have hk : (k.val : ℤ) < (q : ℤ) := by exact_mod_cast k.isLt
  have hj₀ : 0 ≤ (j.val : ℤ) := by positivity
  have hk₀ : 0 ≤ (k.val : ℤ) := by positivity
  have hF :
      (if S j = blockIndex q hq (((S k).val : ℤ)+1) then
        1-Reflection.phase (-(β*((S k).val : ℝ))) else 0) = 0 := by
    split_ifs with h <;> try rfl
    have he : j = blockIndex q hq ((k.val : ℤ)+1) := S.injective (h.trans (hShift 1))
    have hmax : (k.val : ℤ)+1 = (q : ℤ) := by
      by_contra hh
      have hh' : (k.val : ℤ)+1 < (q : ℤ) := by omega
      have hv := congrArg (fun x : Fin q => (x.val : ℤ)) he
      simp only [blockIndex_val, Int.emod_eq_of_lt (by positivity) hh'] at hv
      exact h₁ (by exact_mod_cast hv)
    have hSk : (S k).val = 0 := by
      have hSk : ((S k).val : ℤ) = ((k.val : ℤ)+1) % (q : ℤ) := blockIndex_val q hq _
      rw [hmax,Int.emod_self] at hSk
      exact_mod_cast hSk
    simp [hSk, Reflection.phase]
  have hB :
      (if S j = blockIndex q hq (((S k).val : ℤ)-1) then
        1-Reflection.phase (β*(((S k).val : ℝ)-1)) else 0) = 0 := by
    split_ifs with h <;> try rfl
    have he : j = blockIndex q hq ((k.val : ℤ)-1) := by
      apply S.injective
      exact h.trans (by simpa only [sub_eq_add_neg] using hShift (-1))
    have hk0 : k.val = 0 := by
      by_contra hh
      have hh' : (0 : ℤ) ≤ (k.val : ℤ)-1 := by omega
      have hv := congrArg (fun x : Fin q => (x.val : ℤ)) he
      simp only [blockIndex_val, Int.emod_eq_of_lt hh' (by omega : (k.val : ℤ)-1 < q)] at hv
      exact h₂ (by omega)
    have hSk : ((S k).val : ℤ) = (1 : ℤ) % (q : ℤ) := by
      have hSk : ((S k).val : ℤ) = ((k.val : ℤ)+1) % (q : ℤ) := blockIndex_val q hq _
      simpa only [hk0,Int.cast_ofNat_Int,zero_add] using hSk
    by_cases hq1 : q = 1
    · subst q
      have hz : (S k).val = 0 := by omega
      simp only [hz,Nat.cast_zero,zero_sub,mul_neg,mul_one]
      have he : -β = ((-p : ℤ) : ℝ)*(2*Real.pi) := by
        simp [β,rationalFlux]
        ring
      rw [he,Reflection.phase_int_twopi,sub_self]
    · have hq1' : (1 : ℤ) < (q : ℤ) := by omega
      rw [Int.emod_eq_of_lt (by decide) hq1'] at hSk
      have hh : (S k).val = 1 := by exact_mod_cast hSk
      simp [hh,Reflection.phase]
  unfold axialCutPathLineOrder
  exact (congrArg₂ (·+·) hF hB).trans (zero_add 0)

/-- The cut-path polynomial after putting the vertices in linear order. -/
theorem unitAxialSquare_chambers_eq_open_path_det (p : ℤ) (q : ℕ) (hq : 0 < q)
    (hpq : Int.gcd (q : ℤ) p = 1) (E : ℝ) :
    (axialChambersCentral p q hq E : ℂ) =
      ((E : ℂ) • 1-axialCutPathLineOrder p q hq).det := by
  rw [unitAxialSquare_chambers_eq_cutPath_det p q hq hpq]
  let S := blockSiteShift q hq 1
  let A : Matrix (Fin q) (Fin q) ℂ := (E : ℂ) • 1-axialCutPath p q hq
  have he : A.submatrix S S = (E : ℂ) • 1-axialCutPathLineOrder p q hq := by
    ext i j
    change ((E : ℂ) • 1-axialCutPath p q hq) (S i) (S j) =
      ((E : ℂ) • 1-axialCutPathLineOrder p q hq) i j
    simp only [Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,Equiv.apply_eq_iff_eq]
    rfl
  exact (Matrix.det_submatrix_equiv_self S A).symm.trans (congrArg Matrix.det he)

#print axioms axialCutPathLineOrder_zero_of_not_adjacent
#print axioms unitAxialSquare_chambers_eq_open_path_det

/-- The actual polynomial description of the exact Chambers function. -/
theorem unitAxialSquare_chambers_eq_open_path_charpoly (p : ℤ) (q : ℕ) (hq : 0 < q)
    (hpq : Int.gcd (q : ℤ) p = 1) (E : ℝ) :
    (axialChambersCentral p q hq E : ℂ) =
      (axialCutPathLineOrder p q hq).charpoly.eval (E : ℂ) := by
  rw [unitAxialSquare_chambers_eq_open_path_det p q hq hpq,Matrix.eval_charpoly]
  congr 1
  ext i j
  by_cases h : i = j <;> simp [Matrix.scalar_apply,h]

#print axioms unitAxialSquare_chambers_eq_open_path_charpoly

/-- For every real energy, the axial Chambers height is exactly the
finite site logarithmic potential times the period length. The
decreasing vertical prescription gives this equality even when the
energy belongs to a spectral band. -/
theorem unitAxialSquare_siteLogPotential_eq_chambers_height_real (p : ℤ) (q : ℕ) (hq : 0 < q)
    (hpq : Int.gcd (q : ℤ) p = 1) (E : ℝ) :
    let H := hamiltonian (rationalFlux p q) unitAxialSquare
    let ν := siteEnergyMeasure H (hamiltonian_selfAdjoint (rationalFlux p q) unitAxialSquare)
    siteLogPotential ν E =
      (((q : ℝ)⁻¹ * axialChambersHeight q (axialChambersCentral p q hq E) : ℝ) : EReal) := by
  dsimp only
  let t := unitAxialSquare
  let ν := siteEnergyMeasure (hamiltonian (rationalFlux p q) t)
        (hamiltonian_selfAdjoint (rationalFlux p q) t)
  let f (n : ℕ) (k : BlochTorus) :=
    Real.log ‖((verticalEnergy E n) • 1-boundaryTorusBlock p q hq t k.1 k.2).det‖
  let F (k : BlochTorus) := Real.log ‖((E : ℂ) • 1-boundaryTorusBlock p q hq t k.1 k.2).det‖
  let P := axialChambersCentral p q hq E
  have hf (n : ℕ) : Integrable (f n) blochHaar :=
    (boundaryTorus_log_continuous p q hq t _ (verticalEnergy_im_ne_zero E n)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hEq (k : BlochTorus) : F k = Real.log |P-axialChambersWrap q k| := by
    unfold F t P
    rw [unitAxialSquare_chambers_boundary p q hq hpq,Complex.norm_real,Real.norm_eq_abs]
  have hF : Integrable F blochHaar :=
    (axialChambersHeight_integrable q P).congr (Eventually.of_forall fun k => (hEq k).symm)
  have hdown : ∀ᵐ k ∂blochHaar, Antitone (fun n ↦ f n k) := Eventually.of_forall (fun k a b hab ↦ by
    change f b k ≤ f a k
    simp only [f,bloch_log_norm_det_eq_sum p q hq t k _ (verticalEnergy_im_ne_zero E _)]
    apply Finset.sum_le_sum
    intro j _
    exact Real.log_le_log (norm_pos_iff.mpr (sub_real_ne_zero_of_im
      (verticalEnergy_im_ne_zero E b) (blochEigenvalue p q hq t j k)))
      (verticalEnergy_dist_antitone E _ hab))
  have hlim : ∀ᵐ k ∂blochHaar, Tendsto (fun n ↦ f n k) atTop (𝓝 (F k)) := by
    filter_upwards [axialChambersWrap_ae_ne q P] with k hk
    have hdet : Continuous (fun z : ℂ => (z • 1-boundaryTorusBlock p q hq t k.1 k.2).det) :=
      ((continuous_id.smul continuous_const).sub continuous_const).matrix_det
    have hnon : ((E : ℂ) • 1-boundaryTorusBlock p q hq t k.1 k.2).det ≠ 0 := by
      unfold t
      rw [unitAxialSquare_chambers_boundary p q hq hpq]
      exact Complex.ofReal_ne_zero.mpr hk
    exact (hdet.continuousAt.tendsto.comp (verticalEnergy_tendsto E)).norm.log (norm_ne_zero_iff.mpr hnon)
  have he (n : ℕ) : ∫ k, f n k ∂blochHaar =
      (q : ℝ)*siteLogPotentialOffReal ν (verticalEnergy E n) := by
    rw [rationalPlane_logPotential_offReal p q hq t _ (verticalEnergy_im_ne_zero E n)]
    exact integral_prod_symm _ (hf n)
  have hM := integral_tendsto_of_tendsto_of_antitone hf hF hdown hlim
  have hM' := continuous_coe_real_ereal.continuousAt.tendsto.comp (hM.const_mul ((q : ℝ)⁻¹))
  have heq (n : ℕ) : (q : ℝ)⁻¹ * (∫ k, f n k ∂blochHaar) =
      siteLogPotentialOffReal ν (verticalEnergy E n) := by
    rw [he n,← mul_assoc,inv_mul_cancel₀ (by exact_mod_cast hq.ne' : (q : ℝ) ≠ 0),one_mul]
  simp only [Function.comp_def,heq] at hM'
  have hsite : Tendsto (fun n ↦ (siteLogPotentialOffReal ν (verticalEnergy E n) : EReal)) atTop
      (𝓝 (siteLogPotential ν E)) := siteLogPotential_vertical_tendsto ν (fluxSite_support t (rationalFlux p q))
  have hval := tendsto_nhds_unique hsite hM'
  change siteLogPotential ν E = (((q : ℝ)⁻¹ * axialChambersHeight q P : ℝ) : EReal)
  rw [hval]
  unfold axialChambersHeight
  simp_rw [hEq]

#print axioms unitAxialSquare_siteLogPotential_eq_chambers_height_real
end ExtendedHarper
