import ExtendedHarper.StandingWaveCutoff
import ExtendedHarper.WeakGapEndpointAverage
import ExtendedHarper.ResponseUniformWaves

/-! Two-end cutoff bound for arbitrary bounded complex bonds, rather than
only the ungauged physical diagonal row. -/

noncomputable section
open Filter Topology
open scoped ComplexConjugate BigOperators
namespace ExtendedHarper

def row_action (β V : ℤ → ℂ) (f : ℤ → ℂ) (j : ℤ) : ℂ :=
  conj (β (j-1))*f (j-1)+V j*f j+β j*f (j+1)

def cut_commutator (β V : ℤ → ℂ) (L : ℕ) (f : ℤ → ℂ) (j : ℤ) : ℂ :=
  row_action β V (cutValue (longCut L) f) j -
    cutValue (longCut L) (row_action β V f) j

private theorem cut_commutator_eq (β V : ℤ → ℂ) (L : ℕ) (f : ℤ → ℂ) (j : ℤ) :
    cut_commutator β V L f j =
      conj (β (j-1)) *
        ((if j-1 ∈ longCut L then f (j-1) else 0) - if j ∈ longCut L then f (j-1) else 0) +
      β j *
        ((if j+1 ∈ longCut L then f (j+1) else 0) - if j ∈ longCut L then f (j+1) else 0) := by
  unfold cut_commutator row_action cutValue
  split_ifs <;> ring

/-- The sharp cutoff commutator vanishes off the two inner and the
two outer endpoints of the interval. -/
theorem cut_commutator_off_border (β V : ℤ → ℂ) (L : ℕ)
    (f : ℤ → ℂ) (j : ℤ) (hj : j ∉ cutBorder L) :
    cut_commutator β V L f j = 0 := by
  have hj' := hj
  simp only [cutBorder,Finset.mem_insert,Finset.mem_singleton,not_or] at hj'
  have hlo : j-1 ∈ longCut L ↔ j ∈ longCut L := by
    rw [longCut_mem,longCut_mem]
    omega
  have hhi : j+1 ∈ longCut L ↔ j ∈ longCut L := by
    rw [longCut_mem,longCut_mem]
    omega
  simp [cut_commutator_eq,hlo,hhi]

private theorem norm_cutValue_diff (S : Finset ℤ) (j i : ℤ) (z : ℂ) :
    ‖(if i ∈ S then z else 0) - if j ∈ S then z else 0‖ ≤ ‖z‖ := by
  split_ifs <;> simp

theorem cut_commutator_norm (β V : ℤ → ℂ) (L : ℕ) (f : ℤ → ℂ)
    (B M : ℝ) (hB : 0 ≤ B) (hβ : ∀ j, ‖β j‖ ≤ B)
    (hf : ∀ j, ‖f j‖ ≤ M) (j : ℤ) :
    ‖cut_commutator β V L f j‖ ≤ 2*B*M := by
  rw [cut_commutator_eq]
  apply (norm_add_le _ _).trans
  simp only [norm_mul,Complex.norm_conj]
  have hleft := (norm_cutValue_diff (longCut L) j (j-1) (f (j-1))).trans (hf _)
  have hright := (norm_cutValue_diff (longCut L) j (j+1) (f (j+1))).trans (hf _)
  exact (add_le_add (mul_le_mul (hβ _) hleft (norm_nonneg _) hB)
    (mul_le_mul (hβ _) hright (norm_nonneg _) hB)).trans_eq (by ring)

theorem cut_commutator_cut_norm (β V : ℤ → ℂ) (L : ℕ) (f : ℤ → ℂ)
    (B M : ℝ) (hB : 0 ≤ B) (hM : 0 ≤ M) (hβ : ∀ j, ‖β j‖ ≤ B)
    (hf : ∀ j, ‖f j‖ ≤ M) :
    ‖cutRow (cutBorder L) (cut_commutator β V L f)‖ ≤ 8*B*M := by
  refine (cutRow_norm_le_sum _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ cutBorder L, 2*B*M := Finset.sum_le_sum (fun i _ =>
      cut_commutator_norm β V L f B M hB hβ hf i)
    _ = ((cutBorder L).card : ℝ)*(2*B*M) := by simp
    _ ≤ 4*(2*B*M) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast cutBorder_card_le L) (by positivity)
    _ = _ := by ring

theorem cut_residual_identity (β V : ℤ → ℂ) (J : RowOperator)
    (hJ : ∀ g j, J g j = row_action β V g j) (E : ℝ) (L : ℕ) (f : ℤ → ℂ) :
    J (cutRow (longCut L) f) - (E : ℂ) • cutRow (longCut L) f =
      cutRow (longCut L) (fun j => row_action β V f j - (E : ℂ)*f j) +
        cutRow (cutBorder L) (cut_commutator β V L f) := by
  ext j
  simp only [lp.coeFn_sub,Pi.sub_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,lp.coeFn_add,Pi.add_apply,
    hJ,cutRow_apply]
  have hh : (↑(cutRow (longCut L) f) : ℤ → ℂ) = cutValue (longCut L) f := by
    funext i
    exact cutRow_apply _ _ _
  rw [hh]
  by_cases hj : j ∈ cutBorder L
  · rw [ite_eq_left hj,cut_commutator]
    unfold cutValue row_action
    split_ifs <;> ring
  · rw [ite_eq_right hj,add_zero]
    have he := cut_commutator_off_border β V L f j hj
    rw [cut_commutator,sub_eq_zero] at he
    rw [he]
    unfold cutValue row_action
    split_ifs <;> ring

/-- For fixed restoring parameter the sharp cutoff adds a bounded
two-end error, while the interior residual grows only like √L. -/
theorem cut_residual_bound (β V : ℤ → ℂ) (J : RowOperator)
    (hJ : ∀ g j, J g j = row_action β V g j) (E : ℝ) (L : ℕ) (f : ℤ → ℂ)
    (B M η : ℝ) (hB : 0 ≤ B) (hM : 0 ≤ M) (hη : 0 ≤ η)
    (hβ : ∀ j, ‖β j‖ ≤ B) (hf : ∀ j, ‖f j‖ ≤ M)
    (hr : ∀ j, ‖row_action β V f j - (E : ℂ)*f j‖ ≤ η) :
    ‖J (cutRow (longCut L) f) - (E : ℂ) • cutRow (longCut L) f‖ ≤
      η*Real.sqrt (2*(L : ℝ)) + 8*B*M := by
  rw [cut_residual_identity β V J hJ]
  exact (norm_add_le _ _).trans (add_le_add (longCut_norm_uniform L _ η hη hr)
    (cut_commutator_cut_norm β V L f B M hB hM hβ hf))

/-- The two unit resonant coefficients ensure order-square-root mass in
large cuts, by the interval average and not a pointwise bound. -/
theorem cut_harmonic_norm_lower {ι : Type*} [Fintype ι]
    (a z : ι → ℂ) (f : ℤ → ℂ)
    (hz : ∀ i, ‖z i‖ = 1) (hzi : Function.Injective z)
    (hw : ∀ j : ℕ, ‖f j‖ = ‖∑ i, a i*(z i)^j‖)
    (hm : 1 < ∑ i, ‖a i‖^2) :
    ∀ᶠ L : ℕ in atTop, Real.sqrt (2*(L : ℝ)) ≤ ‖cutRow (longCut L) f‖ := by
  have he := (finite_harmonic_mean_square z a hz hzi).eventually (eventually_gt_nhds hm)
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  filter_upwards [eventually_ge_atTop (max N 1)] with L hL
  have hL' : 0 < (2*(L : ℝ)) := by
    have h : 1 ≤ L := (le_max_right N 1).trans hL
    positivity
  have hh := hN (2*L) (by have h := (le_max_left N 1).trans hL; omega)
  have hh' := (lt_div_iff₀ (by simpa only [Nat.cast_mul,Nat.cast_ofNat] using hL')).mp hh
  apply (Real.sqrt_le_left (norm_nonneg _)).mpr
  rw [cutRow_norm_sq,longCut, Finset.sum_map]
  change 2*(L : ℝ) ≤ ∑ i ∈ Finset.range (2*L), ‖f (i : ℤ)‖^2
  simp_rw [hw]
  push_cast at hh'
  linarith

/-- Local residuals and large interval mass force spectrum within the
pointwise residual. The bounded two-end error disappears in the limit. -/
theorem cut_spectral_proximity (β V : ℤ → ℂ) (J : RowOperator)
    (hJ : IsSelfAdjoint J) (hApp : ∀ g j, J g j = row_action β V g j)
    (E B M η : ℝ) (f : ℤ → ℂ)
    (hB : 0 ≤ B) (hM : 0 ≤ M) (hη : 0 ≤ η) (hβ : ∀ j, ‖β j‖ ≤ B)
    (hf : ∀ j, ‖f j‖ ≤ M)
    (hr : ∀ j, ‖row_action β V f j - (E : ℂ)*f j‖ ≤ η)
    (hm : ∀ᶠ L : ℕ in atTop, Real.sqrt (2*(L : ℝ)) ≤ ‖cutRow (longCut L) f‖) :
    ∃ z ∈ spectrum ℝ J, |E-z| ≤ η := by
  obtain ⟨z,hz,hl⟩ := row_nearest_spectral_lower J hJ E
  refine ⟨z,hz,?_⟩
  by_contra! hne
  let d := |E-z|-η
  have hd : 0 < d := sub_pos.mpr hne
  obtain ⟨N,hN⟩ := eventually_atTop.mp hm
  obtain ⟨n,hn⟩ := exists_nat_gt ((8*B*M/d)^2)
  let L := max N n
  have hL : n ≤ L := le_max_right _ _
  have hLL : (8*B*M/d)^2 < (L : ℝ) := hn.trans_le (by exact_mod_cast hL)
  have hx : 8*B*M/d < Real.sqrt (L : ℝ) := (Real.lt_sqrt (by positivity)).mpr hLL
  have hroot : Real.sqrt (L : ℝ) ≤ Real.sqrt (2*(L : ℝ)) :=
    Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) L])
  have hc := (div_lt_iff₀ hd).mp (hx.trans_le hroot)
  have hh := (mul_le_mul_of_nonneg_left (hN L (le_max_left _ _)) (abs_nonneg (E-z))).trans
    ((hl (cutRow (longCut L) f)).trans
      (cut_residual_bound β V J hApp E L f B M η hB hM hη hβ hf hr))
  dsimp [d] at hc
  nlinarith only [hh,hc]

/-- At irrational flux the Laurent harmonics have distinct frequencies,
as elements of the unit circle, not merely distinct real representatives. -/
theorem harmonic_phase_injective (α : ℝ) (hα : Irrational α) (R : ℤ) (h : ℕ) :
    Function.Injective (fun i : ℤ => Reflection.phase (harmonicMomentum (Real.pi*α) R h i)) := by
  intro i j hphase
  obtain ⟨q,hq⟩ := Complex.exp_eq_exp_iff_exists_int.mp hphase
  have hm := congrArg Complex.im hq
  simp [Complex.mul_im] at hm
  have he : ((i-j : ℤ) : ℝ)*α = q := by
    apply mul_right_cancel₀ Real.pi_ne_zero
    dsimp [harmonicMomentum] at hm
    push_cast
    linear_combination (1/2 : ℝ)*hm
  by_contra hn
  apply hα
  refine ⟨(q : ℚ)/((i-j : ℤ) : ℚ),?_⟩
  rw [Rat.cast_div,Rat.cast_intCast,Rat.cast_intCast]
  exact (div_eq_iff (Int.cast_ne_zero.mpr (sub_ne_zero.mpr hn))).mpr
    (by linarith only [he, mul_comm α ((i-j : ℤ) : ℝ)])

theorem endpoint_wave_cut_mass (α : ℝ) (hα : Irrational α) (R : ℤ) (h : ℕ)
    (t : ℝ) (a : ℤ →₀ ℂ) (i j : ℤ) (hij : i ≠ j)
    (hi : ‖a i‖ = 1) (hj : ‖a j‖ = 1) :
    ∀ᶠ L : ℕ in atTop, Real.sqrt (2*(L : ℝ)) ≤
      ‖cutRow (longCut L) (fun k => harmonicWave (Real.pi*α) R h (t : ℂ) k a)‖ := by
  classical
  let ι := {ν // ν ∈ a.support}
  let z (ν : ι) := Reflection.phase (harmonicMomentum (Real.pi*α) R h ν.val)
  let v (ν : ι) := a ν.val
  have hz (ν : ι) : ‖z ν‖ = 1 := phase_norm _
  have hzi : Function.Injective z := fun p q he =>
    Subtype.ext ((harmonic_phase_injective α hα R h) he)
  have his : i ∈ a.support := Finsupp.mem_support_iff.mpr (norm_ne_zero_iff.mp (by rw [hi]; norm_num))
  have hjs : j ∈ a.support := Finsupp.mem_support_iff.mpr (norm_ne_zero_iff.mp (by rw [hj]; norm_num))
  let p : ι := ⟨i,his⟩
  let q : ι := ⟨j,hjs⟩
  have hpq : p ≠ q := fun e => hij (congrArg Subtype.val e)
  have hb : 2 ≤ ∑ ν, ‖v ν‖^2 := by
    have htwo : ∑ ν ∈ ({p,q} : Finset ι), ‖v ν‖^2 = 2 := by
      simp [hpq,v,p,q,hi,hj]
      norm_num
    rw [← htwo]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  apply cut_harmonic_norm_lower v z _ hz hzi _ (lt_of_lt_of_le (by norm_num) hb)
  intro n
  let ζ := Reflection.phase (t*(n : ℝ))
  have hw : harmonicWave (Real.pi*α) R h (t : ℂ) (n : ℤ) a =
      ζ*(∑ ν : ι, v ν*(z ν)^n) := by
    rw [harmonicWave,Finsupp.linearCombination_apply,Finset.mul_sum]
    unfold Finsupp.sum
    rw [← Finset.sum_attach a.support]
    apply Finset.sum_congr rfl
    intro ν _
    change a ν.val * complexCarrier ((t : ℂ)+
      (harmonicMomentum (Real.pi*α) R h ν.val : ℂ)) (n : ℤ) =
      ζ*(v ν*z ν^n)
    dsimp only [ζ,z,v]
    rw [Reflection.phase_pow]
    have hev : complexCarrier ((t : ℂ)+
        (harmonicMomentum (Real.pi*α) R h ν.val : ℂ)) (n : ℤ) =
        Reflection.phase (t*(n : ℝ)) *
          Reflection.phase ((n : ℝ)*harmonicMomentum (Real.pi*α) R h ν.val) := by
      unfold complexCarrier Reflection.phase
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hev]
    ring
  rw [hw,norm_mul,phase_norm,one_mul]

private theorem resonant_coefficients (w C s y φ : ℝ) (R : ℤ) (h : ℕ)
    (u v t E r : ℂ) (iPlus iMinus : Fin 2) (hh : 0 < h) (hi : iPlus ≠ iMinus) :
    let a := responseLiftCoefficients w C s y φ R h u v t E r iPlus iMinus
    a (resonantHarmonic h iPlus) = 1 ∧
      ‖a (resonantHarmonic h iMinus)‖ = ‖r‖ := by
  intro a
  have hd : resonantHarmonic h iPlus ≠ resonantHarmonic h iMinus := by
    fin_cases iPlus <;> fin_cases iMinus <;> simp_all [resonantHarmonic] <;> omega
  have hx (i : HarmonicInterior h) (j : Fin 2) : i.val ≠ resonantHarmonic h j := by
    have hi := (Finset.mem_filter.mp i.property).2
    fin_cases j
    · exact hi.1
    · exact hi.2
  have hs (j : Fin 2) (f : HarmonicInterior h → ℂ) :
      (∑ i : HarmonicInterior h, Finsupp.single i.val (f i)) (resonantHarmonic h j) = 0 := by
    change (Finsupp.lapply (R := ℂ) (M := ℂ) (resonantHarmonic h j)) _ = _
    rw [map_sum,Finset.sum_eq_zero]
    intro i _
    exact Finsupp.single_eq_of_ne (Ne.symm (hx i j))
  constructor
  · simp only [a,responseLiftCoefficients,Finsupp.add_apply,
      Finsupp.single_eq_same,Finsupp.single_eq_of_ne hd,add_zero,hs]
  · rw [show a (resonantHarmonic h iMinus) =
      Reflection.phase (((resonantHarmonic h iMinus-resonantHarmonic h iPlus : ℤ) : ℝ)*φ)*r by
      simp only [a,responseLiftCoefficients,Finsupp.add_apply,
        Finsupp.single_eq_same,Finsupp.single_eq_of_ne hd.symm,zero_add,add_zero,hs]]
    rw [norm_mul,phase_norm,one_mul]

/-- The sharp physical trial at `X=±1` is undamped, and its interval mean
supplies the bulk mass needed for the two-end cutoff. -/
theorem actual_endpoint_spectra {commonOffset : Bool} (α C D x y : ℝ) (hα : Irrational α)
    (n m : ℤ) (hh : 0 < m.natAbs) (hC : 0 < C)
    (u v : ℂ) (hu : u+v = (x : ℂ)) (hv : u*v = ((C*D : ℝ) : ℂ))
    (hA : leadingAmplitude α n m C D x y ≠ 0)
    (e t : ℝ → ℝ) (hW : SharpWaveEstimates α C D x y n m u v e t 1 commonOffset) :
    let h := m.natAbs
    let A := leadingAmplitude α n m C D x y
    ∃ K ≥ 0, ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ X : ℝ, |X| = 1 →
      ∃ z ∈ realSpectrum (hamiltonian α (restoringHops C D x y s)),
        |e s+(|A| *s^h)*X-z| ≤ K*s^(h+2) := by
  intro h A
  let w := Real.pi*α
  let R := 1-n
  let k := Real.pi*(1-((n : ℝ)+(m : ℝ)*α))
  let vStar := 2*C*Real.sin k
  let ε := A/|A|
  have hε : ‖(ε : ℂ)‖ = 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    simp [ε,abs_div,show A ≠ 0 from hA]
  obtain ⟨P,K,hP,hK,hW⟩ := hW
  refine ⟨K,hK,?_⟩
  filter_upwards [hW, (self_mem_nhdsWithin : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s)] with s hs hpos
  obtain ⟨ip,im,hd,hm,hw⟩ := hs
  intro X hX
  let μ := |A| *s^h
  let E := e s+μ*X
  let r : ℂ := (ε : ℂ)*(X : ℂ)
  let β := fun j => bondAt α C s 0 u v j
  let V := fun j => (eastwardSiteEnergy α (restoringHops C D x y s) (0 : AddCircle PhasePeriod) j : ℂ)
  let J := reflectedRow α C D x y s 0 u v
  have htEq : responseOffset (t s) μ vStar 0 false = (t s : ℂ) := by
    simp [responseOffset]
  have hrEq : responseRatio (X : ℂ) 0 (ε : ℂ) false = r := by
    simp [responseRatio,r]
  have hXn : ‖(X : ℂ)‖ = 1 := by rwa [Complex.norm_real,Real.norm_eq_abs]
  have hrr : ‖r‖ = 1 := by
    change ‖(ε : ℂ)*(X : ℂ)‖ = 1
    rw [norm_mul,hε,hXn,one_mul]
  have hXsq : X^2 = 1 := by rw [← sq_abs,hX,one_pow]
  have hXY : (X : ℂ)^2+(0 : ℂ)^2 = 1 := by exact_mod_cast (show X^2+(0:ℝ)^2=1 by norm_num [hXsq])
  have hEs : (E : ℂ) = (e s : ℂ)+(μ : ℂ)*(X : ℂ) := by dsimp [E];push_cast;rfl
  let a := responseLiftCoefficients w C s y 0 R h u v (t s : ℂ) (E : ℂ) r ip im
  let f := fun j => harmonicWave w R h (t s : ℂ) j a
  have hcarrier (j : ℤ) : ‖complexCarrier (t s : ℂ) j‖ = 1 := by
    unfold complexCarrier
    rw [show (t s : ℂ)*Complex.I*(j : ℂ) = ((t s*(j : ℝ) : ℝ) : ℂ)*Complex.I by push_cast;ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hData := hw (X : ℂ) 0 0 false hXn.le (by simp) hXY
  dsimp only at hData
  -- The pair is undamped, with zero detuning and two unit resonant coefficients.
  rw [show responseOffset (t s) μ vStar 0 false = (t s : ℂ) from htEq,
    show responseRatio (X : ℂ) 0 (ε : ℂ) false = r from hrEq,
    ← hEs, ite_self] at hData
  have hPair := resonant_coefficients w C s y 0 R h u v (t s : ℂ) (E : ℂ) r ip im hh hd
  have hpi : ‖a (resonantHarmonic h ip)‖ = 1 := by
    simpa only [a,hPair.1,norm_one]
  have hmi : ‖a (resonantHarmonic h im)‖ = 1 := hPair.2.trans hrr
  have hdiff : resonantHarmonic h ip ≠ resonantHarmonic h im := by
    intro h
    rw [h,sub_self] at hm
    exact (Int.natAbs_pos.mp hh) hm.symm
  have hmass := endpoint_wave_cut_mass α hα R h (t s) a _ _ hdiff hpi hmi
  have hdef (j : ℤ) : ‖row_action β V f j-(E : ℂ)*f j‖ ≤ K*s^(h+2) := by
    have hn := (hData j).2
    simp only [norm_div,hcarrier j,div_one,sub_self,norm_zero,mul_zero,zero_pow,
      two_ne_zero,add_zero] at hn
    have heq : row_action β V f j-(E : ℂ)*f j =
        -(waveDefect β V (E : ℂ) f j) := by
      unfold row_action waveDefect
      ring
    rw [heq,norm_neg]
    simpa only [zero_pow (by decide : 2 ≠ 0),add_zero,β,V,f,a,w,R,h,AddCircle.coe_zero] using hn
  let B := ‖reflectedConstant C s u v‖+|s| *‖u‖+|s| *‖v‖
  have hβ (j : ℤ) : ‖β j‖ ≤ B := by
    unfold β B bondAt reflectedBond
    calc
      _ ≤ ‖reflectedConstant C s u v+(s : ℂ)*u*
            Reflection.phase (0+(2*(j : ℝ)+1)*Real.pi*α)‖ +
          ‖(s : ℂ)*conj v*conj (Reflection.phase (0+(2*(j : ℝ)+1)*Real.pi*α))‖ :=
        norm_add_le _ _
      _ ≤ _ := by
        simpa only [norm_mul,phase_norm,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,mul_one]
          using add_le_add (norm_add_le (reflectedConstant C s u v)
            ((s : ℂ)*u*Reflection.phase (0+(2*(j : ℝ)+1)*Real.pi*α))) le_rfl
  let M := ∑ l ∈ a.support, ‖a l‖
  have hM : 0 ≤ M := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hf (j : ℤ) : ‖f j‖ ≤ M := by
    unfold f harmonicWave
    rw [Finsupp.linearCombination_apply]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro l _
    change ‖a l * complexCarrier ((t s : ℂ)+(harmonicMomentum w R h l : ℂ)) j‖ ≤ ‖a l‖
    rw [norm_mul, ← Complex.ofReal_add]
    have ht : ‖complexCarrier ((t s+harmonicMomentum w R h l : ℝ) : ℂ) j‖ = 1 := by
      unfold complexCarrier
      rw [show ((t s+harmonicMomentum w R h l : ℝ) : ℂ)*Complex.I*(j : ℂ) =
        (((t s+harmonicMomentum w R h l)*(j : ℝ) : ℝ) : ℂ)*Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [ht,mul_one]
  obtain ⟨z,hz,hzD⟩ := cut_spectral_proximity β V J (reflectedRow_selfAdjoint α C D x y s 0 u v)
    (reflectedRow_apply α C D x y s 0 u v) E B M (K*s^(h+2)) f
    (by dsimp [B]; positivity) hM (mul_nonneg hK (pow_nonneg hpos.le _)) hβ hf hdef hmass
  refine ⟨z,?_,hzD⟩
  have hzJ := (spectrum.algebraMap_mem_iff ℂ).mpr hz
  rw [(reflectedRow_spectrum_and_green α C D x y s 0 hC.ne' hu hv).1,
    diagonalJacobi_spectrum_eq_plane α hα] at hzJ
  exact hzJ

end ExtendedHarper
