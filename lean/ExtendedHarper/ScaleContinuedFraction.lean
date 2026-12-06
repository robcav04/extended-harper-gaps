import Mathlib.Algebra.ContinuedFractions.Computation.TerminatesIffRat
import Mathlib.Algebra.ContinuedFractions.Computation.CorrectnessTerminating
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Algebra.Order.Floor

/-! Integer, reduced continued-fraction data for the scale induction.
The approximation at a denominator uses the immediately following one,
not just a Diophantine bound with no control of its successor. -/

noncomputable section
namespace ExtendedHarper
open GenContFract Filter Topology Set
open GenContFract (of)
set_option maxHeartbeats 1100000

private theorem contsAux_exists_integer (x : ℝ) (n : ℕ) :
    ∃ a b : ℤ, ((of x).contsAux n).a = (a : ℝ) ∧ ((of x).contsAux n).b = (b : ℝ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with (_ | _ | n)
    · exact ⟨1,0,by simp,by simp⟩
    · exact ⟨⌊x⌋,1,by simp [of_h_eq_floor],by simp⟩
    · obtain ⟨a,b,ha,hb⟩ := ih (n+1) (by omega)
      rcases he : (of x).s.get? n with _ | p
      · have hs : (of x).contsAux (n+2) = (of x).contsAux (n+1) :=
          contsAux_stable_of_terminated (by omega) he
        exact ⟨a,b,by rwa [hs],by rwa [hs]⟩
      · obtain ⟨c,d,hc,hd⟩ := ih n (by omega)
        obtain ⟨hpa,k,hpb⟩ := of_partNum_eq_one_and_exists_int_partDen_eq he
        have hr := contsAux_recurrence he (rfl : (of x).contsAux n = _) (rfl : (of x).contsAux (n+1) = _)
        refine ⟨k*a+c,k*b+d,?_,?_⟩
        · change ((of x).contsAux (n+2)).a = _
          rw [hr]
          simp [hpa,hpb,ha,hc]
        · change ((of x).contsAux (n+2)).b = _
          rw [hr]
          simp [hpa,hpb,hb,hd]

def scaleCFNumerator (x : ℝ) (n : ℕ) : ℤ := ⌊(of x).nums n⌋
def scaleCFDenominator (x : ℝ) (n : ℕ) : ℕ := ⌊(of x).dens n⌋₊

theorem scaleCFNumerator_cast (x : ℝ) (n : ℕ) :
    (scaleCFNumerator x n : ℝ) = (of x).nums n := by
  obtain ⟨a,b,ha,hb⟩ := contsAux_exists_integer x (n+1)
  unfold scaleCFNumerator
  rw [num_eq_conts_a,nth_cont_eq_succ_nth_contAux,ha,Int.floor_intCast]

theorem scaleCFDenominator_cast (x : ℝ) (n : ℕ) :
    (scaleCFDenominator x n : ℝ) = (of x).dens n := by
  obtain ⟨a,b,ha,hb⟩ := contsAux_exists_integer x (n+1)
  have hb₀ : 0 ≤ b := by
    have hh := zero_le_of_contsAux_b (v := x) (n := n+1)
    rw [hb] at hh
    exact_mod_cast hh
  unfold scaleCFDenominator
  rw [den_eq_conts_b,nth_cont_eq_succ_nth_contAux,hb,← Int.toNat_of_nonneg hb₀,
    Int.cast_natCast,Nat.floor_natCast]

theorem scaleCFDenominator_mono (x : ℝ) : Monotone (scaleCFDenominator x) :=
  monotone_nat_of_le_succ (fun n => by
    have h := of_den_mono (v := x) (n := n)
    rw [← scaleCFDenominator_cast,← scaleCFDenominator_cast] at h
    exact_mod_cast h)

theorem scaleCFDenominator_zero (x : ℝ) : scaleCFDenominator x 0 = 1 := by
  simp [scaleCFDenominator,den_eq_conts_b,zeroth_cont_eq_h_one]

theorem scaleCFDenominator_pos (x : ℝ) (n : ℕ) : 0 < scaleCFDenominator x n := by
  have hn := scaleCFDenominator_mono x (Nat.zero_le n)
  rw [scaleCFDenominator_zero] at hn
  omega

theorem scaleCFConvergent_eq (x : ℝ) (n : ℕ) :
    (of x).convs n = (scaleCFNumerator x n : ℝ)/(scaleCFDenominator x n : ℝ) := by
  rw [scaleCFNumerator_cast,scaleCFDenominator_cast,conv_eq_num_div_den]

theorem scaleCF_neighbor_error (x : ℝ) (n : ℕ) (hn : ¬(of x).TerminatedAt n) :
    |x-(scaleCFNumerator x n : ℝ)/(scaleCFDenominator x n : ℝ)| ≤
      1/((scaleCFDenominator x n : ℝ)*(scaleCFDenominator x (n+1) : ℝ)) := by
  rw [← scaleCFConvergent_eq,scaleCFDenominator_cast,scaleCFDenominator_cast]
  exact abs_sub_convs_le hn

theorem scaleCF_terminal_eq (x : ℝ) (n : ℕ) (hn : (of x).TerminatedAt n) :
    x = (scaleCFNumerator x n : ℝ)/(scaleCFDenominator x n : ℝ) := by
  rw [← scaleCFConvergent_eq]
  exact of_correctness_of_terminatedAt hn


theorem scaleCF_neighbor_det (x : ℝ) (n : ℕ) (hn : ¬(of x).TerminatedAt n) :
    scaleCFNumerator x n*(scaleCFDenominator x (n+1) : ℤ) -
      (scaleCFDenominator x n : ℤ)*scaleCFNumerator x (n+1) = (-1 : ℤ)^(n+1) := by
  have he := (SimpContFract.of x).determinant hn
  change (of x).nums n * (of x).dens (n+1) - (of x).dens n * (of x).nums (n+1) = _ at he
  rw [← scaleCFNumerator_cast,← scaleCFDenominator_cast,← scaleCFDenominator_cast,
    ← scaleCFNumerator_cast] at he
  exact_mod_cast he

private theorem gcd_neighbors_one {A B C D : ℤ} {n : ℕ}
    (h : A*D-B*C = (-1 : ℤ)^n) : Int.gcd B A = 1 ∧ Int.gcd D C = 1 := by
  let s := (-1 : ℤ)^n
  have hs : s*s = 1 := by
    dsimp [s]
    rw [← pow_two,← pow_mul,mul_comm n, pow_mul]
    norm_num
  constructor
  · apply Nat.dvd_one.mp
    refine Int.gcd_dvd_iff.mpr ⟨-C*s,D*s,?_⟩
    push_cast
    calc
      (1 : ℤ) = (A*D-B*C)*s := by rw [h]; exact hs.symm
      _ = _ := by ring
  · apply Nat.dvd_one.mp
    refine Int.gcd_dvd_iff.mpr ⟨A*s,-B*s,?_⟩
    push_cast
    calc
      (1 : ℤ) = (A*D-B*C)*s := by rw [h]; exact hs.symm
      _ = _ := by ring

theorem scaleCF_coprime (x : ℝ) (n : ℕ) :
    Int.gcd (scaleCFDenominator x n : ℤ) (scaleCFNumerator x n) = 1 := by
  induction n with
  | zero => simp [scaleCFDenominator_zero]
  | succ n ih =>
    by_cases he : (of x).TerminatedAt n
    · have h₁ : scaleCFDenominator x (n+1) = scaleCFDenominator x n := by
        unfold scaleCFDenominator
        rw [dens_stable_of_terminated n.le_succ he]
      have h₂ : scaleCFNumerator x (n+1) = scaleCFNumerator x n := by
        unfold scaleCFNumerator
        rw [nums_stable_of_terminated n.le_succ he]
      rwa [h₁,h₂]
    · exact (gcd_neighbors_one (scaleCF_neighbor_det x n he)).2

theorem scaleCF_next_strict (x : ℝ) {n : ℕ} (hn : 0 < n) (he : ¬(of x).TerminatedAt n) :
    scaleCFDenominator x n < scaleCFDenominator x (n+1) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨p,hp⟩ := Option.ne_none_iff_exists'.1 he
  have hp₁ := of_partNum_eq_one (partNum_eq_s_a hp)
  have hp₂ := of_one_le_get?_partDen (partDen_eq_s_b hp)
  have hprev : 0 < (scaleCFDenominator x j : ℝ) := Nat.cast_pos.mpr (scaleCFDenominator_pos x j)
  have hcur : 0 < (scaleCFDenominator x (j+1) : ℝ) := Nat.cast_pos.mpr (scaleCFDenominator_pos x _)
  rw [scaleCFDenominator_cast] at hprev hcur
  have hden := contsAux_recurrence hp (rfl : (of x).contsAux (j+1) = _)
    (rfl : (of x).contsAux (j+2) = _)
  have hlt : (of x).dens (j+1) < (of x).dens (j+1+1) := by
    rw [den_eq_conts_b,den_eq_conts_b,nth_cont_eq_succ_nth_contAux,nth_cont_eq_succ_nth_contAux]
    rw [hden]
    simp only [hp₁,one_mul]
    rw [den_eq_conts_b,nth_cont_eq_succ_nth_contAux] at hprev hcur
    change 0 < ((of x).contsAux (j+1)).b at hprev
    change 0 < ((of x).contsAux (j+2)).b at hcur
    nlinarith only [hprev,mul_le_mul_of_nonneg_right hp₂ hcur.le]
  rw [← scaleCFDenominator_cast,← scaleCFDenominator_cast] at hlt
  exact_mod_cast hlt

theorem scaleCF_small_divisor (x : ℝ) {n : ℕ} (hn : 0 < n) :
    |x-(scaleCFNumerator x n : ℝ)/(scaleCFDenominator x n : ℝ)| <
      (scaleCFDenominator x n : ℝ)⁻¹^2 := by
  by_cases ht : (of x).TerminatedAt n
  · rw [← scaleCF_terminal_eq x n ht,sub_self,abs_zero]
    have hp : 0 < (scaleCFDenominator x n : ℝ) := Nat.cast_pos.mpr (scaleCFDenominator_pos x n)
    positivity
  · refine (scaleCF_neighbor_error x n ht).trans_lt ?_
    have hp : 0 < (scaleCFDenominator x n : ℝ) := Nat.cast_pos.mpr (scaleCFDenominator_pos x n)
    have hh : (scaleCFDenominator x n : ℝ) < (scaleCFDenominator x (n+1) : ℝ) :=
      Nat.cast_lt.mpr (scaleCF_next_strict x hn ht)
    rw [inv_pow,← one_div,pow_two]
    exact one_div_lt_one_div_of_lt (mul_pos hp hp) (mul_lt_mul_of_pos_left hh hp)

#print axioms scaleCF_coprime
#print axioms scaleCF_small_divisor

theorem scaleCF_den_tendsto_of_not_terminates (x : ℝ)
    (hn : ¬(of x).Terminates) : Tendsto (scaleCFDenominator x) atTop atTop := by
  apply tendsto_atTop_mono (f := fun n : ℕ => n) _ tendsto_id
  intro n
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    by_cases h : n = 0
    · subst n
      exact scaleCFDenominator_pos x 1
    · have hh := scaleCF_next_strict x (Nat.pos_of_ne_zero h) (fun ht => hn ⟨n,ht⟩)
      omega

/-- Either select the first denominator crossing the prescribed bound,
with its immediate predecessor, or reach a terminal rational one below it. -/
theorem scaleCF_select_after (x : ℝ) {i : ℕ} {X : ℝ}
    (hi : (scaleCFDenominator x i : ℝ) ≤ X) :
    (∃ j > i, X < (scaleCFDenominator x j : ℝ) ∧
      (scaleCFDenominator x (j-1) : ℝ) ≤ X ∧ ¬(of x).TerminatedAt (j-1)) ∨
    (∃ j ≥ i, (scaleCFDenominator x j : ℝ) ≤ X ∧ (of x).TerminatedAt j) := by
  classical
  by_cases he : ∃ j : ℕ, X < (scaleCFDenominator x j : ℝ)
  · let j := Nat.find he
    have hj : X < (scaleCFDenominator x j : ℝ) := Nat.find_spec he
    have hij : i < j := by
      by_contra! hh
      have hmono : (scaleCFDenominator x j : ℝ) ≤ scaleCFDenominator x i :=
        Nat.cast_le.mpr (scaleCFDenominator_mono x hh)
      linarith only [hi,hj,hmono]
    have hpred : (scaleCFDenominator x (j-1) : ℝ) ≤ X :=
      le_of_not_gt (Nat.find_min he (by omega))
    have hterm : ¬(of x).TerminatedAt (j-1) := by
      intro h
      have heq : scaleCFDenominator x j = scaleCFDenominator x (j-1) := by
        unfold scaleCFDenominator
        rw [dens_stable_of_terminated (Nat.sub_le ..) h]
      rw [heq] at hj
      exact (not_lt_of_ge hpred) hj
    exact Or.inl ⟨j,hij,hj,hpred,hterm⟩
  · right
    have ht : (of x).Terminates := by
      by_contra hh
      obtain ⟨N,hN⟩ := exists_nat_gt X
      obtain ⟨j,hj⟩ := ((scaleCF_den_tendsto_of_not_terminates x hh).eventually_ge_atTop N).exists
      exact he ⟨j,hN.trans_le (Nat.cast_le.mpr hj)⟩
    obtain ⟨j,hj⟩ := ht
    exact ⟨max i j,le_max_left ..,le_of_not_gt (fun hx => he ⟨_,hx⟩),terminated_stable (le_max_right ..) hj⟩

#print axioms scaleCF_select_after

private theorem floor_eventually_eq_of_irrational {x : ℝ} (_hx : Irrational x)
    {f : ℝ → ℝ} (hf : ContinuousAt f x) (hfx : Irrational (f x)) :
    ∀ᶠ y in 𝓝 x, ⌊f y⌋ = ⌊f x⌋ := by
  have hlo : (⌊f x⌋ : ℝ) < f x := (Int.floor_le _).lt_of_ne (Ne.symm (hfx.ne_int _))
  have hhi := Int.lt_floor_add_one (f x)
  filter_upwards [hf.tendsto.eventually (Ioo_mem_nhds hlo hhi)] with y hy
  exact (Int.floor_eq_iff).mpr ⟨hy.1.le,hy.2⟩

private theorem irr_stream_locally (x : ℝ) (hx : Irrational x) (n : ℕ) :
    ∃ f : ℝ → ℝ, ContinuousAt f x ∧ Irrational (f x) ∧
      ∀ᶠ y in 𝓝 x, IntFractPair.stream y n = some (IntFractPair.of (f y)) := by
  induction n with
  | zero => exact ⟨id,continuousAt_id,hx,Eventually.of_forall (fun _ => rfl)⟩
  | succ n ih =>
    obtain ⟨f,hf,hi,hs⟩ := ih
    let g (y : ℝ) := f y-(⌊f x⌋ : ℝ)
    have hg : ContinuousAt g x := hf.sub continuousAt_const
    have hgi : Irrational (g x) := hi.sub_intCast _
    have hg₀ : g x ≠ 0 := hgi.ne_zero
    refine ⟨fun y => (g y)⁻¹,hg.inv₀ hg₀,hgi.inv,?_⟩
    filter_upwards [hs,floor_eventually_eq_of_irrational hx hf hi,
      hg.tendsto.eventually (isOpen_ne.mem_nhds hg₀)] with y hy hfloor hne
    have hne' : (IntFractPair.of (f y)).fr ≠ 0 := by
      simpa only [IntFractPair.of,Int.fract,hfloor,g,mem_ofPred_eq] using hne
    simpa only [IntFractPair.of,Int.fract,hfloor,g] using IntFractPair.stream_succ_of_some hy hne'

theorem scaleCF_s_locally_eq (x : ℝ) (hx : Irrational x) (n : ℕ) :
    ∀ᶠ y in 𝓝 x, (of y).s.get? n = (of x).s.get? n := by
  obtain ⟨f,hf,hi,hstream⟩ := irr_stream_locally x hx (n+1)
  have hxs := get?_of_eq_some_of_succ_get?_intFractPair_stream hstream.self_of_nhds
  filter_upwards [hstream,floor_eventually_eq_of_irrational hx hf hi] with y hy hfloor
  rw [get?_of_eq_some_of_succ_get?_intFractPair_stream hy,hxs]
  simp [IntFractPair.of,hfloor]

theorem scaleCF_pair_locally_eq (x : ℝ) (hx : Irrational x) (n : ℕ) :
    ∀ᶠ y in 𝓝 x,
      scaleCFNumerator y n = scaleCFNumerator x n ∧ scaleCFDenominator y n = scaleCFDenominator x n := by
  have haux (k : ℕ) : ∀ᶠ y in 𝓝 x, (of y).contsAux k = (of x).contsAux k := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      rcases k with (_ | _ | k)
      · exact Eventually.of_forall (fun _ => by simp)
      · filter_upwards [floor_eventually_eq_of_irrational hx continuousAt_id hx] with y hy
        change (of y).contsAux 1 = (of x).contsAux 1
        have he : ⌊y⌋ = ⌊x⌋ := hy
        rw [first_contAux_eq_h_one,first_contAux_eq_h_one,of_h_eq_floor,of_h_eq_floor,he]
      · rcases hg : (of x).s.get? k with _ | p
        · filter_upwards [ih (k+1) (by omega),scaleCF_s_locally_eq x hx k] with y hy hy'
          rw [hg] at hy'
          rw [contsAux_stable_of_terminated (by omega) hy',contsAux_stable_of_terminated (by omega) hg]
          exact hy
        · filter_upwards [ih (k+1) (by omega),ih k (by omega),scaleCF_s_locally_eq x hx k] with y hy hy' hy''
          rw [hg] at hy''
          rw [contsAux_recurrence hy'' hy' hy,contsAux_recurrence hg rfl rfl]
  filter_upwards [haux (n+1)] with y hy
  simp only [scaleCFNumerator,scaleCFDenominator,num_eq_conts_a,den_eq_conts_b,nth_cont_eq_succ_nth_contAux,hy,and_self]

#print axioms scaleCF_pair_locally_eq
end ExtendedHarper
