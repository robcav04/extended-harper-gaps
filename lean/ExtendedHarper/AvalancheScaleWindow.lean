import ExtendedHarper.AvalancheIteration
import ExtendedHarper.AvalancheLengthRounding
import Mathlib.Data.Nat.Log

/-! Iterate the short scale step and then round the last step to an
arbitrary prescribed length, as required in the moderate-gap case. -/

noncomputable section
namespace ExtendedHarper
open MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator
local notation "𝕋" => AddCircle PhasePeriod
local notation "μ₀" => (@AddCircle.haarAddCircle PhasePeriod phasePeriod_pos)
set_option maxHeartbeats 1200000

theorem avalanche_iteration_guard (u v : ℕ → ℝ) {κ ε : ℝ} {J : ℕ}
    (_hκ : 0 < κ) (hε : 0 ≤ ε) (hsmall : 2*ε ≤ 10*κ)
    (hpos : 100*κ + (1+5*(J : ℝ))*ε ≤ 2*v 0-u 0)
    (hpos₀ : 100*κ ≤ u 0) (hflat₀ : (9/10 : ℝ)*u 0 ≤ v 0)
    (hstep : ∀ i < J, 100*κ ≤ u i → (9/10 : ℝ)*u i ≤ v i →
      |u (i+1)+u i-2*v i| ≤ ε ∧ |v (i+1)+u i-2*v i| ≤ ε) :
    (∀ i ≤ J, 100*κ ≤ u i ∧ (9/10 : ℝ)*u i ≤ v i) ∧
    (∀ i, 0 < i → i ≤ J → |u i+u 0-2*v 0| ≤ (1+5*((i-1 : ℕ) : ℝ))*ε) ∧
    (∀ i, 0 < i → i ≤ J → |v i-u i| ≤ 2*ε) := by
  have hs (j : ℕ) (hj : j ≤ J) :
      (∀ i < j, |u (i+1)+u i-2*v i| ≤ ε ∧ |v (i+1)+u i-2*v i| ≤ ε) ∧
        (100*κ ≤ u j ∧ (9/10 : ℝ)*u j ≤ v j) := by
    induction j with
    | zero => exact ⟨fun i hi => by omega, hpos₀,hflat₀⟩
    | succ j ih =>
      obtain ⟨he,hguard⟩ := ih (by omega)
      have he' (i : ℕ) (hi : i < j+1) : |u (i+1)+u i-2*v i| ≤ ε ∧ |v (i+1)+u i-2*v i| ≤ ε := by
        by_cases hi' : i < j
        · exact he i hi'
        · have : i = j := by omega
          subst i
          exact hstep j (by omega) hguard.1 hguard.2
      obtain ⟨hf,_,hu⟩ := avalanche_iteration_drift u v hε (fun i hi => (he' i hi).1)
        (fun i hi => (he' i hi).2)
      have hl := (abs_le.mp (hu j (by omega))).1
      have hj' : (j : ℝ) ≤ J := Nat.cast_le.mpr (by omega)
      have hmul : (1+5*(j : ℝ))*ε ≤ (1+5*(J : ℝ))*ε :=
        mul_le_mul_of_nonneg_right (by linarith) hε
      have hpos' : 100*κ ≤ u (j+1) := by linarith only [hpos,hl,hmul]
      exact ⟨he',hpos',by linarith only [(abs_le.mp (hf j (by omega))).1,hpos',hsmall]⟩
  refine ⟨fun i hi => (hs i hi).2,?_⟩
  have he := (hs J le_rfl).1
  obtain ⟨hf,_,hu⟩ := avalanche_iteration_drift u v hε (fun i hi => (he i hi).1)
    (fun i hi => (he i hi).2)
  constructor <;> intro i hi hJ <;> obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  · simpa only [Nat.succ_sub_one] using hu j (by omega)
  · exact hf j (by omega)

theorem avalanche_radix_choice {R N T J : ℕ} (hR : 2 ≤ R) (hN : 0 < N)
    (hT₀ : R*N ≤ T) (hT₁ : T < R^(J+2)*N) :
    ∃ j ≤ J, let P := R^j*N
      R*P ≤ T ∧ T < R^2*P := by
  let z := T/N
  have hz₀ : R ≤ z := (Nat.le_div_iff_mul_le hN).mpr hT₀
  have hz₁ : z < R^(J+2) := (Nat.div_lt_iff_lt_mul hN).mpr hT₁
  let k := Nat.log R z
  have hk₀ : 1 ≤ k := (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr (by simpa using hz₀)
  let j := k-1
  have hkj : k = j+1 := by dsimp [j]; omega
  have hpow := Nat.pow_log_le_self R (by omega : z ≠ 0)
  have hlog := Nat.lt_pow_succ_log_self (by omega : 1 < R) z
  have hk₁ : k < J+2 := (Nat.log_lt_iff_lt_pow (by omega) (by omega)).mpr hz₁
  refine ⟨j,by omega,?_⟩
  change R^k ≤ z at hpow
  change z < R^(k+1) at hlog
  rw [hkj] at hpow hlog
  have hl := (Nat.le_div_iff_mul_le hN).mp hpow
  have hu := (Nat.div_lt_iff_lt_mul hN).mp hlog
  rw [pow_succ'] at hl
  rw [show j+1+1=2+j by omega,pow_add] at hu
  exact ⟨by simpa only [mul_assoc] using hl,by simpa only [mul_assoc] using hu⟩

#print axioms avalanche_iteration_guard
#print axioms avalanche_radix_choice

theorem finiteGrowth_rounded_short_step (A : JacobiCocycle) (ω : 𝕋)
    (hA : Continuous A) {K : ℝ} (hK : 2 ≤ K)
    (hdet : ∀ φ, ‖(A φ).det‖ = 1) (hAn : ∀ φ, ‖A φ‖ ≤ K)
    {κ c : ℝ} (hκ : 0 < κ) (hc : 0 < c) (hc₁ : c ≤ 1)
    {q P R T W : ℕ} (hq : 1 ≤ κ*(q : ℝ)) (hP : q ≤ P) (hP₀ : 0 < P)
    (hR : 2 ≤ R) (hT : R*P ≤ T) (hT₁ : T < W*P)
    (hR₁ : (W : ℝ) ≤ Real.exp (c*κ*(q : ℝ)/2))
    (hpos : 100*κ ≤ finiteGrowth A ω P)
    (hflat : (9/10 : ℝ)*finiteGrowth A ω P ≤ finiteGrowth A ω (P+P))
    (hb : ∀ n ≥ P, (μ₀).real (badGrowth A ω n κ) ≤ Real.exp (-c*κ*(q : ℝ))) :
    |finiteGrowth A ω T + finiteGrowth A ω P - 2*finiteGrowth A ω (P+P)| ≤
      (22+8*Real.log K)*Real.exp (-c*κ*(q : ℝ)/2) +
        (Real.log (8*K)+5*Real.log K)/(R : ℝ) := by
  let j := T/P
  let r := T%P
  have hj : R ≤ j := (Nat.le_div_iff_mul_le hP₀).mpr hT
  have hj₁ : j < W := (Nat.div_lt_iff_lt_mul hP₀).mpr hT₁
  have hr : r < P := Nat.mod_lt _ hP₀
  have he : j*P+r = T := by
    dsimp only [j,r]
    rw [mul_comm (T/P),add_comm]
    exact Nat.mod_add_div T P
  let m := j-1
  have hm : 0 < m := by dsimp [m]; omega
  have hmj : m+1 = j := by dsimp [m]; omega
  have hmjR : (m : ℝ)+1 = (j : ℝ) := by exact_mod_cast hmj
  have hjR : (R : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj
  have hjp : 0 < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have hRp : 0 < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM := (Nat.cast_le.mpr hj₁.le : (j : ℝ) ≤ (W : ℝ)).trans hR₁
  have hs := finiteGrowth_exponential_short_step A ω hA hK hdet hAn hκ hc hc₁ hq hP hm hpos hflat
    (hmjR ▸ hM) (hb P le_rfl) (hb (P+P) (by omega))
  rw [hmj,hmjR] at hs
  have hLen := finiteGrowth_detOne_length_le A ω hA hdet hK hAn (Nat.mul_pos (by omega : 0 < j) hP₀) r
  rw [he] at hLen
  let L := Real.log (8*K)+Real.log K
  have hL : 0 ≤ L := add_nonneg (Real.log_nonneg (by linarith)) (Real.log_nonneg (by linarith))
  have hPr : 0 < (P : ℝ) := Nat.cast_pos.mpr hP₀
  have hTr : 0 < (T : ℝ) := Nat.cast_pos.mpr ((Nat.mul_pos (by omega : 0 < R) hP₀).trans_le hT)
  have hratio : (r : ℝ)*L/(T : ℝ) ≤ L/(R : ℝ) := by
    apply (div_le_div_iff₀ hTr hRp).mpr
    have h₁ : (r : ℝ)*(R : ℝ) ≤ (P : ℝ)*(R : ℝ) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hr.le) hRp.le
    have h₂ : (P : ℝ)*(R : ℝ) ≤ (T : ℝ) := by
      simpa only [Nat.cast_mul,mul_comm] using (Nat.cast_le.mpr hT : ((R*P : ℕ) : ℝ) ≤ T)
    nlinarith only [mul_le_mul_of_nonneg_right (h₁.trans h₂) hL]
  have hcorr : 4*Real.log K/(j : ℝ) ≤ 4*Real.log K/(R : ℝ) :=
    div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))) hRp hjR
  have hsplit :
      finiteGrowth A ω T+finiteGrowth A ω P-2*finiteGrowth A ω (P+P) =
        (finiteGrowth A ω T-finiteGrowth A ω (j*P))+
        (finiteGrowth A ω (j*P)+finiteGrowth A ω P-2*finiteGrowth A ω (P+P)) := by ring
  rw [hsplit]
  refine (abs_add_le ..).trans ((add_le_add (hLen.trans hratio) (hs.trans (add_le_add le_rfl hcorr))).trans_eq ?_)
  dsimp [L]
  ring

#print axioms finiteGrowth_rounded_short_step

/-- The fixed-approximant window (Bourgain–Jitomirskaya Lemma 7):
iterate on a geometric subsequence, then cover every prescribed end scale
and its double by a final rounded short step. -/
theorem finiteGrowth_short_scale_window (A : JacobiCocycle) (ω : 𝕋)
    (hA : Continuous A) {K : ℝ} (hK : 2 ≤ K)
    (hdet : ∀ φ, ‖(A φ).det‖ = 1) (hAn : ∀ φ, ‖A φ‖ ≤ K)
    {κ c ε : ℝ} (hκ : 0 < κ) (hc : 0 < c) (hc₁ : c ≤ 1)
    {q N R T J : ℕ} (hq : 1 ≤ κ*(q : ℝ)) (hN : q ≤ N) (hN₀ : 0 < N)
    (hR : 2 ≤ R) (hT : R*N ≤ T) (hT₁ : T < R^(J+2)*N)
    (hR₁ : ((2*R^2 : ℕ) : ℝ) ≤ Real.exp (c*κ*(q : ℝ)/2))
    (hε : (22+8*Real.log K)*Real.exp (-c*κ*(q : ℝ)/2) +
        (Real.log (8*K)+5*Real.log K)/(R : ℝ) ≤ ε)
    (hsmall : 2*ε ≤ 10*κ)
    (hmargin : 100*κ+(1+5*(J : ℝ))*ε ≤ 2*finiteGrowth A ω (N+N)-finiteGrowth A ω N)
    (hpos : 100*κ ≤ finiteGrowth A ω N)
    (hflat : (9/10 : ℝ)*finiteGrowth A ω N ≤ finiteGrowth A ω (N+N))
    (hb : ∀ n ≥ N, (μ₀).real (badGrowth A ω n κ) ≤ Real.exp (-c*κ*(q : ℝ))) :
    |finiteGrowth A ω T+finiteGrowth A ω N-2*finiteGrowth A ω (N+N)| ≤ (6+5*(J : ℝ))*ε ∧
    |finiteGrowth A ω (T+T)+finiteGrowth A ω N-2*finiteGrowth A ω (N+N)| ≤ (6+5*(J : ℝ))*ε := by
  let U (n : ℕ) := finiteGrowth A ω n
  let P (i : ℕ) := R^i*N
  let u (i : ℕ) := U (P i)
  let v (i : ℕ) := U (P i+P i)
  have hε₀ : 0 ≤ ε := by
    have hL := Real.log_nonneg (show 1 ≤ K by linarith)
    have hL' := Real.log_nonneg (show 1 ≤ 8*K by linarith)
    exact (by positivity : 0 ≤ (22+8*Real.log K)*Real.exp (-c*κ*(q : ℝ)/2) +
        (Real.log (8*K)+5*Real.log K)/(R : ℝ)).trans hε
  have hPN (i : ℕ) : N ≤ P i :=
    Nat.le_mul_of_pos_left _ (pow_pos (by omega : 0 < R) _)
  have hWP (i t : ℕ) (hlo : R*P i ≤ t) (hhi : t < (2*R^2)*P i)
      (hp : 100*κ ≤ u i) (hf : (9/10 : ℝ)*u i ≤ v i) :
      |U t+u i-2*v i| ≤ ε :=
    (finiteGrowth_rounded_short_step A ω hA hK hdet hAn hκ hc hc₁ hq (hN.trans (hPN i))
      (hN₀.trans_le (hPN i)) hR hlo hhi hR₁ hp hf (fun n hn => hb n ((hPN i).trans hn))).trans hε
  have hPstep (i : ℕ) : P (i+1) = R*P i := by simp only [P,pow_succ',mul_assoc]
  have hStep (i : ℕ) (_ : i < J) (hp : 100*κ ≤ u i) (hf : (9/10 : ℝ)*u i ≤ v i) :
      |u (i+1)+u i-2*v i| ≤ ε ∧ |v (i+1)+u i-2*v i| ≤ ε := by
    have hle : R*P i < (2*R^2)*P i := Nat.mul_lt_mul_of_pos_right (by nlinarith) (hN₀.trans_le (hPN i))
    have hle' : P (i+1)+P (i+1) < (2*R^2)*P i := by
      rw [hPstep,← two_mul,← mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right (by nlinarith) (hN₀.trans_le (hPN i))
    exact ⟨hWP i _ (hPstep i).ge ((hPstep i) ▸ hle) hp hf,
      hWP i _ (by rw [hPstep]; omega) hle' hp hf⟩
  have hu0 : u 0 = U N := by simp [u,P]
  have hv0 : v 0 = U (N+N) := by simp [v,P]
  obtain ⟨hg,hd,hfv⟩ := avalanche_iteration_guard u v hκ hε₀ hsmall
    (by rw [hu0,hv0]; exact hmargin) (hu0.symm ▸ hpos) (by rw [hu0,hv0]; exact hflat) hStep
  obtain ⟨j,hj,hj₁,hj₂⟩ := avalanche_radix_choice hR hN₀ hT hT₁
  have hfinal (t : ℕ) (hlo : R*P j ≤ t) (hhi : t < (2*R^2)*P j) :
      |U t+U N-2*U (N+N)| ≤ (6+5*(J : ℝ))*ε := by
    have h := hWP j t hlo hhi (hg j hj).1 (hg j hj).2
    by_cases hz : j = 0
    · subst j
      rw [hu0,hv0] at h
      exact h.trans (le_mul_of_one_le_left hε₀ (by linarith [Nat.cast_nonneg (α := ℝ) J]))
    · have hD := hd j (by omega) hj
      have hV := hfv j (by omega) hj
      have hF : |2*(v j-u j)| ≤ 4*ε := by
        rw [abs_mul,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        linarith only [hV]
      rw [← hu0,← hv0, show U t+u 0-2*v 0 =
        ((U t+u j-2*v j)+(u j+u 0-2*v 0))+2*(v j-u j) by ring]
      have ha := (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add h hD)) hF)
      exact ha.trans (by
        have hh : (((j-1 : ℕ) : ℝ)) ≤ J := Nat.cast_le.mpr (by omega)
        nlinarith only [mul_le_mul_of_nonneg_right hh hε₀])
  have hupper : T < R^2*P j := hj₂
  have hlo : R*P j ≤ T := hj₁
  have hupper2 : T+T < (2*R^2)*P j := by
    have he := Nat.add_lt_add hupper hupper
    rw [← two_mul (R^2*P j),← mul_assoc] at he
    exact he
  exact ⟨hfinal T hlo (by omega), hfinal (T+T) (by omega) hupper2⟩

#print axioms finiteGrowth_short_scale_window

/-- Include end scales below the fixed radix in the window, retaining their
explicit rounding error. This is used at the last step of the large-gap case. -/
theorem finiteGrowth_short_scale_window_with_remainder (A : JacobiCocycle) (ω : 𝕋)
    (hA : Continuous A) {K : ℝ} (hK : 2 ≤ K)
    (hdet : ∀ φ, ‖(A φ).det‖ = 1) (hAn : ∀ φ, ‖A φ‖ ≤ K)
    {κ c ε : ℝ} (hκ : 0 < κ) (hc : 0 < c) (hc₁ : c ≤ 1)
    {q N R T J : ℕ} (hq : 1 ≤ κ*(q : ℝ)) (hN : q ≤ N) (hN₀ : 0 < N)
    (hR : 2 ≤ R) (hT : 2*N ≤ T) (hT₁ : T < R^(J+2)*N)
    (hR₁ : ((2*R^2 : ℕ) : ℝ) ≤ Real.exp (c*κ*(q : ℝ)/2))
    (hε : (22+8*Real.log K)*Real.exp (-c*κ*(q : ℝ)/2) +
        (Real.log (8*K)+5*Real.log K)/(R : ℝ) ≤ ε)
    (hsmall : 2*ε ≤ 10*κ)
    (hmargin : 100*κ+(1+5*(J : ℝ))*ε ≤ 2*finiteGrowth A ω (N+N)-finiteGrowth A ω N)
    (hpos : 100*κ ≤ finiteGrowth A ω N)
    (hflat : (9/10 : ℝ)*finiteGrowth A ω N ≤ finiteGrowth A ω (N+N))
    (hb : ∀ n ≥ N, (μ₀).real (badGrowth A ω n κ) ≤ Real.exp (-c*κ*(q : ℝ))) :
    let E := (6+5*(J : ℝ))*ε + 2*(Real.log (8*K)+5*Real.log K)*(N : ℝ)/(T : ℝ)
    |finiteGrowth A ω T+finiteGrowth A ω N-2*finiteGrowth A ω (N+N)| ≤ E ∧
    |finiteGrowth A ω (T+T)+finiteGrowth A ω N-2*finiteGrowth A ω (N+N)| ≤ E := by
  dsimp only
  let L := Real.log (8*K)+5*Real.log K
  have hL : 0 ≤ L := by
    dsimp [L]
    exact add_nonneg (Real.log_nonneg (by linarith)) (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith)))
  have hnon : 0 ≤ 2*L*(N : ℝ)/(T : ℝ) := by positivity
  have hε₀ : 0 ≤ ε := (by
    dsimp [L] at hL
    have h := Real.log_nonneg (show 1 ≤ K by linarith)
    positivity : 0 ≤ (22+8*Real.log K)*Real.exp (-c*κ*(q : ℝ)/2)+L/(R : ℝ)).trans hε
  by_cases hh : R*N ≤ T
  · obtain ⟨h₁,h₂⟩ := finiteGrowth_short_scale_window A ω hA hK hdet hAn hκ hc hc₁ hq hN hN₀
      hR hh hT₁ hR₁ hε hsmall hmargin hpos hflat hb
    exact ⟨h₁.trans (le_add_of_nonneg_right hnon),h₂.trans (le_add_of_nonneg_right hnon)⟩
  · let r := T/N
    have hr : 2 ≤ r := (Nat.le_div_iff_mul_le hN₀).mpr hT
    have hrp : 0 < (r : ℝ) := Nat.cast_pos.mpr (by omega)
    have hTp : 0 < (T : ℝ) := Nat.cast_pos.mpr (by omega)
    have hrT : r*N ≤ T := Nat.div_mul_le_self T N
    have hmod : T < (r+1)*N :=
      (Nat.div_lt_iff_lt_mul hN₀).mp (Nat.lt_succ_self r)
    have hu : T+T < (2*R^2)*N := by
      have h₁ := Nat.add_lt_add (lt_of_not_ge hh) (lt_of_not_ge hh)
      have h₂ : R*N+R*N ≤ (2*R^2)*N := by
        rw [← two_mul,← mul_assoc]
        exact Nat.mul_le_mul_right _ (by nlinarith)
      exact h₁.trans_le h₂
    have h₁ := finiteGrowth_rounded_short_step A ω hA hK hdet hAn hκ hc hc₁ hq hN hN₀
      hr hrT (by omega : T < (2*R^2)*N) hR₁ hpos hflat hb
    have h₂ := finiteGrowth_rounded_short_step A ω hA hK hdet hAn hκ hc hc₁ hq hN hN₀
      hr (by omega : r*N ≤ T+T) hu hR₁ hpos hflat hb
    have hratio : L/(r : ℝ) ≤ 2*L*(N : ℝ)/(T : ℝ) := by
      apply (div_le_div_iff₀ hrp hTp).mpr
      have hcast := (Nat.cast_le.mpr hmod.le : (T : ℝ) ≤ ((r+1)*N : ℕ))
      push_cast at hcast
      have hh : (r : ℝ)+1 ≤ 2*(r : ℝ) := by linarith [show (2 : ℝ) ≤ r by exact_mod_cast hr]
      have hn := Nat.cast_nonneg (α := ℝ) N
      have he := hcast.trans (mul_le_mul_of_nonneg_right hh hn)
      nlinarith only [mul_le_mul_of_nonneg_left he hL]
    have hε' : (22+8*Real.log K)*Real.exp (-c*κ*(q : ℝ)/2) ≤ (6+5*(J : ℝ))*ε := by
      have h := le_add_of_nonneg_right (a := (22+8*Real.log K)*Real.exp (-c*κ*(q : ℝ)/2)) (div_nonneg hL (Nat.cast_nonneg (α := ℝ) R))
      exact (h.trans hε).trans (le_mul_of_one_le_left hε₀ (by linarith [Nat.cast_nonneg (α := ℝ) J]))
    exact ⟨h₁.trans (add_le_add hε' hratio),h₂.trans (add_le_add hε' hratio)⟩

#print axioms finiteGrowth_short_scale_window_with_remainder
end ExtendedHarper
