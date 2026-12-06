import ExtendedHarper.Operator

/-! The change of gauge in §2.1, lines 94–101. Multiplication by
exp(i π α n m) intertwines the straight Landau hops and the symmetric
hops used for the site trace. -/

noncomputable section

namespace ExtendedHarper

def intMagneticPhase (α : ℝ) (k : ℤ) : ℂ :=
  Complex.exp ((Real.pi : ℂ) * (α : ℂ) * (k : ℂ) * Complex.I)

theorem intMagneticPhase_norm (α : ℝ) (k : ℤ) : ‖intMagneticPhase α k‖ = 1 := by
  rw [intMagneticPhase, Complex.norm_exp]
  simp [Complex.mul_re, Complex.mul_im]

theorem intMagneticPhase_add (α : ℝ) (k l : ℤ) :
    intMagneticPhase α (k+l) = intMagneticPhase α k * intMagneticPhase α l := by
  unfold intMagneticPhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

def gaugeExponent (p : Site) : ℤ := p.1*p.2

def landauExponent (v p : Site) : ℤ := 2*p.1*v.2+v.1*v.2

def landauGauge (α : ℝ) : PlaneOperator :=
  (twistedShiftLinear (Equiv.refl Site) (fun p => intMagneticPhase α (gaugeExponent p))
    (fun p => intMagneticPhase_norm α (gaugeExponent p))).mkContinuous 1
    (by intro f; rw [twistedShiftLinear_norm, one_mul])

def landauHop (α : ℝ) (v : Site) : PlaneOperator :=
  (twistedShiftLinear (translation v) (fun p => intMagneticPhase α (landauExponent v p))
    (fun p => intMagneticPhase_norm α (landauExponent v p))).mkContinuous 1
    (by intro f; rw [twistedShiftLinear_norm, one_mul])

@[simp] theorem landauGauge_apply (α : ℝ) (f : Plane) (p : Site) :
    landauGauge α f p = intMagneticPhase α (gaugeExponent p)*f p := rfl

@[simp] theorem landauHop_apply (α : ℝ) (v : Site) (f : Plane) (p : Site) :
    landauHop α v f p = intMagneticPhase α (landauExponent v p)*f (p+v) := rfl

theorem landau_hop_phase_coboundary (v p : Site) :
    gaugeExponent p + landauExponent v p = determinant p v + gaugeExponent (p+v) := by
  simp only [gaugeExponent, landauExponent, determinant, Prod.fst_add, Prod.snd_add]
  ring

theorem landauGauge_intertwines (α : ℝ) (v : Site) :
    landauGauge α * landauHop α v = magneticHop α v * landauGauge α := by
  ext f p
  change landauGauge α (landauHop α v f) p = magneticHop α v (landauGauge α f) p
  simp only [landauGauge_apply, landauHop_apply, magneticHop_apply]
  rw [show straightPhase α v p = intMagneticPhase α (determinant p v) from rfl]
  rw [← mul_assoc, ← intMagneticPhase_add, ← mul_assoc, ← intMagneticPhase_add,
    landau_hop_phase_coboundary]

theorem landauGauge_origin (α : ℝ) : landauGauge α origin = origin := by
  ext p
  rw [landauGauge_apply]
  by_cases hp : p = 0
  · subst p
    simp [gaugeExponent, intMagneticPhase]
  · change p ≠ (0,0) at hp
    have ho : origin p = 0 := by
      simp [origin, hp]
    rw [ho, mul_zero]

#print axioms landauGauge_intertwines


theorem landauGauge_inverse (α : ℝ) : landauGauge (-α) * landauGauge α = 1 := by
  ext f p
  change landauGauge (-α) (landauGauge α f) p = f p
  rw [landauGauge_apply, landauGauge_apply, ← mul_assoc]
  have hl : intMagneticPhase (-α) (gaugeExponent p) * intMagneticPhase α (gaugeExponent p) = 1 := by
    unfold intMagneticPhase
    rw [← Complex.exp_add, show (Real.pi : ℂ) * ((-α : ℝ) : ℂ) * (gaugeExponent p : ℂ) * Complex.I
        + (Real.pi : ℂ)*(α : ℂ)*(gaugeExponent p : ℂ)*Complex.I = 0 by push_cast; ring,
      Complex.exp_zero]
  rw [hl, one_mul]

theorem landauGauge_isUnit (α : ℝ) : IsUnit (landauGauge α) :=
  Units.isUnit ⟨landauGauge α, landauGauge (-α),
    by simpa using landauGauge_inverse (-α), landauGauge_inverse α⟩

theorem landauEastNorth (α : ℝ) :
    landauHop α (1,0) * landauHop α (0,1) =
      intMagneticPhase α 2 • (landauHop α (0,1) * landauHop α (1,0)) := by
  ext f p
  change landauHop α (1,0) (landauHop α (0,1) f) p =
    intMagneticPhase α 2 * landauHop α (0,1) (landauHop α (1,0) f) p
  simp only [landauHop_apply, landauExponent, Prod.fst_add,
    mul_zero, mul_one, add_zero]
  have h : p+(1,0)+(0,1) = p+(0,1)+(1,0) := by abel
  rw [h]
  have h0 : intMagneticPhase α 0 = 1 := by simp [intMagneticPhase]
  rw [h0, one_mul, one_mul, ← mul_assoc, ← intMagneticPhase_add]
  congr 2
  ring

#print axioms landauEastNorth

end ExtendedHarper
