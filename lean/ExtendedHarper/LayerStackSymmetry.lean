import ExtendedHarper.RestoringLayerStack
import ExtendedHarper.Covariance

/-! Symmetries of the layer stack of §2.2: translation along the layers and covariance
under the reversed-phase magnetic translations. -/

noncomputable section
namespace ExtendedHarper

private theorem layerSplits_shift (F : ℤ → Plane) (n : ℕ) (k j : ℤ) :
    restoringLayerSplits n (fun i => F (i+k)) j = restoringLayerSplits n F (j+k) := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    simp only [restoringLayerSplits, restoringLayerSplit, ih]
    rw [show j+1+k = j+k+1 by ring, show j-1+k = j+k-1 by ring]

private theorem layerSplits_map (A : PlaneOperator) (F : ℤ → Plane) (n : ℕ) (j : ℤ) :
    restoringLayerSplits n (fun i => A (F i)) j = A (restoringLayerSplits n F j) := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    simp only [restoringLayerSplits, restoringLayerSplit, ih, map_smul, map_add]

private theorem stackSlice_shift (f : RestoringStack) (k j : ℤ) :
    restoringStackSlice (restoringStackHop 0 0 k f) j = restoringStackSlice f (j+k) := by
  ext p
  simp [restoringStackHop_apply, straightPhase]

/-- The physical restoring stack has ordinary translation symmetry along the layers. -/
theorem restoringStack_layer_commute (α C D x y : ℝ) (k : ℤ) :
    Commute (restoringStackHamiltonian α C D x y) (restoringStackHop 0 0 k) := by
  show restoringStackHamiltonian α C D x y * restoringStackHop 0 0 k =
    restoringStackHop 0 0 k * restoringStackHamiltonian α C D x y
  ext f ⟨p,j⟩
  change restoringStackSlice (restoringStackHamiltonian α C D x y
      (restoringStackHop 0 0 k f)) j p =
    restoringStackSlice (restoringStackHop 0 0 k
      (restoringStackHamiltonian α C D x y f)) j p
  rw [restoringStackHamiltonian_slice, stackSlice_shift, restoringStackHamiltonian_slice]
  have h : restoringStackSlice (restoringStackHop 0 0 k f) =
      fun i => restoringStackSlice f (i+k) := funext (stackSlice_shift f k)
  rw [h]
  simp only [restoringLayerStackApply, layerSplits_shift]

private theorem stackSlice_plane (α : ℝ) (u : Site) (f : RestoringStack) (j : ℤ) :
    restoringStackSlice (restoringStackHop (-α) u 0 f) j =
      magneticHop (-α) u (restoringStackSlice f j) := by
  ext p
  simp only [restoringStackSlice_apply, restoringStackHop_apply, magneticHop_apply, add_zero]

/-- The same stack is covariant under reversed-phase planar magnetic translations. -/
theorem restoringStack_planar_commute (α C D x y : ℝ) (u : Site) :
    Commute (restoringStackHamiltonian α C D x y) (restoringStackHop (-α) u 0) := by
  show restoringStackHamiltonian α C D x y * restoringStackHop (-α) u 0 =
    restoringStackHop (-α) u 0 * restoringStackHamiltonian α C D x y
  ext f ⟨p,j⟩
  change restoringStackSlice (restoringStackHamiltonian α C D x y
      (restoringStackHop (-α) u 0 f)) j p =
    restoringStackSlice (restoringStackHop (-α) u 0
      (restoringStackHamiltonian α C D x y f)) j p
  rw [restoringStackHamiltonian_slice, stackSlice_plane, restoringStackHamiltonian_slice]
  have hl : restoringStackSlice (restoringStackHop (-α) u 0 f) =
      fun i => magneticHop (-α) u (restoringStackSlice f i) :=
    funext (stackSlice_plane α u f)
  rw [hl]
  have hc (r : ℝ) (v : Site) (g : Plane) :
      pairedHop α r v (magneticHop (-α) u g) =
        magneticHop (-α) u (pairedHop α r v g) := by
    have hp : Commute (pairedHop α r v) (magneticHop (-α) u) := by
      rw [pairedHop, magneticHop_adjoint]
      exact ((magneticHop_opposite_commute α v u).add_left
        (magneticHop_opposite_commute α (-v) u)).smul_left (r : ℂ)
    exact congrArg (fun A : PlaneOperator => A g) hp.eq
  simp only [restoringLayerStackApply, layerSplits_map, hc, map_add]

end ExtendedHarper
