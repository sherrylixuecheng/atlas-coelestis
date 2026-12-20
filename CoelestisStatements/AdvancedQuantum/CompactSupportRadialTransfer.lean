import Mathlib

/-!
# QA-07 · Global radial propagation across constant-potential layers

The two-component radial state is propagated exactly on each constant
layer by a transfer exponential. Arbitrarily many layers may be composed:
the evolving fundamental matrix obeys the differential equation on each
open layer and takes the prescribed accumulated value at its interfaces.
Transfer maps are invertible for complex wave number, including zero.
This constructs interval solutions for step potentials, before the
general short-range Levinson winding argument.
-/

set_option autoImplicit false
open NormedSpace
open scoped Matrix Matrix.Norms.Operator

namespace Coelestis.AdvancedQuantum

/-- First-order generator for the radial equation u'' = (V-k²)u. -/
def radialTransferGenerator (V k : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; V - k ^ 2, 0]

/-- Transfer through a constant layer of signed length x. -/
noncomputable def radialLayerTransfer (V k : ℂ) (x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  exp (x • radialTransferGenerator V k)

/-- Propagation over two lengths in the same potential equals transfer over their sum. -/
theorem radial_layer_transfer_add (V k : ℂ) (x y : ℝ) :
    radialLayerTransfer V k (x + y) = radialLayerTransfer V k x * radialLayerTransfer V k y := by
  unfold radialLayerTransfer
  rw [add_smul]
  exact exp_add_of_commute (((Commute.refl (radialTransferGenerator V k)).smul_left x).smul_right y)

/-- Transfer never loses boundary data, including at zero wave number. -/
theorem radial_layer_transfer_inverse (V k : ℂ) (x : ℝ) :
    radialLayerTransfer V k (-x) * radialLayerTransfer V k x = 1 := by
  rw [← radial_layer_transfer_add, neg_add_cancel]
  simp [radialLayerTransfer]

/-- Fundamental matrix at the right endpoint of successively joined layers. -/
noncomputable def radialLayerProduct (k : ℂ) : List (ℂ × ℝ) → Matrix (Fin 2) (Fin 2) ℂ
  | [] => 1
  | layer :: rest => radialLayerTransfer layer.1 k layer.2 * radialLayerProduct k rest

/-- On any next layer the propagated state solves the radial system and agrees
with the previously accumulated transfer at the left interface. -/
theorem radial_layer_propagation (k V : ℂ) (layers : List (ℂ × ℝ)) :
    (radialLayerTransfer V k 0 * radialLayerProduct k layers = radialLayerProduct k layers) ∧
    (∀ x : ℝ, HasDerivAt (fun r => radialLayerTransfer V k r * radialLayerProduct k layers)
      (radialTransferGenerator V k * (radialLayerTransfer V k x * radialLayerProduct k layers)) x) := by
  constructor
  · simp [radialLayerTransfer]
  · intro x
    simpa only [radialLayerTransfer, mul_assoc] using!
      (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (radialTransferGenerator V k) x).mul_const
        (radialLayerProduct k layers)

/-- A nonzero initial column cannot disappear at an interface. -/
theorem radial_layer_column_ne_zero (V k : ℂ) (x : ℝ) (u : Fin 2 → ℂ) (hu : u ≠ 0) :
    radialLayerTransfer V k x *ᵥ u ≠ 0 := by
  intro h
  have h' := congrArg (fun v => radialLayerTransfer V k (-x) *ᵥ v) h
  apply hu
  simpa only [Matrix.mulVec_mulVec, radial_layer_transfer_inverse, Matrix.one_mulVec,
    Matrix.mulVec_zero] using h'

/-- Every interface in a finite step profile preserves nonzero regular initial data. -/
theorem radial_layer_product_ne_zero (k : ℂ) (layers : List (ℂ × ℝ))
    (u : Fin 2 → ℂ) (hu : u ≠ 0) :
    radialLayerProduct k layers *ᵥ u ≠ 0 := by
  induction layers with
  | nil => simpa only [radialLayerProduct, Matrix.one_mulVec] using hu
  | cons layer tail ih =>
    rw [radialLayerProduct, ← Matrix.mulVec_mulVec]
    exact radial_layer_column_ne_zero layer.1 k layer.2 _ ih

end Coelestis.AdvancedQuantum
