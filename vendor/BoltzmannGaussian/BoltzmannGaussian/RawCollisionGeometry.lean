import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# Three-dimensional reflection collision geometry

This module begins the raw Grad-cutoff chain at the collision map itself.  It
defines the reflection parametrization, proves momentum and kinetic-energy
conservation, and derives invariance of the centered Maxwellian product.  These
are direct kernel-checked identities rather than imported collision-kernel
facts.
-/

open Set Metric

noncomputable section

namespace BoltzmannGaussian

/-- Three-dimensional Euclidean velocity space. -/
abbrev Velocity3 := EuclideanSpace ℝ (Fin 3)

/-- Canonical Borel measurable structure used by every raw velocity integral.
The elevated priority keeps later generic `PiLp` imports from selecting a
definitionally different measurable structure for the same abbreviation. -/
instance (priority := 2000) velocity3MeasurableSpace : MeasurableSpace Velocity3 :=
  borel Velocity3

instance (priority := 2000) velocity3BorelSpace : BorelSpace Velocity3 := ⟨rfl⟩

/-- Unit collision directions. -/
abbrev Direction3 := sphere (0 : Velocity3) 1

/-- Reflection displacement in the collision direction. -/
def collisionShift (v vstar : Velocity3) (ω : Direction3) : Velocity3 :=
  inner ℝ (vstar - v) (ω : Velocity3) • (ω : Velocity3)

/-- Post-collisional velocity in the reflection parametrization. -/
def postVelocity (v vstar : Velocity3) (ω : Direction3) : Velocity3 :=
  v + collisionShift v vstar ω

/-- Post-collisional partner velocity in the reflection parametrization. -/
def postPartnerVelocity (v vstar : Velocity3) (ω : Direction3) : Velocity3 :=
  vstar - collisionShift v vstar ω

@[simp] theorem direction3_norm (ω : Direction3) : ‖(ω : Velocity3)‖ = 1 := by
  exact mem_sphere_zero_iff_norm.mp ω.property

/-- Reflection collisions conserve momentum. -/
theorem postVelocity_add_postPartnerVelocity (v vstar : Velocity3) (ω : Direction3) :
    postVelocity v vstar ω + postPartnerVelocity v vstar ω = v + vstar := by
  simp [postVelocity, postPartnerVelocity]

/-- Reflection collisions conserve the sum of squared speeds. -/
theorem postVelocity_energy (v vstar : Velocity3) (ω : Direction3) :
    ‖postVelocity v vstar ω‖ ^ 2 + ‖postPartnerVelocity v vstar ω‖ ^ 2 =
      ‖v‖ ^ 2 + ‖vstar‖ ^ 2 := by
  let a : ℝ := inner ℝ (vstar - v) (ω : Velocity3)
  have hω : ‖(ω : Velocity3)‖ ^ 2 = 1 := by rw [direction3_norm]; norm_num
  have ha : inner ℝ vstar (ω : Velocity3) - inner ℝ v (ω : Velocity3) = a := by
    simp [a, inner_sub_left]
  rw [show postVelocity v vstar ω = v + a • (ω : Velocity3) by rfl]
  rw [show postPartnerVelocity v vstar ω = vstar - a • (ω : Velocity3) by rfl]
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, direction3_norm]
  simp only [Real.norm_eq_abs, real_inner_smul_right, mul_one]
  rw [sq_abs]
  have hamul := congrArg (fun x : ℝ => a * x) ha
  ring_nf at hamul ⊢
  linarith

/-- Velocity-dependent part of the normalized centered Maxwellian exponent. -/
noncomputable def centeredMaxwellianExponent (v : Velocity3) : ℝ := -‖v‖ ^ 2 / 2

/-- The sum of centered Maxwellian exponents is collision invariant. -/
theorem centeredMaxwellianExponent_pair_invariant
    (v vstar : Velocity3) (ω : Direction3) :
    centeredMaxwellianExponent (postVelocity v vstar ω) +
      centeredMaxwellianExponent (postPartnerVelocity v vstar ω) =
    centeredMaxwellianExponent v + centeredMaxwellianExponent vstar := by
  unfold centeredMaxwellianExponent
  have henergy := postVelocity_energy v vstar ω
  nlinarith

/-- Centered unit-temperature Maxwellian without its constant prefactor. -/
noncomputable def centeredMaxwellian (v : Velocity3) : ℝ :=
  Real.exp (centeredMaxwellianExponent v)

/-- The centered Maxwellian product is exactly invariant under collision. -/
theorem centeredMaxwellian_product_invariant
    (v vstar : Velocity3) (ω : Direction3) :
    centeredMaxwellian (postVelocity v vstar ω) *
      centeredMaxwellian (postPartnerVelocity v vstar ω) =
    centeredMaxwellian v * centeredMaxwellian vstar := by
  simp only [centeredMaxwellian, ← Real.exp_add]
  rw [centeredMaxwellianExponent_pair_invariant]

end BoltzmannGaussian
