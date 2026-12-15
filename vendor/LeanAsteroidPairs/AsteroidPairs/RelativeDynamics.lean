module

public import Mathlib

public section

/-!
# Three-dimensional relative asteroid dynamics: central-gravity torque cancellation

This module specifies a mathematical relative-acceleration model with
mutual Newtonian gravity, a generic external tidal field, and two
time-dependent vector-valued non-gravitational accelerations.

This module proves identities *of the acceleration field*. R008/R016
subsequently connect them to angular-momentum derivatives along coherent
ODE trajectories; R018 establishes local solution existence under
Picard–Lindelöf hypotheses. This module itself proves no existence or
physical ephemeris assumptions.
-/

open Matrix

namespace AsteroidPairs

/-- Three Cartesian coordinates, represented as real functions on Fin 3. -/
abbrev Vec3 := Fin 3 → ℝ

/-- The Euclidean radius of a displacement vector (NOT the Pi/sup norm). -/
noncomputable def euclideanRadius (q : Vec3) : ℝ :=
  Real.sqrt (q (Fin.castSucc (Fin.castSucc (Fin.last 0))) ^ 2 +
    q (Fin.castSucc (Fin.last 1)) ^ 2 +
    q (Fin.last 2) ^ 2)

/-- Explicit Euclidean radius formula, made available to downstream modules
without exposing the entire definition across the module boundary. -/
theorem euclideanRadius_eq_coordinates (q : Vec3) :
    euclideanRadius q = Real.sqrt (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2) := by
  rfl

/-- A noncolliding relative state, with relative position and velocity. -/
structure RelativeState where
  separation : Vec3
  velocity : Vec3
  separation_ne_zero : separation ≠ 0

/-- Physical parameters and external differential accelerations.
The tidal field can depend on time and relative position.
The NG terms are arbitrary time-dependent vectors at this stage. -/
structure RelativeModel where
  gravitationalConstant : ℝ
  firstMass : ℝ
  secondMass : ℝ
  gravitationalConstant_nonneg : 0 ≤ gravitationalConstant
  firstMass_nonneg : 0 ≤ firstMass
  secondMass_nonneg : 0 ≤ secondMass
  tidal : ℝ → Vec3 → Vec3
  ngFirst : ℝ → Vec3
  ngSecond : ℝ → Vec3

/-- Mutual Newtonian relative acceleration, in the nonsingular
domain used by RelativeState. -/
noncomputable def RelativeModel.centralAcceleration
    (p : RelativeModel) (s : RelativeState) : Vec3 :=
  (-(p.gravitationalConstant * (p.firstMass + p.secondMass)) /
      (euclideanRadius s.separation) ^ 3) • s.separation

/-- Public scalar-multiple expression for the actual relative model's
Newtonian central acceleration, used to link it to Euclidean analysis. -/
theorem RelativeModel.centralAcceleration_eq_formula
    (p : RelativeModel) (s : RelativeState) :
    p.centralAcceleration s =
      (-(p.gravitationalConstant * (p.firstMass + p.secondMass)) /
        (euclideanRadius s.separation) ^ 3) • s.separation := by
  rfl

/-- Relative equation's right-hand side:
central mutual gravity + external differential gravity + differential NG force. -/
noncomputable def RelativeModel.acceleration
    (p : RelativeModel) (t : ℝ) (s : RelativeState) : Vec3 :=
  p.centralAcceleration s + p.tidal t s.separation +
    (p.ngSecond t - p.ngFirst t)

/-- Public equation for the three acceleration contributions. The NG
histories depend on time but **not** on relative position or velocity. -/
theorem RelativeModel.acceleration_eq_components
    (p : RelativeModel) (t : ℝ) (s : RelativeState) :
    p.acceleration t s =
      p.centralAcceleration s + p.tidal t s.separation +
        (p.ngSecond t - p.ngFirst t) := by
  rfl

/-- Mutual Newtonian gravity contributes no torque about the relative origin.
This holds for any mass parameters; no small-perturbation approximation. -/
theorem central_gravity_torque_zero
    (q : Fin 3 → ℝ) (G m1 m2 r : ℝ) :
    q ⨯₃ ((-(G * (m1 + m2)) / r ^ 3) • q) = 0 := by
  rw [map_smul, cross_self, smul_zero]

/-- Pointwise torque of the relative acceleration is precisely the torque of
the external tidal and differential non-gravitational accelerations. -/
theorem relative_torque_cancels_gravity
    (q tidal nongrav : Fin 3 → ℝ) (G m1 m2 r : ℝ) :
    q ⨯₃ (((-(G * (m1 + m2)) / r ^ 3) • q) + tidal + nongrav) =
      q ⨯₃ tidal + q ⨯₃ nongrav := by
  simp only [map_add, map_smul, cross_self, smul_zero, zero_add]

/-- The geometric Newtonian acceleration term in the physical model is
central and thus contributes zero relative torque. -/
theorem RelativeModel.centralAcceleration_torque_zero
    (p : RelativeModel) (s : RelativeState) :
    s.separation ⨯₃ (p.centralAcceleration s) = 0 := by
  exact central_gravity_torque_zero s.separation p.gravitationalConstant
    p.firstMass p.secondMass (euclideanRadius s.separation)

/-- Physically parameterized version: only external differential forces
contribute to instantaneous torque in the acceleration field. -/
theorem RelativeModel.acceleration_torque
    (p : RelativeModel) (t : ℝ) (s : RelativeState) :
    s.separation ⨯₃ (p.acceleration t s) =
      s.separation ⨯₃ (p.tidal t s.separation) +
        s.separation ⨯₃ (p.ngSecond t - p.ngFirst t) := by
  exact relative_torque_cancels_gravity s.separation
    (p.tidal t s.separation) (p.ngSecond t - p.ngFirst t)
    p.gravitationalConstant p.firstMass p.secondMass
    (euclideanRadius s.separation)

end AsteroidPairs
