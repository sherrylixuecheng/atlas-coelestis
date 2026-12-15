module

public import AsteroidPairs.AngularSpeedWindow

public section

/-!
# Exclusion Windows: a spatially certified force-tube interface

This module turns an *actual time-indexed Lipschitz certificate* and a
uniform force estimate at the initial position into the acceleration and
torque budgets needed by the already proved angular-speed window theorem.

The initial position is fixed, but the force field F t is allowed to
vary with time. A shared Lipschitz constant is only usable when its
domain-specific LipschitzOnWith proof is given for every relevant time.
No optimal Palomar coefficient, no ambient Cartesian/Pi norm coercion,
and no measured asteroid data are silently assumed.

IMPORTANT SCOPE: the trajectory is explicitly assumed to remain in
the certified Euclidean ball throughout the connecting time interval.
This is not yet a first-exit/continuation theorem, and the inclusion
must ultimately be proved from initial conditions and dynamics without
circularly assuming the desired exclusion. There is no new R059.
-/

open Matrix

namespace AsteroidPairs

/-- Compose a concrete Euclidean Lipschitz force-tube certificate with
the angular-speed exclusion theorem.

Let B = A₀ + L*D and Q = ‖q(t₀)‖₂ + D. The certified acceleration bound
along the assumed tube is B and the conservative torque bound is Q*B.
The sufficient angular-momentum gap is

    R * (‖v(t₀)‖₂ + B*T) + (Q*B)*T < ‖q(t₀) × v(t₀)‖₂.

The force-tube premise is explicit. In particular, proving that the
trajectory stays inside the ball remains separate work; a pointwise
spatial Lipschitz certificate cannot by itself guarantee an ODE
lifespan or a priori invariance of the ball. -/
theorem euclidean_excludes_close_of_certified_force_tube
    (F : ℝ → PhysicalVec3 → PhysicalVec3)
    (q v a : ℝ → Vec3)
    (connecting target : Set ℝ)
    (t₀ R D A₀ T : ℝ) (L : NNReal)
    (hR : 0 ≤ R) (hD : 0 ≤ D) (hA₀ : 0 ≤ A₀) (hT : 0 ≤ T)
    (hconvex : Convex ℝ connecting)
    (hq : ∀ t ∈ connecting, HasDerivAt q (v t) t)
    (hv : ∀ t ∈ connecting, HasDerivAt v (a t) t)
    (hmodel : ∀ t ∈ connecting,
      toPhysicalVec3 (a t) = F t (toPhysicalVec3 (q t)))
    (hanchor : ∀ t ∈ connecting,
      ‖F t (toPhysicalVec3 (q t₀))‖ ≤ A₀)
    (hL : ∀ t ∈ connecting,
      LipschitzOnWith L (F t)
        (Metric.closedBall (toPhysicalVec3 (q t₀)) D))
    (htube : ∀ t ∈ connecting,
      dist (toPhysicalVec3 (q t)) (toPhysicalVec3 (q t₀)) ≤ D)
    (ht₀ : t₀ ∈ connecting)
    (htarget : target ⊆ connecting)
    (htime : ∀ t ∈ connecting, ‖t - t₀‖ ≤ T)
    (hgap :
      R * (‖toPhysicalVec3 (v t₀)‖ +
          (A₀ + (L : ℝ) * D) * T) +
        ((‖toPhysicalVec3 (q t₀)‖ + D) *
          (A₀ + (L : ℝ) * D)) * T <
        ‖toPhysicalVec3 (q t₀ ⨯₃ v t₀)‖) :
    ∀ t ∈ target, R < ‖toPhysicalVec3 (q t)‖ := by
  let B : ℝ := A₀ + (L : ℝ) * D
  let Q : ℝ := ‖toPhysicalVec3 (q t₀)‖ + D
  have hB : 0 ≤ B := by
    dsimp [B]
    exact add_nonneg hA₀ (mul_nonneg (NNReal.coe_nonneg L) hD)
  have hQ : 0 ≤ Q := by
    dsimp [Q]
    exact add_nonneg (norm_nonneg _) hD
  have hacc : ∀ t ∈ connecting, ‖toPhysicalVec3 (a t)‖ ≤ B := by
    intro t ht
    have hball :
        toPhysicalVec3 (q t) ∈
          Metric.closedBall (toPhysicalVec3 (q t₀)) D :=
      Metric.mem_closedBall.mpr (htube t ht)
    have hbound :=
      physical_force_norm_le_of_lipschitz
        (F t) (toPhysicalVec3 (q t₀)) (toPhysicalVec3 (q t))
        D A₀ L hD (hanchor t ht) (hL t ht) hball
    calc
      ‖toPhysicalVec3 (a t)‖ =
          ‖F t (toPhysicalVec3 (q t))‖ := by rw [hmodel t ht]
      _ ≤ B := hbound
  have hrad : ∀ t ∈ connecting, ‖toPhysicalVec3 (q t)‖ ≤ Q := by
    intro t ht
    have hdist :
        ‖toPhysicalVec3 (q t) - toPhysicalVec3 (q t₀)‖ ≤ D := by
      simpa only [dist_eq_norm] using (htube t ht)
    have htriangle :
        ‖toPhysicalVec3 (q t)‖ ≤
          ‖toPhysicalVec3 (q t) - toPhysicalVec3 (q t₀)‖ +
            ‖toPhysicalVec3 (q t₀)‖ := by
      calc
        ‖toPhysicalVec3 (q t)‖ =
            ‖(toPhysicalVec3 (q t) - toPhysicalVec3 (q t₀)) +
              toPhysicalVec3 (q t₀)‖ := by rw [sub_add_cancel]
        _ ≤ ‖toPhysicalVec3 (q t) - toPhysicalVec3 (q t₀)‖ +
              ‖toPhysicalVec3 (q t₀)‖ := norm_add_le _ _
    dsimp [Q]
    linarith only [hdist, htriangle]
  have htorque : ∀ t ∈ connecting,
      ‖toPhysicalVec3 (q t ⨯₃ a t)‖ ≤ Q * B := by
    intro t ht
    have hcross := euclidean_cross_norm_le_cartesian (q t) (a t)
    have hproduct :
        ‖toPhysicalVec3 (q t)‖ * ‖toPhysicalVec3 (a t)‖ ≤ Q * B :=
      mul_le_mul (hrad t ht) (hacc t ht) (norm_nonneg _) hQ
    exact le_trans hcross hproduct
  have hK : 0 ≤ Q * B := mul_nonneg hQ hB
  have hgap' :
      R * (‖toPhysicalVec3 (v t₀)‖ + B * T) +
        (Q * B) * T < ‖toPhysicalVec3 (q t₀ ⨯₃ v t₀)‖ := by
    exact hgap
  exact euclidean_excludes_close_from_acceleration_and_torque
    q v a (fun t => q t ⨯₃ a t)
    connecting target t₀ R B (Q * B) T
    hR hB hK hT hconvex hq hv hacc
    (by intro t ht; rfl) htorque
    ht₀ htarget htime hgap'

end AsteroidPairs
