module

public import AsteroidPairs.Noncollision

public section

/-!
# Preparatory Exclusion Windows estimates (not a numbered research result)

These elementary lemmas make the connecting-interval hypotheses explicit.

* A genuine domain-specific Lipschitz certificate and a base-force norm
  bound imply an acceleration envelope on a prescribed closed ball.
  The coefficient L is abstract; there is no imported sharp coefficient.
* A Euclidean acceleration envelope yields a speed envelope from the
  initial velocity, without assuming a separate uniform speed limit.
* That envelope gives a strictly positive distance-threshold exclusion on
  a target window which may be disjoint from the reference epoch, provided
  the entire connecting convex interval is covered.

The final theorem assumes the acceleration envelope along an existing
classical trajectory. The first lemma does NOT by itself remove this
trajectory assumption: a certified force tube and a non-circular first-exit
argument are still needed. These lemmas do not prove a common ODE lifespan,
the energy/angular-momentum guard theorem, an astronomical certificate, or
a new R059. They are deliberately preparatory to that harder work.
-/

namespace AsteroidPairs

/-- Convert an abstract, explicitly certified Euclidean Lipschitz bound
on a fixed closed ball into a force-magnitude bound there. The value
of L is deliberately not instantiated; its Lipschitz certificate is a
real hypothesis and must not be inferred from the existence of L alone. -/
theorem physical_force_norm_le_of_lipschitz
    (F : PhysicalVec3 → PhysicalVec3) (x₀ x : PhysicalVec3)
    (D A₀ : ℝ) (L : NNReal)
    (hD : 0 ≤ D)
    (hF₀ : ‖F x₀‖ ≤ A₀)
    (hL : LipschitzOnWith L F (Metric.closedBall x₀ D))
    (hx : x ∈ Metric.closedBall x₀ D) :
    ‖F x‖ ≤ A₀ + (L : ℝ) * D := by
  have hx₀ : x₀ ∈ Metric.closedBall x₀ D := by
    rw [Metric.mem_closedBall, dist_self]
    exact hD
  have hLx := hL.dist_le_mul x hx x₀ hx₀
  have hdx : dist x x₀ ≤ D := Metric.mem_closedBall.mp hx
  have hLD : (L : ℝ) * dist x x₀ ≤ (L : ℝ) * D :=
    mul_le_mul_of_nonneg_left hdx (NNReal.coe_nonneg L)
  have htriangle : ‖F x‖ ≤ dist (F x) (F x₀) + ‖F x₀‖ := by
    calc
      ‖F x‖ = ‖(F x - F x₀) + F x₀‖ := by
        rw [sub_add_cancel]
      _ ≤ ‖F x - F x₀‖ + ‖F x₀‖ := norm_add_le _ _
      _ = dist (F x) (F x₀) + ‖F x₀‖ := by
        rw [dist_eq_norm]
  linarith only [hF₀, hLx, hLD, htriangle]

/-- The physical Euclidean speed at any time of a convex connecting
interval is bounded by the initial speed plus acceleration magnitude
times elapsed absolute time. No uniform speed bound is assumed. -/
theorem euclidean_speed_le_of_acceleration_bound
    (v a : ℝ → Vec3) (connecting : Set ℝ) (A : ℝ)
    (hconvex : Convex ℝ connecting)
    (hv : ∀ t ∈ connecting, HasDerivAt v (a t) t)
    (ha : ∀ t ∈ connecting, ‖toPhysicalVec3 (a t)‖ ≤ A)
    (t₀ t : ℝ) (ht₀ : t₀ ∈ connecting) (ht : t ∈ connecting) :
    ‖toPhysicalVec3 (v t)‖ ≤
      ‖toPhysicalVec3 (v t₀)‖ + A * ‖t - t₀‖ := by
  have hvariation :=
    euclidean_norm_variation_le v a connecting A
      hconvex hv ha t₀ t ht₀ ht
  have htriangle :
      ‖toPhysicalVec3 (v t)‖ ≤
        ‖toPhysicalVec3 (v t) - toPhysicalVec3 (v t₀)‖ +
          ‖toPhysicalVec3 (v t₀)‖ := by
    calc
      ‖toPhysicalVec3 (v t)‖ =
          ‖(toPhysicalVec3 (v t) - toPhysicalVec3 (v t₀)) +
            toPhysicalVec3 (v t₀)‖ := by
              rw [sub_add_cancel]
      _ ≤ ‖toPhysicalVec3 (v t) - toPhysicalVec3 (v t₀)‖ +
            ‖toPhysicalVec3 (v t₀)‖ := norm_add_le _ _
  linarith only [hvariation, htriangle]

/-- Distance-threshold exclusion on a potentially disjoint target window.

The connecting convex interval contains both the reference epoch and
every time in target. Acceleration is bounded on the *whole connecting*
interval, never only on the remote target window. This is a preliminary
kinematic consequence of the second derivative bound, not yet the
physical guard-barrier/continuation theorem. -/
theorem euclidean_excludes_close_on_subwindow_of_acceleration_bound
    (q v a : ℝ → Vec3)
    (connecting target : Set ℝ) (t₀ A T R : ℝ)
    (hconvex : Convex ℝ connecting)
    (hq : ∀ t ∈ connecting, HasDerivAt q (v t) t)
    (hv : ∀ t ∈ connecting, HasDerivAt v (a t) t)
    (ha : ∀ t ∈ connecting, ‖toPhysicalVec3 (a t)‖ ≤ A)
    (hA : 0 ≤ A) (hT : 0 ≤ T)
    (ht₀ : t₀ ∈ connecting)
    (htarget : target ⊆ connecting)
    (htime : ∀ t ∈ connecting, ‖t - t₀‖ ≤ T)
    (hgap :
      R + (‖toPhysicalVec3 (v t₀)‖ + A * T) * T <
        ‖toPhysicalVec3 (q t₀)‖) :
    ∀ t ∈ target, R < ‖toPhysicalVec3 (q t)‖ := by
  let V : ℝ := ‖toPhysicalVec3 (v t₀)‖ + A * T
  have hV : 0 ≤ V := by
    dsimp [V]
    exact add_nonneg (norm_nonneg _) (mul_nonneg hA hT)
  have hspeed : ∀ s ∈ connecting, ‖toPhysicalVec3 (v s)‖ ≤ V := by
    intro s hs
    have hsbound :=
      euclidean_speed_le_of_acceleration_bound
        v a connecting A hconvex hv ha t₀ s ht₀ hs
    have hbudget : A * ‖s - t₀‖ ≤ A * T :=
      mul_le_mul_of_nonneg_left (htime s hs) hA
    dsimp [V]
    linarith only [hsbound, hbudget]
  have hgapV :
      R + V * T < ‖toPhysicalVec3 (q t₀)‖ := by
    exact hgap
  intro t ht
  have htc : t ∈ connecting := htarget ht
  have hlower :=
    euclidean_separation_lower_bound q v connecting V
      hconvex hq hspeed t₀ t ht₀ htc
  have hbudget : V * ‖t - t₀‖ ≤ V * T :=
    mul_le_mul_of_nonneg_left (htime t htc) hV
  linarith only [hlower, hbudget, hgapV]

end AsteroidPairs
