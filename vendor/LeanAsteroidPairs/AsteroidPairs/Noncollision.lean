module

public import AsteroidPairs.AdmissibleMotion

public section

/-!
# M001: Euclidean short-time noncollision certificates

This module makes the noncollision domain of the relative Newtonian
acceleration quantitative. A differentiable relative position whose
Euclidean speed is uniformly bounded cannot travel farther than the
speed budget over a convex time window. A positive initial separation
margin therefore excludes a collision on the entire window.

This is an a priori safety certificate for a trajectory *if one exists*.
It does not prove existence, uniqueness, global continuation, or an
observationally justified velocity envelope. Importantly the first
two results do NOT presuppose noncollision.
-/

namespace AsteroidPairs

/-- Euclidean reverse-triangle displacement estimate for an arbitrary
differentiable Cartesian path; no noncollision premise is used. -/
theorem euclidean_separation_lower_bound
    (q v : ℝ → Vec3) (window : Set ℝ) (V : ℝ)
    (hconvex : Convex ℝ window)
    (hq : ∀ t ∈ window, HasDerivAt q (v t) t)
    (hspeed : ∀ t ∈ window, ‖toPhysicalVec3 (v t)‖ ≤ V)
    (t₀ t : ℝ) (ht₀ : t₀ ∈ window) (ht : t ∈ window) :
    ‖toPhysicalVec3 (q t₀)‖ - V * ‖t - t₀‖ ≤
      ‖toPhysicalVec3 (q t)‖ := by
  have hvar := euclidean_norm_variation_le
    q v window V hconvex hq hspeed t₀ t ht₀ ht
  have hrev :
      ‖toPhysicalVec3 (q t₀) - toPhysicalVec3 (q t)‖ ≤
        V * ‖t - t₀‖ := by
    calc
      ‖toPhysicalVec3 (q t₀) - toPhysicalVec3 (q t)‖ =
        ‖toPhysicalVec3 (q t) - toPhysicalVec3 (q t₀)‖ := norm_sub_rev _ _
      _ ≤ V * ‖t - t₀‖ := hvar
  have htriangle :
      ‖toPhysicalVec3 (q t₀)‖ ≤
        ‖toPhysicalVec3 (q t₀) - toPhysicalVec3 (q t)‖ +
          ‖toPhysicalVec3 (q t)‖ := by
    calc
      ‖toPhysicalVec3 (q t₀)‖ =
        ‖(toPhysicalVec3 (q t₀) - toPhysicalVec3 (q t)) +
          toPhysicalVec3 (q t)‖ := by rw [sub_add_cancel]
      _ ≤ ‖toPhysicalVec3 (q t₀) - toPhysicalVec3 (q t)‖ +
            ‖toPhysicalVec3 (q t)‖ := norm_add_le _ _
  linarith only [hrev, htriangle]

/-- R017: a strict Euclidean separation-versus-speed margin excludes
collision on a whole convex time window. Unlike the `RelativeMotion`
structure, the hypotheses do not already require noncollision. -/
theorem euclidean_noncollision_of_speed_gap
    (q v : ℝ → Vec3) (window : Set ℝ) (t₀ : ℝ)
    (V T : ℝ)
    (hconvex : Convex ℝ window)
    (hq : ∀ t ∈ window, HasDerivAt q (v t) t)
    (hspeed : ∀ t ∈ window, ‖toPhysicalVec3 (v t)‖ ≤ V)
    (hV : 0 ≤ V)
    (ht₀ : t₀ ∈ window)
    (htime : ∀ t ∈ window, ‖t - t₀‖ ≤ T)
    (hgap : V * T < ‖toPhysicalVec3 (q t₀)‖) :
    ∀ t ∈ window, q t ≠ 0 := by
  intro t ht
  have hlower := euclidean_separation_lower_bound
    q v window V hconvex hq hspeed t₀ t ht₀ ht
  have hbudget : V * ‖t - t₀‖ ≤ V * T :=
    mul_le_mul_of_nonneg_left (htime t ht) hV
  have hpositive : 0 < ‖toPhysicalVec3 (q t)‖ := by
    linarith only [hlower, hbudget, hgap]
  intro hzero
  have hzero_norm : ‖toPhysicalVec3 (q t)‖ = 0 := by
    rw [hzero, toPhysicalVec3_zero, norm_zero]
  linarith only [hpositive, hzero_norm]

/-- Assemble a noncolliding `RelativeMotion` from an independently
derived speed-margin certificate and the remaining conditional ODE
derivative assumption. This provides a safe interface for R016 without
asking callers to assume noncollision throughout the window.

The `hacc` hypothesis assumes a velocity derivative with the model
acceleration wherever the position is nonzero; it does not assert
existence of a trajectory meeting these assumptions. -/
def RelativeMotion.of_euclidean_speed_gap
    (p : RelativeModel) (window : Set ℝ)
    (q v : ℝ → Vec3) (t₀ : ℝ) (V T : ℝ)
    (hconvex : Convex ℝ window)
    (hq : ∀ t ∈ window, HasDerivAt q (v t) t)
    (hspeed : ∀ t ∈ window, ‖toPhysicalVec3 (v t)‖ ≤ V)
    (hV : 0 ≤ V)
    (ht₀ : t₀ ∈ window)
    (htime : ∀ t ∈ window, ‖t - t₀‖ ≤ T)
    (hgap : V * T < ‖toPhysicalVec3 (q t₀)‖)
    (hacc : ∀ (t : ℝ) (_ht : t ∈ window) (hne : q t ≠ 0),
      HasDerivAt v
        (p.acceleration t {
          separation := q t
          velocity := v t
          separation_ne_zero := hne
        }) t) :
    RelativeMotion p window := by
  let hnc := euclidean_noncollision_of_speed_gap
    q v window t₀ V T hconvex hq hspeed hV ht₀ htime hgap
  exact {
    position := q
    velocity := v
    noncollision := hnc
    position_hasDerivAt := hq
    velocity_hasDerivAt := by
      intro t ht
      exact hacc t ht (hnc t ht)
  }

end AsteroidPairs
