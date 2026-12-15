module

public import AsteroidPairs.ExclusionWindowPrelude
public import AsteroidPairs.EffectivePotentialGuard

public section

/-!
# Exclusion Windows: acceleration-and-torque certificate (preparatory)

A Euclidean acceleration bound derives a speed bound from the initial
velocity. Combining it with a *differential* angular-momentum/torque
bound yields exclusion of an entire target time-window, potentially
disjoint from the initial epoch.

Unlike a statement about RelativeState, the theorem below does not
assume q(t) ≠ 0 on the target or connecting interval. The differential and torque
hypotheses refer directly to Cartesian paths and the identity q × a = torque.
They must ultimately be discharged from a physical trajectory model.

It is deliberately conditional: both the acceleration and torque
envelopes are required along the *whole connecting interval*. No
uniform speed bound is assumed. The future work is to derive those
envelopes up to a first crossing from certified guarded-force bounds
and to prove adequate ODE continuation. This is not a new numbered
research result, an observational application, or a use of Palomar's
optional sharp coefficient.
-/

open Matrix

namespace AsteroidPairs

/-- A non-circular, path-level Euclidean exclusion window derived from
acceleration and torque envelopes rather than an assumed speed cap.

The acceleration bound gives
  ‖v(t)‖₂ ≤ ‖v(t₀)‖₂ + A * T,
while the angular-momentum derivative bound gives
  ‖h(t) - h(t₀)‖₂ ≤ K * T.
Their combination rules out ‖q(t)‖₂ ≤ R whenever

  R * (‖v(t₀)‖₂ + A*T) + K*T < ‖q(t₀) × v(t₀)‖₂.

The time set connecting includes the reference epoch and every time
in the possibly disjoint target. Neither a uniform speed bound nor
noncollision is assumed in this theorem. -/
theorem euclidean_excludes_close_from_acceleration_and_torque
    (q v a torque : ℝ → Vec3)
    (connecting target : Set ℝ)
    (t₀ R A K T : ℝ)
    (hR : 0 ≤ R) (hA : 0 ≤ A) (hK : 0 ≤ K) (hT : 0 ≤ T)
    (hconvex : Convex ℝ connecting)
    (hq : ∀ t ∈ connecting, HasDerivAt q (v t) t)
    (hv : ∀ t ∈ connecting, HasDerivAt v (a t) t)
    (ha : ∀ t ∈ connecting, ‖toPhysicalVec3 (a t)‖ ≤ A)
    (hcross : ∀ t ∈ connecting, q t ⨯₃ a t = torque t)
    (htorque : ∀ t ∈ connecting,
      ‖toPhysicalVec3 (torque t)‖ ≤ K)
    (ht₀ : t₀ ∈ connecting)
    (htarget : target ⊆ connecting)
    (htime : ∀ t ∈ connecting, ‖t - t₀‖ ≤ T)
    (hgap :
      R * (‖toPhysicalVec3 (v t₀)‖ + A * T) + K * T <
        ‖toPhysicalVec3 (q t₀ ⨯₃ v t₀)‖) :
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
  have hangular : ∀ t ∈ connecting,
      HasDerivAt (fun s => q s ⨯₃ v s) (torque t) t := by
    intro t ht
    have hder :=
      hasDerivAt_crossProduct q v (v t) (a t) t
        (hq t ht) (hv t ht)
    simpa only [cross_self, zero_add, hcross t ht] using hder
  have hvariation : ∀ s ∈ connecting,
      ‖toPhysicalVec3 (q t₀ ⨯₃ v t₀) -
        toPhysicalVec3 (q s ⨯₃ v s)‖ ≤ K * T := by
    intro s hs
    have hvar :=
      euclidean_norm_variation_le
        (fun τ => q τ ⨯₃ v τ) torque connecting K
        hconvex hangular htorque t₀ s ht₀ hs
    calc
      ‖toPhysicalVec3 (q t₀ ⨯₃ v t₀) -
          toPhysicalVec3 (q s ⨯₃ v s)‖ =
          ‖toPhysicalVec3 (q s ⨯₃ v s) -
            toPhysicalVec3 (q t₀ ⨯₃ v t₀)‖ :=
        norm_sub_rev _ _
      _ ≤ K * ‖s - t₀‖ := hvar
      _ ≤ K * T :=
        mul_le_mul_of_nonneg_left (htime s hs) hK
  have hgapV :
      R * V + K * T < ‖toPhysicalVec3 (q t₀ ⨯₃ v t₀)‖ := by
    exact hgap
  have hnoclose :=
    euclidean_no_close_slow_from_angular_budget
      q v connecting t₀ R V
      (‖toPhysicalVec3 (q t₀ ⨯₃ v t₀)‖)
      (K * T) hR hV (le_refl _)
      hvariation hgapV
  intro t ht
  have htc : t ∈ connecting := htarget ht
  by_contra hnot
  have hclose : ‖toPhysicalVec3 (q t)‖ ≤ R :=
    le_of_not_gt hnot
  exact hnoclose t htc ⟨hclose, hspeed t htc⟩

end AsteroidPairs
