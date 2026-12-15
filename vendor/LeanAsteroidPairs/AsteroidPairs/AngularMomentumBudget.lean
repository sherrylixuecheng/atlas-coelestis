module

public import AsteroidPairs.AngularMomentumEvolution

public section

/-!
# Rigorous variation bounds from torque derivative bounds

The first theorem applies a formal mean-value inequality to time-dependent
3D vectors: a uniform derivative bound on a convex time set implies a
uniform Lipschitz variation estimate. The second theorem instantiates this
for the relative angular momentum of two asteroids, provided the actual
trajectory and its force bounds satisfy explicitly stated hypotheses.

No claim is made that real observational data imply the bound K, nor that
these algebraic facts are novel.
-/

open Matrix

namespace AsteroidPairs

/-- A convex-window uniform time-derivative bound implies a variation
bound for a vector-valued function. This uses the norm on Fin 3 → ℝ. -/
theorem norm_variation_le_of_bounded_derivative
    (H torque : ℝ → Fin 3 → ℝ) (window : Set ℝ) (K : ℝ)
    (hconvex : Convex ℝ window)
    (hder : ∀ t ∈ window, HasDerivAt H (torque t) t)
    (hbound : ∀ t ∈ window, ‖torque t‖ ≤ K)
    (t₀ t : ℝ) (ht₀ : t₀ ∈ window) (ht : t ∈ window) :
    ‖H t - H t₀‖ ≤ K * ‖t - t₀‖ := by
  exact hconvex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx => (hder x hx).hasDerivWithinAt)
    hbound ht₀ ht

/-- A *rigorous time-window angular-momentum budget* under an explicit
torque norm bound, for any family of differentiable relative trajectories
satisfying the model at every time.

The parameter K is assumed, not derived from ephemerides or observations.
This theorem works with the norm on Fin 3 → ℝ; converting to a Euclidean
angular-momentum threshold requires a norm-consistent event certificate. -/
theorem RelativeModel.relativeAngularMomentum_variation_le
    (p : RelativeModel)
    (q v : ℝ → Vec3) (states : ℝ → RelativeState)
    (window : Set ℝ) (K : ℝ)
    (hconvex : Convex ℝ window)
    (hsep : ∀ t ∈ window, (states t).separation = q t)
    (hq : ∀ t ∈ window, HasDerivAt q (v t) t)
    (hv : ∀ t ∈ window, HasDerivAt v (p.acceleration t (states t)) t)
    (hbound : ∀ t ∈ window,
      ‖q t ⨯₃ p.tidal t (q t) +
          q t ⨯₃ (p.ngSecond t - p.ngFirst t)‖ ≤ K)
    (t₀ t : ℝ) (ht₀ : t₀ ∈ window) (ht : t ∈ window) :
    ‖relativeAngularMomentum q v t - relativeAngularMomentum q v t₀‖ ≤
      K * ‖t - t₀‖ := by
  exact norm_variation_le_of_bounded_derivative
    (relativeAngularMomentum q v)
    (fun x => q x ⨯₃ p.tidal x (q x) +
      q x ⨯₃ (p.ngSecond x - p.ngFirst x))
    window K hconvex
    (fun x hx => p.relativeAngularMomentum_hasDerivAt q v (states x) x
      (hsep x hx) (hq x hx) (hv x hx))
    hbound t₀ t ht₀ ht

end AsteroidPairs
