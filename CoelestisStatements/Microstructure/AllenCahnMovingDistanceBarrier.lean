import CoelestisStatements.Microstructure.AllenCahnDistanceResidual
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Laplacian

/-!
# MK-14 · Allen–Cahn barriers from smooth moving distances

The scalar spatial chain rule gives the Laplacian of a standing wave composed
with a smooth distance. Together with the time derivative, this realizes the
jets in the standing-wave residual. On a supplied region where the distance
satisfies the eikonal condition and its heat residual has absolute bound
`M`, shifting the distance by `±(η + M t)` gives actual differential sub-
and supersolution inequalities. The distance, its regularity and the heat
residual bound are inputs. This covers the local differential barrier step.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter Set InnerProductSpace
open scoped Topology Laplacian

namespace Coelestis.Microstructure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Classical diffusive Allen–Cahn residual, evaluated using the actual time and spatial
derivatives of the supplied field. -/
noncomputable def allenCahnProfileResidual (ε : ℝ) (u : ℝ × E → ℝ) (p : ℝ × E) : ℝ :=
  deriv (fun t ↦ u (t, p.2)) p.1 - (Δ (fun x ↦ u (p.1, x))) p.2 +
    (u p ^ 3 - u p) / ε ^ 2

/-- The spatial Laplacian chain rule for a real scalar composition. -/
theorem allenCahn_laplacian_comp_scalar (g : ℝ → ℝ) (f : E → ℝ) (x : E)
    (hf : ContDiffAt ℝ 2 f x)
    (hg : ∀ᶠ z in 𝓝 (f x), DifferentiableAt ℝ g z)
    (hg' : DifferentiableAt ℝ (deriv g) (f x)) :
    (Δ (fun y ↦ g (f y))) x = deriv (deriv g) (f x) * ‖gradient f x‖ ^ 2 +
      deriv g (f x) * (Δ f) x := by
  sorry

/-- The standing-wave residual with all jets computed from the distance function. -/
theorem allenCahn_distance_profile_residual (ε : ℝ) (d : ℝ × E → ℝ) (t : ℝ) (x : E)
    (hε : 0 < ε) (hTime : DifferentiableAt ℝ (fun s ↦ d (s, x)) t)
    (hSpace : ContDiffAt ℝ 2 (fun y ↦ d (t, y)) x) :
    allenCahnProfileResidual ε (fun p ↦ allenCahnWave ε (d p)) (t, x) =
      deriv (allenCahnWave ε) (d (t, x)) *
        (deriv (fun s ↦ d (s, x)) t - (Δ (fun y ↦ d (t, y))) x) +
      deriv (deriv (allenCahnWave ε)) (d (t, x)) *
        (1 - ‖gradient (fun y ↦ d (t, y)) x‖ ^ 2) := by
  sorry

/-- On a smooth eikonal region, linear shifts at speed dominating the heat residual of
the distance give actual lower and upper standing-wave barriers. -/
theorem allenCahn_moving_distance_barriers (ε η M : ℝ) (d : ℝ × E → ℝ)
    (Q : Set (ℝ × E)) (hε : 0 < ε)
    (hTime : ∀ p ∈ Q, DifferentiableAt ℝ (fun s ↦ d (s, p.2)) p.1)
    (hSpace : ∀ p ∈ Q, ContDiffAt ℝ 2 (fun y ↦ d (p.1, y)) p.2)
    (hEikonal : ∀ p ∈ Q, ‖gradient (fun y ↦ d (p.1, y)) p.2‖ ^ 2 = 1)
    (hError : ∀ p ∈ Q, |deriv (fun s ↦ d (s, p.2)) p.1 -
      (Δ (fun y ↦ d (p.1, y))) p.2| ≤ M) :
    ∀ p ∈ Q,
      allenCahnProfileResidual ε (fun q ↦ allenCahnWave ε (d q - (η + M * q.1))) p ≤ 0 ∧
      0 ≤ allenCahnProfileResidual ε (fun q ↦ allenCahnWave ε (d q + (η + M * q.1))) p := by
  sorry

end Coelestis.Microstructure
