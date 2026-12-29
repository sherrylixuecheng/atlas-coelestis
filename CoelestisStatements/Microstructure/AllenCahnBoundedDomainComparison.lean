import LiebThirring.Analysis.MaximumPrinciple
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# Allen–Cahn comparison on a bounded open spatial domain (MK-14)

The spatial domain is a bounded open subset of a finite-dimensional real
inner-product space. The functions are continuous on the closed cylinder
and differentiable in time and twice continuously differentiable in space
at the interior spatial points where the PDE inequalities are imposed.
At a positive maximum of the exponentially weighted difference, a
backward time direction handles the final time, and the spatial Laplacian
has nonpositive sign by the local maximum principle. The cubic reaction
has a global one-sided slope bound, so ordered initial and lateral data
give ordered classical Allen–Cahn sub- and supersolutions. The domain may
have an irregular boundary. Moving domains, weak solutions, construction
of trapping barriers and the sharp-interface limit are outside this module.

Catalogue parent: MK-14. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter Set InnerProductSpace
open scoped Topology Laplacian

namespace Coelestis.Microstructure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The parabolic maximum principle for a signed difference under a one-sided
reaction bound, up to and including the final time. -/
theorem allenCahn_bounded_domain_difference_comparison (f : ℝ × E → ℝ)
    (Ω : Set E) (T D L : ℝ) (hOpen : IsOpen Ω) (hBound : Bornology.IsBounded Ω)
    (hD : 0 ≤ D) (hCont : ContinuousOn f (Icc (0 : ℝ) T ×ˢ closure Ω))
    (hTime : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x ∈ Ω, DifferentiableAt ℝ (fun s ↦ f (s, x)) t)
    (hSpace : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x ∈ Ω, ContDiffAt ℝ 2 (fun y ↦ f (t, y)) x)
    (hInitial : ∀ x ∈ closure Ω, f (0, x) ≤ 0)
    (hBoundary : ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ frontier Ω, f (t, x) ≤ 0)
    (hPDE : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x ∈ Ω, 0 < f (t, x) →
      deriv (fun s ↦ f (s, x)) t ≤ D * (Δ (fun y ↦ f (t, y))) x + L * f (t, x)) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ closure Ω, f (t, x) ≤ 0 := by
  sorry

/-- Ordered parabolic data propagate for classical cubic Allen–Cahn
subsolutions and supersolutions on an arbitrary bounded open domain. -/
theorem allenCahn_bounded_domain_cubic_comparison (u v : ℝ × E → ℝ)
    (Ω : Set E) (T D c : ℝ) (hOpen : IsOpen Ω) (hBound : Bornology.IsBounded Ω)
    (hD : 0 ≤ D) (hc : 0 ≤ c)
    (hu : ContinuousOn u (Icc (0 : ℝ) T ×ˢ closure Ω))
    (hv : ContinuousOn v (Icc (0 : ℝ) T ×ˢ closure Ω))
    (huTime : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x ∈ Ω, DifferentiableAt ℝ (fun s ↦ u (s, x)) t)
    (hvTime : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x ∈ Ω, DifferentiableAt ℝ (fun s ↦ v (s, x)) t)
    (huSpace : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x ∈ Ω, ContDiffAt ℝ 2 (fun y ↦ u (t, y)) x)
    (hvSpace : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x ∈ Ω, ContDiffAt ℝ 2 (fun y ↦ v (t, y)) x)
    (hInitial : ∀ x ∈ closure Ω, u (0, x) ≤ v (0, x))
    (hBoundary : ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ frontier Ω, u (t, x) ≤ v (t, x))
    (hSub : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x ∈ Ω, deriv (fun s ↦ u (s, x)) t ≤
      D * (Δ (fun y ↦ u (t, y))) x + c * (u (t, x) - u (t, x) ^ 3))
    (hSuper : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x ∈ Ω,
      D * (Δ (fun y ↦ v (t, y))) x + c * (v (t, x) - v (t, x) ^ 3) ≤
        deriv (fun s ↦ v (s, x)) t) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ closure Ω, u (t, x) ≤ v (t, x) := by
  sorry

end Coelestis.Microstructure
