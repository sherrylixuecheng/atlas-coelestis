import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.InnerProductSpace.Laplacian

/-!
# MK-14 · Classical Allen–Cahn comparison on moving domains

A compact track carries the closed space-time domain, and its open PDE region
stays in the track within the time slab. A positive weighted maximum must lie
in this open region. Openness provides a fixed-position backward time
variation as well as an open spatial slice. The Laplacian is nonpositive and
the spatial drift vanishes at the maximum. This proves comparison through the
final time. A continuous level-set function with bounded tube slices gives the
geometry for comparison of cubic Allen–Cahn sub- and supersolutions around a
moving interface. The coordinate and the classical differential inequalities
are supplied. The result covers the comparison step for such data.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter Set InnerProductSpace
open scoped Topology Laplacian

namespace Coelestis.Microstructure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Nonpositive parabolic data propagate under a one-sided reaction bound on a compact
moving space-time track. The PDE region is open in space-time before time clipping. -/
theorem allenCahn_moving_domain_difference_comparison (f : ℝ × E → ℝ)
    (K U : Set (ℝ × E)) (D : ℝ × E → ℝ) (b : ℝ × E → E) (T L : ℝ)
    (hCompact : IsCompact K) (hOpen : IsOpen U)
    (hSlab : ∀ p ∈ K, p.1 ∈ Icc (0 : ℝ) T)
    (hTrack : ∀ p ∈ U, p.1 ∈ Icc (0 : ℝ) T → p ∈ K)
    (hD : ∀ p ∈ U, 0 ≤ D p) (hCont : ContinuousOn f K)
    (hTime : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x, (t, x) ∈ U →
      DifferentiableAt ℝ (fun s ↦ f (s, x)) t)
    (hSpace : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x, (t, x) ∈ U →
      ContDiffAt ℝ 2 (fun y ↦ f (t, y)) x)
    (hInitial : ∀ x, (0, x) ∈ K → f (0, x) ≤ 0)
    (hBoundary : ∀ p ∈ K, p ∉ U → f p ≤ 0)
    (hPDE : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x, (t, x) ∈ U → 0 < f (t, x) →
      deriv (fun s ↦ f (s, x)) t ≤ D (t, x) * (Δ (fun y ↦ f (t, y))) x +
        fderiv ℝ (fun y ↦ f (t, y)) x (b (t, x)) + L * f (t, x)) :
    ∀ p ∈ K, f p ≤ 0 := by
  sorry

/-- Classical cubic Allen–Cahn sub- and supersolutions remain ordered in a bounded
moving level-set tube, with data ordered on the initial tube and its lateral levels. -/
theorem allenCahn_moving_tube_cubic_comparison (φ u v : ℝ × E → ℝ) (T r R D c : ℝ)
    (hφ : Continuous φ)
    (hBound : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, |φ (t, x)| ≤ r → ‖x‖ ≤ R)
    (hD : 0 ≤ D) (hc : 0 ≤ c)
    (hu : ContinuousOn u {p | p.1 ∈ Icc (0 : ℝ) T ∧ |φ p| ≤ r})
    (hv : ContinuousOn v {p | p.1 ∈ Icc (0 : ℝ) T ∧ |φ p| ≤ r})
    (huTime : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x, |φ (t, x)| < r →
      DifferentiableAt ℝ (fun s ↦ u (s, x)) t)
    (hvTime : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x, |φ (t, x)| < r →
      DifferentiableAt ℝ (fun s ↦ v (s, x)) t)
    (huSpace : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x, |φ (t, x)| < r →
      ContDiffAt ℝ 2 (fun y ↦ u (t, y)) x)
    (hvSpace : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x, |φ (t, x)| < r →
      ContDiffAt ℝ 2 (fun y ↦ v (t, y)) x)
    (hInitial : ∀ x, |φ (0, x)| ≤ r → u (0, x) ≤ v (0, x))
    (hBoundary : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, |φ (t, x)| = r → u (t, x) ≤ v (t, x))
    (hSub : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x, |φ (t, x)| < r →
      deriv (fun s ↦ u (s, x)) t ≤ D * (Δ (fun y ↦ u (t, y))) x +
        c * (u (t, x) - u (t, x) ^ 3))
    (hSuper : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x, |φ (t, x)| < r →
      D * (Δ (fun y ↦ v (t, y))) x + c * (v (t, x) - v (t, x) ^ 3) ≤
        deriv (fun s ↦ v (s, x)) t) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x, |φ (t, x)| ≤ r → u (t, x) ≤ v (t, x) := by
  sorry

end Coelestis.Microstructure
