import CoelestisStatements.Electromagnetism.BiotSavartStokes

/-!
# EL-17 · Biot–Savart inside the source region

On Euclidean three-space, a C¹ volume current vanishing outside a compact set
has a Biot–Savart integral equal to the curl of its Newton vector potential
at every point. For a C² divergence-free current this gives the differential
Maxwell equations for the integral field and Ampère's circulation law for a
C² parametrized square, including when its boundary meets the source.

The derivative is transferred to the current by convolution calculus. Smooth
regularization of the Newton kernel, integration by parts and dominated
convergence then transfer it back to the kernel. Its derivative is bounded by
the locally integrable inverse square of the distance. These results concern
volume currents, with Ampère circulation stated for one parametrized square.

Catalogue id: EL-17.
-/

set_option autoImplicit false

namespace Coelestis.Electromagnetism

open Space MeasureTheory Coelestis.Shared
open scoped InnerProductSpace

/-- The Newton potential's curl is the Biot–Savart integral at every point for
a C¹ volume current vanishing outside the compact source region. -/
theorem curl_magnetostaticPotential_eq_biotSavart_everywhere (μ₀ : ℝ) {K : Set (Space 3)}
    (hK : IsCompact K) {J : Space 3 → EuclideanSpace ℝ (Fin 3)} (hJ : ContDiff ℝ 1 J)
    (hJ_support : ∀ x ∉ K, J x = 0) :
    (∇ ⨯ magnetostaticPotential μ₀ K J) = biotSavartField μ₀ K J := by
  sorry

/-- The Biot–Savart integral field of a C² steady current obeys both
differential magnetostatic Maxwell equations everywhere. -/
theorem biotSavart_maxwell_of_current (μ₀ : ℝ) {K : Set (Space 3)}
    (hK : IsCompact K) {J : Space 3 → EuclideanSpace ℝ (Fin 3)} (hJ : ContDiff ℝ 2 J)
    (hJ_support : ∀ x ∉ K, J x = 0) (hDiv : (∇ ⬝ J) = 0) :
    (∇ ⬝ biotSavartField μ₀ K J) = 0 ∧
      (∇ ⨯ biotSavartField μ₀ K J) = fun x => μ₀ • J x := by
  sorry

/-- Ampère's law for the oriented boundary of a C² parametrized square.
The boundary and spanning square may meet the current's source region. -/
theorem biotSavart_ampere_circulation_of_current_square (μ₀ : ℝ) {K : Set (Space 3)}
    (hK : IsCompact K) {J : Space 3 → EuclideanSpace ℝ (Fin 3)} (hJ : ContDiff ℝ 2 J)
    (hJ_support : ∀ x ∉ K, J x = 0) (hDiv : (∇ ⬝ J) = 0)
    {surface : ℝ → ℝ → Space 3} (hSurf : ContDiff ℝ 2 fun p : ℝ × ℝ => surface p.1 p.2) :
    curveIntegral (fun x => innerSL ℝ (Space.mk (biotSavartField μ₀ K J x).ofLp))
        (squareBoundaryLoop surface hSurf.continuous) =
      μ₀ * magnetostaticFlux J surface := by
  sorry

end Coelestis.Electromagnetism
