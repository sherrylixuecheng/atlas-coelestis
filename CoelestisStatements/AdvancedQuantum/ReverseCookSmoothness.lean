import Mathlib
import CoelestisStatements.AdvancedQuantum.WaveOperatorRange

/-!
# QA-15 · Reverse scattering convergence from square-integrable smoothness

A weak Duhamel difference factors into two interaction-weighted
orbits. Square integrability of the first orbit is uniform per unit
norm of the test vector. Square integrability of the second gives a
vanishing late-time tail. By Hölder duality the comparison orbit
converges in norm, even when its velocity is not norm-integrable.
On a dense set of scattering states this implies the range criterion
for the supplied forward wave operator. The weak Duhamel identity and
smoothness estimates are hypotheses, with no assertion here that a
specific short-range Schrödinger potential satisfies them.
-/

set_option autoImplicit false
open Filter MeasureTheory Set
open scoped InnerProductSpace Topology ENNReal

namespace Coelestis.AdvancedQuantum

/-- The late norm variation of a comparison orbit is bounded by the L²
tail of one factor when the other satisfies a uniform L² estimate. -/
theorem reverseCook_cauchy_of_smoothness {E H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (u : ℝ → E) (F : E → ℝ → H) (G : ℝ → H)
    (C : ℝ) (hC : 0 ≤ C)
    (hF : ∀ v, MemLp (F v) 2 (volume.restrict (Ioi 0)))
    (hG : MemLp G 2 (volume.restrict (Ioi 0)))
    (hBound : ∀ v, Real.sqrt (∫ t in Ioi (0 : ℝ), ‖F v t‖ ^ 2) ≤ C * ‖v‖)
    (hDuhamel : ∀ v s t, 0 < s → s ≤ t →
      ⟪v, u t - u s⟫_ℂ = ∫ r in Ioc s t, ⟪F v r, G r⟫_ℂ) :
    CauchySeq u := by
  sorry

/-- A Kato-type smoothness criterion for completeness on a sector. -/
theorem reverseCook_complete_of_smoothness {E H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : ℝ → E ≃ₗᵢ[ℂ] E) (W : E →ₗᵢ[ℂ] E)
    (hForward : ∀ x, Tendsto (fun t => A t x) atTop (𝓝 (W x)))
    {D S : Set E} (hRange : Set.range W ⊆ S) (hDense : S ⊆ closure D)
    (F : E → ℝ → H) (G : E → ℝ → H)
    (C : ℝ) (hC : 0 ≤ C)
    (hF : ∀ v, MemLp (F v) 2 (volume.restrict (Ioi 0)))
    (hG : ∀ y ∈ D, MemLp (G y) 2 (volume.restrict (Ioi 0)))
    (hBound : ∀ v, Real.sqrt (∫ t in Ioi (0 : ℝ), ‖F v t‖ ^ 2) ≤ C * ‖v‖)
    (hDuhamel : ∀ y ∈ D, ∀ v s t, 0 < s → s ≤ t →
      ⟪v, (A t).symm y - (A s).symm y⟫_ℂ = ∫ r in Ioc s t, ⟪F v r, G y r⟫_ℂ) :
    Set.range W = S := by
  sorry

end Coelestis.AdvancedQuantum
