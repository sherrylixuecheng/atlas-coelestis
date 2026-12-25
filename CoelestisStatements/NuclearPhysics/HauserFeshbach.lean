import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# NP-22 · Finite Hauser–Feshbach cross section

Sectors represent the active compound-nucleus spin and parity pairs at a fixed
energy in an energy-averaged model. The exit channels include all decay
channels, with zero transmission for a channel closed in a given sector.
The total transmission is positive in each represented sector.

The statistical inputs are a sector formation cross section
`(π / k²) g Tₐ`, an entrance-independent sector decay distribution proportional
to the exit transmissions, and factorization of the partial cross sections into
formation times decay. Summing over the exits fixes the proportionality
constant, and summing over the sectors gives the Hauser–Feshbach expression.
Summing that expression over the exits recovers the total formation cross section.

The formation law, spin weights, conservation and statistical averaging enter
as model inputs. The model omits width-fluctuation corrections and direct reactions.
The last section derives the decay law from Bohr independence and reciprocity of the
averaged transition probabilities.
-/

open scoped BigOperators

namespace Coelestis.NuclearPhysics

variable {S C : Type*} [Fintype S] [Fintype C]

/-- NP-22.1 · Positive total transmission gives the unique normalized decay law. -/
theorem hauserFeshbach_branching_iff (T p : C → ℝ)
    (hT : ∀ c, 0 ≤ T c) (hTotal : 0 < ∑ c, T c) :
    ((∀ c, 0 ≤ p c) ∧ (∑ c, p c) = 1 ∧ ∃ q : ℝ, ∀ c, p c = q * T c) ↔
      ∀ c, p c = T c / ∑ d, T d := by
  sorry

/-- NP-22.2 · The finite-sector cross section follows from factorization and normalization. -/
theorem hauserFeshbach_cross_section
    (T p : S → C → ℝ) (g formation : S → ℝ) (σ : C → ℝ) (a b : C) (k : ℝ)
    (hT : ∀ s c, 0 ≤ T s c) (hTotal : ∀ s, 0 < ∑ c, T s c)
    (hDecay : ∀ s, (∀ c, 0 ≤ p s c) ∧ (∑ c, p s c) = 1 ∧
      ∃ q : ℝ, ∀ c, p s c = q * T s c)
    (hFormation : ∀ s, formation s = Real.pi / k^2 * g s * T s a)
    (hFactor : ∀ c, σ c = ∑ s, formation s * p s c) :
    σ b = Real.pi / k^2 * ∑ s, g s * T s a * T s b / ∑ c, T s c := by
  sorry

/-- NP-22.3 · The sum over all exits recovers the total formation cross section. -/
theorem hauserFeshbach_sum_exits (T : S → C → ℝ) (g : S → ℝ) (a : C) (k : ℝ)
    (hTotal : ∀ s, 0 < ∑ c, T s c) :
    (∑ b, Real.pi / k^2 * ∑ s, g s * T s a * T s b / ∑ c, T s c) =
      Real.pi / k^2 * ∑ s, g s * T s a := by
  sorry

end Coelestis.NuclearPhysics

/-!
## The decay law from independence and reciprocity

In one sector the energy-averaged compound transition probability from entrance `a` to exit `b`
is `W a b`. Bohr independence says `W a b = T a * p b` with an entrance-independent decay
distribution `p`; reciprocity (time-reversal invariance of the averaged S-matrix) says
`W a b = W b a`. Summing `T a * p b = T b * p a` over `a` with `∑ p = 1` gives
`p b = T b / ∑ T` (`np22_decay_of_reciprocity`), and feeding this into NP-22.2 gives the
Hauser–Feshbach cross section with the decay hypothesis replaced by independence and
reciprocity (`np22_cross_section_of_reciprocity`). Independence itself (statistical averaging)
remains an input. Added by Claude Opus 5.5 medium (built and verified as
`NuclearPhysics.NP22HauserFeshbachReciprocity`, merged into this module on 2026-12-25).
-/

set_option autoImplicit false

open scoped BigOperators

namespace Coelestis.NuclearPhysics

/-- Independence and reciprocity of the averaged transition probabilities force the decay
distribution to be proportional to the exit transmissions. -/
theorem np22_decay_of_reciprocity {C : Type*} [Fintype C] (T p : C → ℝ) (W : C → C → ℝ)
    (hTotal : 0 < ∑ c, T c) (hNorm : ∑ c, p c = 1)
    (hIndependence : ∀ a b, W a b = T a * p b)
    (hReciprocity : ∀ a b, W a b = W b a) :
    ∀ c, p c = T c / ∑ d, T d := by
  sorry

/-- The Hauser–Feshbach cross section with the decay law derived from reciprocity. -/
theorem np22_cross_section_of_reciprocity {S C : Type*} [Fintype S] [Fintype C]
    (T p : S → C → ℝ) (W : S → C → C → ℝ) (g formation : S → ℝ) (σ : C → ℝ) (a b : C) (k : ℝ)
    (hT : ∀ s c, 0 ≤ T s c) (hTotal : ∀ s, 0 < ∑ c, T s c)
    (hNorm : ∀ s, ∑ c, p s c = 1)
    (hIndependence : ∀ s a b, W s a b = T s a * p s b)
    (hReciprocity : ∀ s a b, W s a b = W s b a)
    (hFormation : ∀ s, formation s = Real.pi / k^2 * g s * T s a)
    (hFactor : ∀ c, σ c = ∑ s, formation s * p s c) :
    σ b = Real.pi / k^2 * ∑ s, g s * T s a * T s b / ∑ c, T s c := by
  sorry

end Coelestis.NuclearPhysics
