import Mathlib.Analysis.SpecialFunctions.Log.Basic
import LocalityLean.Qudit.Bounds

/-!
# QI-100 · Explicit spacelike exponential from the finite qudit Lieb–Robinson bound

In the finite bounded-geometry qudit setting, take disjoint supports and
specialize the imported exponential cone estimate to μ=1. Replacing
exp(exp(1) v t)−1 by exp(exp(1) v t) yields the single exponential
exp((1+exp(1))v t − r). The resulting coefficient is an upper bound in
the interaction-step coordinate and requires no infinite-volume dynamics.
-/

namespace Coelestis.QuantumInformation

open LocalityLean LocalityLean.Qudit
open scoped Matrix.Norms.L2Operator

/-- Explicit finite-system cone radius in the separating-step coordinate. -/
theorem qudit_explicit_spacelike_bound {Λ : Type*} {σ : Λ → Type*}
    [Fintype Λ] [DecidableEq Λ] [Nonempty Λ]
    [∀ u, Fintype (σ u)] [∀ u, DecidableEq (σ u)] [∀ u, Nonempty (σ u)]
    {ι : Type*} [Fintype ι] (Φ : QuditInteraction ι σ)
    (B : Φ.toGenerators.BoundedGeometry) (X Y : Set Λ) {r : ℕ}
    (hr : 1 ≤ r) (hDisjoint : ¬ (X ∩ Y).Nonempty)
    (hd : ∀ y ∈ Φ.toGenerators.boundary Y, ∀ x ∈ Φ.toGenerators.regionSites X,
      ((r : ℝ) - 1) * B.rho < B.d y x)
    {a b : QuditAlgebra σ} (ha : a ∈ localAlgebra X) (hb : b ∈ localAlgebra Y) {t : ℝ}
    (ht : 0 ≤ t) :
    ‖comm (Φ.toGenerators.evolve t a) b‖ ≤
      2 * ‖a‖ * ‖b‖ * (Φ.toGenerators.boundary Y).card *
        Real.exp ((1 + Real.exp 1) * B.v * t - r) := by
  sorry

/-- Optimizing the exponential parameter gives the factorial-tail scale outside r = v t. -/
theorem qudit_optimized_spacelike_bound {Λ : Type*} {σ : Λ → Type*}
    [Fintype Λ] [DecidableEq Λ] [Nonempty Λ]
    [∀ u, Fintype (σ u)] [∀ u, DecidableEq (σ u)] [∀ u, Nonempty (σ u)]
    {ι : Type*} [Fintype ι] (Φ : QuditInteraction ι σ)
    (B : Φ.toGenerators.BoundedGeometry) (X Y : Set Λ) {r : ℕ}
    (hr : 1 ≤ r) (hDisjoint : ¬ (X ∩ Y).Nonempty)
    (hd : ∀ y ∈ Φ.toGenerators.boundary Y, ∀ x ∈ Φ.toGenerators.regionSites X,
      ((r : ℝ) - 1) * B.rho < B.d y x)
    {a b : QuditAlgebra σ} (ha : a ∈ localAlgebra X) (hb : b ∈ localAlgebra Y) {t : ℝ}
    (ht : 0 ≤ t) (hPos : 0 < B.v * t) (hSpace : B.v * t < (r : ℝ)) :
    ‖comm (Φ.toGenerators.evolve t a) b‖ ≤
      2 * ‖a‖ * ‖b‖ * (Φ.toGenerators.boundary Y).card *
        Real.exp (B.v * t + r - r * Real.log (r / (B.v * t))) := by
  sorry

end Coelestis.QuantumInformation
