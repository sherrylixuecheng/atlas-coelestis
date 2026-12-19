import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# NE-34 · Boltzmann collision entropy dissipation

On a collision measure space, let `a, b` be the strictly positive pre- and post-collision
population products, and `K` a nonnegative collision weight. Given the symmetrized entropy
balance for a differentiable H functional, the collision dissipation makes H antitone on a
convex time set. Vanishing dissipation is equivalent to equality of the products almost
everywhere on the positive-weight collisions.

The proof uses strict monotonicity of the logarithm, the integral of a nonnegative function,
and the mean value theorem. The symmetrization of the kinetic collision operator and the
classification of collision invariants as Maxwellians are outside this formulation.
-/

namespace Coelestis.Nonequilibrium

open MeasureTheory

set_option autoImplicit false

/-- The logarithmic dissipation of a pair of positive population products. -/
noncomputable def collisionEntropyPair (a b : ℝ) : ℝ :=
  (a - b) * (Real.log a - Real.log b)

theorem collisionEntropyPair_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ collisionEntropyPair a b := by
  sorry

theorem collisionEntropyPair_eq_zero_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    collisionEntropyPair a b = 0 ↔ a = b := by
  sorry

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Symmetrized dissipation, with the conventional factor of one quarter. -/
noncomputable def collisionEntropyDissipation (μ : Measure Ω) (K a b : Ω → ℝ) : ℝ :=
  (∫ x, K x * collisionEntropyPair (a x) (b x) ∂μ) / 4

theorem collisionEntropyDissipation_nonneg (μ : Measure Ω) (K a b : Ω → ℝ)
    (hK : 0 ≤ᵐ[μ] K) (ha : ∀ᵐ x ∂μ, 0 < a x) (hb : ∀ᵐ x ∂μ, 0 < b x) :
    0 ≤ collisionEntropyDissipation μ K a b := by
  sorry

theorem collisionEntropyDissipation_eq_zero_iff (μ : Measure Ω) (K a b : Ω → ℝ)
    (hK : 0 ≤ᵐ[μ] K) (ha : ∀ᵐ x ∂μ, 0 < a x) (hb : ∀ᵐ x ∂μ, 0 < b x)
    (hIntegrable : Integrable (fun x => K x * collisionEntropyPair (a x) (b x)) μ) :
    collisionEntropyDissipation μ K a b = 0 ↔ ∀ᵐ x ∂μ, 0 < K x → a x = b x := by
  sorry

theorem boltzmannH_antitone_of_collision_balance (μ : Measure Ω) (K : Ω → ℝ)
    (a b : ℝ → Ω → ℝ) (H : ℝ → ℝ) (s : Set ℝ) (hs : Convex ℝ s)
    (hContinuous : ContinuousOn H s) (hK : 0 ≤ᵐ[μ] K)
    (ha : ∀ t ∈ interior s, ∀ᵐ x ∂μ, 0 < a t x)
    (hb : ∀ t ∈ interior s, ∀ᵐ x ∂μ, 0 < b t x)
    (hBalance : ∀ t ∈ interior s,
      HasDerivAt H (-collisionEntropyDissipation μ K (a t) (b t)) t) :
    AntitoneOn H s := by
  sorry

end Coelestis.Nonequilibrium
