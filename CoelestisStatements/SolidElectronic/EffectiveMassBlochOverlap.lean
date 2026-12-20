import CoelestisStatements.SolidElectronic.EffectiveMassEnvelope
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# BS-09 · Effective-mass residual controlled by the Bloch-frame modulus

In a complex inner-product space of cell-periodic states, use unit-norm
periodic parts u(p) in a Lipschitz gauge. Cauchy–Schwarz converts the frame
modulus into the Bloch-overlap bound needed for the one-band effective-mass
estimate. The result uses the given projected band equation and dispersion
remainder. It does not construct a gauge from a microscopic band gap or take a
continuum limit.

Proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.SolidElectronic

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Bloch-frame regularity controls the replacement of the overlap by one. -/
theorem norm_one_sub_blochOverlap_le
    (u : ℝ → H) (hu : ∀ p, ‖u p‖ = 1) {L : NNReal} (hLip : LipschitzWith L u)
    (p q : ℝ) : ‖1 - ⟪u p, u q⟫_ℂ‖ ≤ (L : ℝ) * |p - q| := by
  have hUnit : ⟪u p, u p⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hu p]
    simp
  rw [← hUnit, ← inner_sub_right]
  calc
    ‖⟪u p, u p - u q⟫_ℂ‖ ≤ ‖u p‖ * ‖u p - u q‖ := norm_inner_le_norm _ _
    _ = ‖u p - u q‖ := by rw [hu p, one_mul]
    _ ≤ (L : ℝ) * |p - q| := by
      simpa only [dist_eq_norm, Real.norm_eq_abs] using hLip.dist_le_mul p q

/-- The residual estimate with the overlap factor obtained from the normalized
Bloch frame itself, rather than supplied as an independent matrix bound. -/
theorem norm_effectiveMassBloch_residual_le
    {K : Type*} [Fintype K] (p : K → ℝ) (ε : ℝ → ℝ) (V : ℝ → ℂ) (f : K → ℂ)
    (u : ℝ → H) (hu : ∀ p, ‖u p‖ = 1) {L : NNReal} (hLip : LipschitzWith L u)
    (ε₀ invMass energy : ℝ) (R : K → ℝ)
    (hEigen : ∀ k, envelopeAction p ε V (fun k q => ⟪u (p k), u (p q)⟫_ℂ) f k =
      (energy : ℂ) * f k)
    (hTaylor : ∀ k, |envelopeDispersion ε₀ invMass (p k) - ε (p k)| ≤ R k) (k : K) :
    ‖envelopeAction p (envelopeDispersion ε₀ invMass) V (fun _ _ => 1) f k -
      (energy : ℂ) * f k‖ ≤
      R k * ‖f k‖ + ∑ q, ‖V (p k - p q)‖ * ((L : ℝ) * |p k - p q|) * ‖f q‖ := by
  exact norm_effectiveMassEnvelope_residual_le p ε V _ f ε₀ invMass energy L R
    hEigen hTaylor (fun k q => norm_one_sub_blochOverlap_le u hu hLip (p k) (p q)) k

end Coelestis.SolidElectronic
