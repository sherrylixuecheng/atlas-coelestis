import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.Basic

/-!
# BS-09 · Effective-mass approximation on a finite one-dimensional momentum set

Begin with the equation projected to one non-interacting band, with band dispersion
`ε(p)` and perturbation matrix element `V̂(p-q) S(p,q)`. Here `S` is the overlap of
the periodic parts of the Bloch states. The effective envelope equation uses the quadratic
symbol `ε₀ + m⁻¹p²/2` (units ℏ = 1) and replaces the overlap by one. Its pointwise
residual is bounded by an input Taylor error and by the first momentum-transfer moment
of the perturbation weighted by the envelope. Thus suppression of large momentum
transfers controls the overlap approximation when the gauge obeys a Lipschitz bound.
The projected equation, Taylor bound and overlap bound are hypotheses. The theorem
does not derive band projection from a microscopic Hamiltonian or take a continuum limit.
-/

set_option autoImplicit false

namespace Coelestis.SolidElectronic

/-- Quadratic effective-mass dispersion at a stationary band point, with inverse mass `invMass`. -/
noncomputable def envelopeDispersion (ε₀ invMass p : ℝ) : ℝ :=
  ε₀ + invMass * p ^ 2 / 2

variable {K : Type*} [Fintype K]

/-- Fourier-space action of a one-band Hamiltonian with periodic-part overlaps `S`.
When `S = 1`, the potential acts by ordinary convolution on the retained momentum modes. -/
noncomputable def envelopeAction (p : K → ℝ) (ε : ℝ → ℝ) (V : ℝ → ℂ)
    (S : K → K → ℂ) (f : K → ℂ) (k : K) : ℂ :=
  (ε (p k) : ℂ) * f k + ∑ q, V (p k - p q) * S k q * f q

/-- The projected eigen-equation leaves a controlled residual in the quadratic envelope
equation. The bound separates the dispersion remainder from the perturbation's weighted
first momentum-transfer moment. -/
theorem norm_effectiveMassEnvelope_residual_le
    (p : K → ℝ) (ε : ℝ → ℝ) (V : ℝ → ℂ) (S : K → K → ℂ) (f : K → ℂ)
    (ε₀ invMass energy L : ℝ) (R : K → ℝ)
    (hEigen : ∀ k, envelopeAction p ε V S f k = (energy : ℂ) * f k)
    (hTaylor : ∀ k, |envelopeDispersion ε₀ invMass (p k) - ε (p k)| ≤ R k)
    (hOverlap : ∀ k q, ‖1 - S k q‖ ≤ L * |p k - p q|) (k : K) :
    ‖envelopeAction p (envelopeDispersion ε₀ invMass) V (fun _ _ => 1) f k -
      (energy : ℂ) * f k‖ ≤
      R k * ‖f k‖ + ∑ q, ‖V (p k - p q)‖ * (L * |p k - p q|) * ‖f q‖ := by
  rw [← hEigen k]
  have hdecomp :
      envelopeAction p (envelopeDispersion ε₀ invMass) V (fun _ _ => 1) f k -
        envelopeAction p ε V S f k =
        ((envelopeDispersion ε₀ invMass (p k) - ε (p k) : ℝ) : ℂ) * f k +
        ∑ q, V (p k - p q) * (1 - S k q) * f q := by
    unfold envelopeAction
    rw [Complex.ofReal_sub, sub_mul, add_sub_add_comm, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun q _ => by ring
  rw [hdecomp]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hTaylor k) (norm_nonneg _)
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => ?_)
    rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hOverlap k q) (norm_nonneg _)) (norm_nonneg _)

end Coelestis.SolidElectronic
