import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Complex.Basic

/-!
# VR-14 · First-order Herzberg–Teller transition dipole

For one polarization component in the electric-dipole approximation, assume the electronic
transition moment is truncated after its linear terms in the normal coordinates. Model the
vibrational states in a common complex inner-product space and each of the finitely many
normal coordinates by a given complex-linear endomorphism `Q_k`. The formal results do not
require the space to be finite-dimensional or complete, and impose no extra properties on the
endomorphisms. The constant `μ₀` and slopes `d k` are input transition-dipole coefficients.

Linearity in the ket splits the amplitude into the constant Franck–Condon term and the coherent
sum of Herzberg–Teller terms. A coordinate matrix element vanishes when its symmetry phase
factor differs from one. When `μ₀ = 0`, the squared transition moment is positive exactly when
the sum of the linear terms is nonzero. This formulation takes the first-order truncation and
coordinate operators as inputs. It does not derive the slopes, control higher-order terms, or
include frequency factors in the line strength.
-/

namespace Coelestis.VibrationRotation

open scoped BigOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {ι : Type*} [Fintype ι]

/-- The linear dipole model applied to the initial vibrational ket and paired with the final bra. -/
noncomputable def htAmplitude (μ₀ : ℂ) (d : ι → ℂ) (Q : ι → H →ₗ[ℂ] H)
    (final initial : H) : ℂ :=
  inner ℂ final (μ₀ • initial + ∑ k, d k • Q k initial)

/-- The constant Franck–Condon amplitude and the linear Herzberg–Teller amplitudes add coherently. -/
theorem htAmplitude_eq (μ₀ : ℂ) (d : ι → ℂ) (Q : ι → H →ₗ[ℂ] H)
    (final initial : H) :
    htAmplitude μ₀ d Q final initial =
      μ₀ * inner ℂ final initial + ∑ k, d k * inner ℂ final (Q k initial) := by
  simp [htAmplitude, inner_add_right, inner_sum, inner_smul_right]

/-- If the constant dipole vanishes, the squared transition moment is positive exactly when
the coherent sum of the coordinate contributions is nonzero. -/
theorem htIntensity_pos_iff (μ₀ : ℂ) (d : ι → ℂ) (Q : ι → H →ₗ[ℂ] H)
    (final initial : H) (hCondon : μ₀ = 0) :
    0 < ‖htAmplitude μ₀ d Q final initial‖ ^ 2 ↔
      (∑ k, d k * inner ℂ final (Q k initial)) ≠ 0 := by
  rw [htAmplitude_eq, hCondon, zero_mul, zero_add, sq_pos_iff, norm_ne_zero_iff]

/-- For an inner-product-preserving linear map under which the states and a normal coordinate
carry phases `sf`, `si` and `sq`, respectively, a phase mismatch forces that coordinate's
matrix element to vanish. A unitary symmetry is an important physical case. -/
theorem htCoordinate_eq_zero_of_phase_mismatch
    (U : H →ₗᵢ[ℂ] H) (Q : H →ₗ[ℂ] H) (final initial : H) (sf si sq : ℂ)
    (hFinal : U final = sf • final) (hInitial : U initial = si • initial)
    (hCoord : ∀ x, U (Q x) = sq • Q (U x)) (hPhase : star sf * (sq * si) ≠ 1) :
    inner ℂ final (Q initial) = 0 := by
  have hInvariant := U.inner_map_map final (Q initial)
  rw [hFinal, hCoord, hInitial, map_smul, smul_smul, inner_smul_left,
    inner_smul_right, starRingEnd_apply, ← mul_assoc] at hInvariant
  have h : (star sf * (sq * si) - 1) * inner ℂ final (Q initial) = 0 := by
    rw [sub_mul, one_mul, hInvariant, sub_self]
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hPhase)

end Coelestis.VibrationRotation
