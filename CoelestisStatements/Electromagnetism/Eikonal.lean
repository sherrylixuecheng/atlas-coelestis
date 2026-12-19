import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Eikonal equation from the scalar Helmholtz equation (EL-15)

In Cartesian coordinates on ℝᵈ, take a scalar monochromatic field
`uₖ(x) = A(x) exp(i k S(x))`, with real phase `S`, complex amplitude `A`, real
refractive index `n`, and vacuum wavenumber `k`. The amplitude, phase and index are
independent of `k`. At the observation point, the amplitude and phase are twice
continuously differentiable on each coordinate line through the point.

Twice differentiating the ansatz gives terms of orders `k²`, `k`, and `1`.
Removing the phase and dividing the Helmholtz residual by `k²` leaves a pointwise
limit `A(x) (n(x)² - ∑ⱼ (∂ⱼ S(x))²)` as `k → +∞`. Where the amplitude is nonzero,
vanishing of the normalized residual in the limit is equivalent to the eikonal
equation. The scalar Helmholtz model is the starting point. Frequency-dependent
amplitudes, construction of solutions and behavior at caustics are outside this model.
-/

set_option autoImplicit false

open Filter
open scoped Topology BigOperators

namespace Coelestis.Electromagnetism

/-- The scalar amplitude–phase ansatz at vacuum wavenumber `k`. -/
noncomputable def eikonalWave {d : ℕ} (A : (Fin d → ℝ) → ℂ) (S : (Fin d → ℝ) → ℝ)
    (k : ℝ) (x : Fin d → ℝ) : ℂ :=
  A x * Complex.exp (Complex.I * (k : ℂ) * (S x : ℂ))

/-- The sum of squared Cartesian line derivatives of the phase. For a differentiable
phase this is the squared Euclidean norm of its gradient. -/
noncomputable def eikonalGradientSq {d : ℕ} (S : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ j, (deriv (fun t ↦ S (Function.update x j t)) (x j)) ^ 2

/-- The Helmholtz residual `Δuₖ + k² n² uₖ`, scaled by `k⁻²` and demodulated
by the inverse phase factor. The Cartesian Laplacian is the sum of second line derivatives. -/
noncomputable def eikonalResidual {d : ℕ} (A : (Fin d → ℝ) → ℂ)
    (S n : (Fin d → ℝ) → ℝ) (k : ℝ) (x : Fin d → ℝ) : ℂ :=
  Complex.exp (-(Complex.I * (k : ℂ) * (S x : ℂ))) *
    (((k⁻¹ : ℝ) : ℂ) ^ 2 *
      (∑ j, deriv (deriv (fun t ↦ eikonalWave A S k (Function.update x j t))) (x j)) +
      (n x : ℂ) ^ 2 * eikonalWave A S k x)

/-- The demodulated, normalized Helmholtz residual converges to the amplitude times
the eikonal defect in the short-wavelength limit. -/
theorem tendsto_eikonalResidual {d : ℕ} (A : (Fin d → ℝ) → ℂ)
    (S n : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ)
    (hA : ∀ j : Fin d, ContDiff ℝ 2 (fun t ↦ A (Function.update x j t)))
    (hS : ∀ j : Fin d, ContDiff ℝ 2 (fun t ↦ S (Function.update x j t))) :
    Tendsto (fun k ↦ eikonalResidual A S n k x) atTop
      (𝓝 (A x * (((n x) ^ 2 - eikonalGradientSq S x : ℝ) : ℂ))) := by
  sorry

/-- At a point of nonzero amplitude, the scaled Helmholtz residual tends to zero
if and only if the phase satisfies the eikonal equation. -/
theorem eikonal_of_shortWavelength_iff {d : ℕ} (A : (Fin d → ℝ) → ℂ)
    (S n : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ)
    (hA : ∀ j : Fin d, ContDiff ℝ 2 (fun t ↦ A (Function.update x j t)))
    (hS : ∀ j : Fin d, ContDiff ℝ 2 (fun t ↦ S (Function.update x j t)))
    (hNonzero : A x ≠ 0) :
    Tendsto (fun k ↦ eikonalResidual A S n k x) atTop (𝓝 0) ↔
      eikonalGradientSq S x = (n x) ^ 2 := by
  sorry

end Coelestis.Electromagnetism
