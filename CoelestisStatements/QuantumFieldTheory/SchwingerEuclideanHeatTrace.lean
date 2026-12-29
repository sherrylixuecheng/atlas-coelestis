import CoelestisStatements.ParticlePhysics.AxialAnomalyTorusL2Index
import CoelestisStatements.QuantumFieldTheory.SchwingerProperTimeContour
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.MeasureTheory.Integral.ExpDecay
import LeanCondensedMatter.Math.OperatorAlgebra.TraceClass.Spectral
import LeanCondensedMatter.Math.OperatorTheory.Diagonal

/-!
# Spectral origin of the spinor Schwinger proper-time factor

On each positive-flux magnetic torus the actual smooth two-component
Dirac operator squares to the two supersymmetric Landau ladders
with squared energies `2Kℓ` and `2K(ℓ+1)`. On the product of two
such tori, the four-component Dirac square adds their energies.
The existing product Landau basis is orthonormal and complete, so
its Boltzmann weights define a trace-class heat operator. Dividing
its canonical trace by the four-volume gives the two-plane spinor
heat density. Taking one field to zero supplies the pure magnetic
normalization.

Dunne, arXiv:hep-th/0406216, Eqs. (1.2), (1.18), and (1.23),
describes the magnetic and electric proper-time prescriptions.
The magnetic spectral factor continues clockwise to the electric
cotangent factor. Positive-real proper-time poles approach the axis
from below on this continuation, agreeing with the upper indentation
in the causal contour. The continuum in–out determinant and its
identification with this continuation are outside the spectral result.

Catalogue parent QF-25. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Complex Filter Set Coelestis.ParticlePhysics ContinuousLinearMap
open scoped Topology BigOperators InnerProductSpace TensorProduct

namespace Coelestis.QuantumFieldTheory

/-- The squared eigenvalue of the smooth magnetic torus Dirac operator
in its actual flux-indexed spinor basis. -/
theorem schwinger_torus_dirac_square_eigen {K Lx Ly : ℝ}
    [Fact (0 < Lx)] [Fact (0 < Ly)] (hK : 0 < K)
    (N : ℕ) (hN : 0 < N) (hFlux : K * Lx * Ly = 2 * Real.pi * N)
    (i : Bool × (ℕ × Fin N)) :
    (l2Dirac K Lx Ly * l2Dirac K Lx Ly) (torusLandauSpinor hK N hN hFlux i) =
      ((2 * K * ((torusLandauBlock N i).1 : ℝ) : ℝ) : ℂ) • torusLandauSpinor hK N hN hFlux i := by
  sorry

/-- The spectral heat operator on the actual complete two-plane Dirac
square eigenbasis has the canonical trace with the two flux
multiplicities. The heat trace is specified through a basis of
eigenvectors of the smooth operator. -/
theorem schwinger_two_plane_euclidean_heat_trace
    {K₁ K₂ L₀ L₁ L₂ L₃ : ℝ} [Fact (0 < L₀)] [Fact (0 < L₁)] [Fact (0 < L₂)] [Fact (0 < L₃)]
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (N₁ N₂ : ℕ) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (hFlux₁ : K₁ * L₀ * L₁ = 2 * Real.pi * N₁)
    (hFlux₂ : K₂ * L₂ * L₃ = 2 * Real.pi * N₂) (s : ℝ) (hs : 0 < s) :
    let I := (Bool × (ℕ × Fin N₁)) × (Bool × (ℕ × Fin N₂))
    let V := (TorusL2 K₁ L₀ L₁) ⊗[ℂ] (TorusL2 K₂ L₂ L₃)
    let H := UniformSpace.Completion V
    let D := dirac4 (l2Dirac K₁ L₀ L₁) (l2Chirality K₁ L₀ L₁) (l2Dirac K₂ L₂ L₃)
    let w := fun i : I => torusLandauSpinor hK₁ N₁ hN₁ hFlux₁ i.1 ⊗ₜ[ℂ]
      torusLandauSpinor hK₂ N₂ hN₂ hFlux₂ i.2
    let E := fun i : I =>
      2 * K₁ * ((torusLandauBlock N₁ i.1).1 : ℝ) + 2 * K₂ * ((torusLandauBlock N₂ i.2).1 : ℝ)
    (∀ i, (D * D) (w i) = (E i : ℂ) • w i) ∧
    ∃ (basis : HilbertBasis I ℂ H) (T : H →L[ℂ] H),
      (∀ i, basis i = ((w i : V) : H)) ∧
      (∀ i, T (basis i) = (Real.exp (-s * E i) : ℂ) • basis i) ∧
      ∃ hTrace : IsTraceClass T,
        hTrace.trace / ((L₀ * L₁ * L₂ * L₃ : ℝ) : ℂ) =
          ((K₁ * K₂ / (4 * Real.pi ^ 2) *
            (Real.cosh (K₁ * s) / Real.sinh (K₁ * s)) *
            (Real.cosh (K₂ * s) / Real.sinh (K₂ * s)) : ℝ) : ℂ) := by
  sorry

/-- Sending the second field to zero in the trace density yields the
pure magnetic heat factor, with four free spinor components. -/
theorem schwinger_pure_magnetic_heat_trace_limit (K s : ℝ) (hK : 0 < K) (hs : 0 < s) :
    Tendsto (fun k : ℝ => K * k / (4 * Real.pi ^ 2) *
      (Real.cosh (K * s) / Real.sinh (K * s)) * (Real.cosh (k * s) / Real.sinh (k * s)))
      (𝓝[>] 0) (𝓝 (4 / (4 * Real.pi * s) ^ 2 *
        (K * s * Real.cosh (K * s) / Real.sinh (K * s)))) := by
  sorry

/-- The vacuum and charge terms are the constant and quadratic terms
of the normalized spectral heat factor. The first retained term is
`-x⁴/45`, yielding a locally integrable magnetic proper-time density
after the subtraction. -/
theorem schwinger_magnetic_heat_subtraction_limit :
    Tendsto (fun x : ℝ => (x * Real.cosh x / Real.sinh x - 1 - x ^ 2 / 3) / x ^ 4)
      (𝓝[>] 0) (𝓝 (-1 / 45)) := by
  sorry

/-- The real proper-time mass factor and the vacuum and charge
subtractions applied to the pure magnetic spinor heat density. -/
noncomputable def schwingerMagneticProperTimeKernel (K : ℂ) (m : ℝ) (z : ℂ) : ℂ :=
  -(Complex.exp (-(m : ℂ) ^ 2 * z) / (8 * (Real.pi : ℂ) ^ 2 * z ^ 3)) *
    (K * z * Complex.cosh (K * z) / Complex.sinh (K * z) - 1 - (K * z) ^ 2 / 3)

/-- The real magnetic kernel is minus one half the mass-damped
spectral heat density divided by proper time, with the vacuum
density and quadratic charge term removed. -/
theorem schwinger_magnetic_kernel_from_heat_density (K m s : ℝ) (hs : 0 < s) :
    (schwingerMagneticProperTimeKernel (K : ℂ) m (s : ℂ)).re =
      -(Real.exp (-m ^ 2 * s) / (2 * s)) *
        (4 / (4 * Real.pi * s) ^ 2 * (K * s * Real.cosh (K * s) / Real.sinh (K * s)) -
          4 / (4 * Real.pi * s) ^ 2 - K ^ 2 / (12 * Real.pi ^ 2)) := by
  sorry

/-- The clockwise field rotation replaces the hyperbolic kernel by the
electric cotangent kernel and reverses the sign of the quadratic
subtraction. -/
theorem schwinger_magnetic_proper_time_rotate (b m : ℝ) (z : ℂ) :
    schwingerMagneticProperTimeKernel (-(b : ℂ) * Complex.I) m z =
      schwingerProperTimeKernel b m z := by
  sorry

/-- The magnetic integrand has a clockwise boundary value at every
proper-time point off the electric poles. -/
theorem schwinger_electric_kernel_clockwise_boundary (b m : ℝ) (z : ℂ)
    (hz : Complex.sin ((b : ℂ) * z) ≠ 0) :
    Tendsto (fun ε : ℝ => schwingerMagneticProperTimeKernel
      ((ε : ℂ) - (b : ℂ) * Complex.I) m z) (𝓝[>] 0) (𝓝 (schwingerProperTimeKernel b m z)) := by
  sorry

/-- The `n`-th positive-real pole of the continued heat factor moves
below the real axis when the field approaches (-i b) clockwise
from the positive real half-plane. -/
theorem schwinger_rotated_proper_time_pole_below (b ε : ℝ) (hb : 0 < b)
    (hε : 0 < ε) (n : ℕ) :
    let K := (ε : ℂ) - (b : ℂ) * Complex.I
    let z := -(((n + 1 : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I / K
    Complex.sinh (K * z) = 0 ∧ 0 < z.re ∧ z.im < 0 := by
  sorry

/-- On the clockwise approach the continued kernel has no proper-time
poles in the closed upper half-plane to the right of the origin. -/
theorem schwinger_clockwise_heat_denominator_ne_zero (b ε : ℝ) (hb : 0 < b)
    (hε : 0 < ε) (z : ℂ) (hz : 0 < z.re) (hzi : 0 ≤ z.im) :
    Complex.sinh (((ε : ℂ) - (b : ℂ) * Complex.I) * z) ≠ 0 := by
  sorry

open MeasureTheory

/-- Heat-regularized logarithm of a positive eigenvalue, with a lower
proper-time cutoff. Taking a difference cancels the common spectral
normalization. -/
noncomputable def schwingerEuclideanHeatLog (cutoff eigenvalue : ℝ) : ℝ :=
  -(∫ s in Set.Ioi cutoff, Real.exp (-s * eigenvalue) / s)

/-- The heat-regularized log of the mass-shifted actual two-plane Dirac
square is a trace-class diagonal operator. Its trace density is the
proper-time integral of the previously derived spectral heat density. -/
theorem schwinger_two_plane_euclidean_heat_log_trace
    {K₁ K₂ L₀ L₁ L₂ L₃ : ℝ} [Fact (0 < L₀)] [Fact (0 < L₁)] [Fact (0 < L₂)] [Fact (0 < L₃)]
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (N₁ N₂ : ℕ) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (hFlux₁ : K₁ * L₀ * L₁ = 2 * Real.pi * N₁)
    (hFlux₂ : K₂ * L₂ * L₃ = 2 * Real.pi * N₂) (m cutoff : ℝ) (hm : 0 < m) (hCutoff : 0 < cutoff) :
    let I := (Bool × (ℕ × Fin N₁)) × (Bool × (ℕ × Fin N₂))
    let V := (TorusL2 K₁ L₀ L₁) ⊗[ℂ] (TorusL2 K₂ L₂ L₃)
    let H := UniformSpace.Completion V
    let w := fun i : I => torusLandauSpinor hK₁ N₁ hN₁ hFlux₁ i.1 ⊗ₜ[ℂ]
      torusLandauSpinor hK₂ N₂ hN₂ hFlux₂ i.2
    let E := fun i : I =>
      2 * K₁ * ((torusLandauBlock N₁ i.1).1 : ℝ) + 2 * K₂ * ((torusLandauBlock N₂ i.2).1 : ℝ)
    ∃ (basis : HilbertBasis I ℂ H) (T : H →L[ℂ] H),
      (∀ i, basis i = ((w i : V) : H)) ∧
      (∀ i, T (basis i) = (schwingerEuclideanHeatLog cutoff (m ^ 2 + E i) : ℂ) • basis i) ∧
      ∃ hTrace : IsTraceClass T,
        hTrace.trace / ((L₀ * L₁ * L₂ * L₃ : ℝ) : ℂ) =
          ((-(∫ s in Set.Ioi cutoff, Real.exp (-s * m ^ 2) / s *
            (K₁ * K₂ / (4 * Real.pi ^ 2) *
              (Real.cosh (K₁ * s) / Real.sinh (K₁ * s)) *
              (Real.cosh (K₂ * s) / Real.sinh (K₂ * s)))) : ℝ) : ℂ) := by
  sorry

/-- The spinor heat density per four-volume, using either positive
flux in each plane before taking the weak-field limits. -/
noncomputable def schwingerEuclideanHeatDensity (K₁ K₂ s : ℝ) : ℝ :=
  (K₁ * Real.cosh (K₁ * s) / Real.sinh (K₁ * s)) *
    (K₂ * Real.cosh (K₂ * s) / Real.sinh (K₂ * s)) / (4 * Real.pi ^ 2)

/-- At fixed positive proper-time cutoff, first subtract the weak-field
vacuum trace density from the magnetic trace density. Sending the
spectator and reference fields to zero after the explicit charge
subtraction gives the magnetic proper-time integral. The two heat
densities are those of the regulated Dirac-square trace logarithms. -/
theorem schwinger_euclidean_relative_heat_log_limit (K m cutoff : ℝ)
    (hK : 0 < K) (hm : 0 < m) (hCutoff : 0 < cutoff) :
    Tendsto (fun k : ℝ => ∫ s in Set.Ioi cutoff,
      -(Real.exp (-s * m ^ 2) / (2 * s)) *
        (schwingerEuclideanHeatDensity K k s - schwingerEuclideanHeatDensity k k s -
          K ^ 2 / (12 * Real.pi ^ 2))) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ s in Set.Ioi cutoff, (schwingerMagneticProperTimeKernel (K : ℂ) m (s : ℂ)).re)) := by
  sorry

end Coelestis.QuantumFieldTheory
