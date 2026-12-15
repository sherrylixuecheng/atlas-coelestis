import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Exact Egorov covariance for a finite phase-space shear (QD-14)

Positions and momenta are taken modulo a positive integer n. With the
standard additive character χ, mode (a,b) corresponds to χ(2bq-ap).
Its Weyl matrix has entry χ(b(i+j)) when i=j+a and zero otherwise.
The quantum step U is diagonal with entry χ(q²) and the classical step
sends (q,p) to (q,p+2q). In Heisenberg convention U† A U, the phase
difference j²-i² = -a(i+j) sends Weyl mode (a,b) to (a,b-a).
Reindexing the finite sum gives exact covariance for every Fourier array.
For odd n the labels (a,b) index the full Fourier grid since 2 is invertible.
The continuum theorem and semiclassical remainder estimates lie outside
this finite, discrete-time model.
-/

namespace Coelestis.QuantumDynamics

open scoped BigOperators Matrix

variable {n : ℕ} [NeZero n]

/-- Matrix representing the phase-space Fourier mode indexed by (a,b). -/
noncomputable def shearWeylMode (a b : ZMod n) : Matrix (ZMod n) (ZMod n) ℂ :=
  fun i j => if i = j + a then ZMod.stdAddChar (b * (i + j)) else 0

/-- The diagonal quantum step implementing the shear. -/
noncomputable def shearChirp : Matrix (ZMod n) (ZMod n) ℂ :=
  Matrix.diagonal (fun q => ZMod.stdAddChar (q ^ 2))

/-- Fourier coefficients of the pullback by (q,p) ↦ (q,p+2q). -/
def shearFourierPullback (c : ZMod n × ZMod n → ℂ) (k : ZMod n × ZMod n) : ℂ :=
  c (k.1, k.2 + k.1)

/-- Classical symbol with Fourier modes indexed by (a,b). -/
noncomputable def shearFourierSymbol (c : ZMod n × ZMod n → ℂ) (q p : ZMod n) : ℂ :=
  ∑ k, c k * ZMod.stdAddChar (2 * k.2 * q - k.1 * p)

/-- Weyl quantization given the Fourier coefficients. -/
noncomputable def shearWeylQuantization (c : ZMod n × ZMod n → ℂ) :
    Matrix (ZMod n) (ZMod n) ℂ :=
  ∑ k, c k • shearWeylMode k.1 k.2

/-- The chirp step is unitary. -/
theorem shearChirp_unitary :
    (shearChirp (n := n))ᴴ * shearChirp = 1 ∧
      shearChirp * (shearChirp (n := n))ᴴ = 1 := by
  sorry

/-- Shifting the Fourier coefficients evaluates the symbol at the sheared phase point. -/
theorem shearFourierSymbol_pullback (c : ZMod n × ZMod n → ℂ) (q p : ZMod n) :
    shearFourierSymbol c q (p + 2 * q) =
      shearFourierSymbol (shearFourierPullback c) q p := by
  sorry

/-- Exact Heisenberg covariance for the quantized finite shear. -/
theorem egorov_finite_shear (c : ZMod n × ZMod n → ℂ) :
    (shearChirp (n := n))ᴴ * shearWeylQuantization c * shearChirp =
      shearWeylQuantization (shearFourierPullback c) := by
  sorry

end Coelestis.QuantumDynamics
