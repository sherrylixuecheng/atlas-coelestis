import CoelestisStatements.CondensedMatter.TKNNSingleBandEdgePhases
import Mathlib.MeasureTheory.Integral.Prod

/-!
# CD-12 · TKNN quantization for finitely many individually isolated occupied bands

The pointwise Hamiltonian derivatives are self-adjoint. Each occupied eigenvalue
is distinct from every other eigenvalue at every momentum. On the positively
oriented Brillouin-zone square [0, 2π]², each occupied band is supplied with a C²
frame that agrees with the pointwise eigenbasis and its two momentum derivatives.
Its opposite-edge scalar phases have C¹ real lifts. As in the single-band result,
the functions and their matching hypotheses are stated on the ambient spaces.

Continuity gives integrability of the band curvatures on the square. Linearity
then identifies the total Chern integral with the sum of the single-band integers
from CD-99. The interband Kubo identity gives the conductance in units of e²/h
with h = 2πℏ. Degenerate occupied bands, construction of the supplied gauges, and
derivation of Kubo response from dynamics are outside this version.
-/

set_option autoImplicit false

open MeasureTheory Set BerryGeometry

namespace Coelestis.CondensedMatter

variable {ι H : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The occupied Chern integral is an integer and the interband Kubo Hall
conductance is that integer times e²/h when each occupied band is individually
isolated and has a matching smooth square gauge with opposite-edge phases. -/
theorem tknn_kuboHallConductance_integer_of_band_frames (e hbar : ℝ)
    (data : ℝ × ℝ → PointwiseEigenbasisData (Fin 2) ι H) (occ : Finset ι)
    (hSelf : ∀ k ρ, IsSelfAdjoint ((data k).hamiltonianDerivative ρ))
    (hIsolated : ∀ k, ∀ n ∈ occ, ∀ m, m ≠ n → (data k).energy m ≠ (data k).energy n)
    (φ : ι → ℝ × ℝ → H) (α β : ι → ℝ → ℝ)
    (hSmooth : ∀ n ∈ occ, ContDiff ℝ 2 (φ n))
    (hFrame : ∀ n ∈ occ, ∀ k, (data k).eigenbasis n = φ n k)
    (hDx : ∀ n ∈ occ, ∀ k, (data k).eigenvectorDerivative 0 n = fderiv ℝ (φ n) k (1, 0))
    (hDy : ∀ n ∈ occ, ∀ k, (data k).eigenvectorDerivative 1 n = fderiv ℝ (φ n) k (0, 1))
    (hα : ∀ n ∈ occ, ContDiff ℝ 1 (α n)) (hβ : ∀ n ∈ occ, ContDiff ℝ 1 (β n))
    (hRight : ∀ n ∈ occ, ∀ y : ℝ,
      φ n (2 * Real.pi, y) = Complex.exp ((α n y : ℂ) * Complex.I) • φ n (0, y))
    (hTop : ∀ n ∈ occ, ∀ x : ℝ,
      φ n (x, 2 * Real.pi) = Complex.exp ((β n x : ℂ) * Complex.I) • φ n (x, 0)) :
    ∃ C : ℤ, occupiedChernIntegral data occ = C ∧
      kuboHallConductance e hbar data occ = e ^ 2 / (2 * Real.pi * hbar) * C := by
  sorry

end Coelestis.CondensedMatter
