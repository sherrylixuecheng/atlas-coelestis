import Physlib.QuantumMechanics.HarmonicOscillator.Eigenstates

/-!
# SP-06 · Native harmonic-oscillator spectral Thomas–Reiche–Kuhn sum

For the actual Physlib anisotropic oscillator, the position operator along any
Cartesian coordinate maps a normalized Hermite eigenstate to the two explicit
adjacent states in that coordinate. This is a Schwartz-vector identity, and
hence a Hilbert-space vector identity. The signed oscillator strengths, using
the exact energy gaps, are nᵢ+1 upward and −nᵢ downward. At the lower endpoint
nᵢ=0 the lowering amplitude vanishes.

The two exact neighboring terms sum to one for each reference eigenstate. The
vector identity accounts for the entire position-applied state, even when the
energies are degenerate. No independent completeness statement for the oscillator
spectrum or continuum contribution of other Hamiltonians is used.

Catalogue id: SP-06. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

noncomputable section

open QuantumMechanics QuantumMechanics.SpaceDHilbertSpace Constants MeasureTheory

namespace Coelestis.Spectroscopy

/-- Raise the selected Cartesian occupation by one. -/
def harmonicTRKUp {d : ℕ} (i : Fin d) (n : Fin d → ℕ) : Fin d → ℕ :=
  Function.update n i (n i + 1)

/-- Lower the selected occupation by one, using the natural-number predecessor at zero. -/
def harmonicTRKDown {d : ℕ} (i : Fin d) (n : Fin d → ℕ) : Fin d → ℕ :=
  Function.update n i (n i - 1)

/-- The real coefficient multiplying a neighboring oscillator state for a given ladder weight. -/
def harmonicTRKLadderCoefficient {d : ℕ} (Q : HarmonicOscillator d) (i : Fin d) (a : ℝ) : ℝ :=
  Q.ξ i / Real.sqrt 2 * Real.sqrt a

/-- The native position-applied oscillator eigenstate in its actual Hilbert space. -/
def harmonicTRKPositionState {d : ℕ} (Q : HarmonicOscillator d) (i : Fin d)
    (n : Fin d → ℕ) : Q.HS :=
  schwartzIncl volume (positionCLM i (Q.eigenfunction n))

/-- Signed dimensionless oscillator strength from the native Hilbert-space matrix element. -/
def harmonicTRKStrength {d : ℕ} (Q : HarmonicOscillator d) (i : Fin d)
    (n k : Fin d → ℕ) : ℝ :=
  2 * Q.m / (ℏ : ℝ) ^ 2 * (Q.eigenEnergy k - Q.eigenEnergy n) *
    ‖inner ℂ (Q.eigenstate k : Q.HS) (harmonicTRKPositionState Q i n)‖ ^ 2

/-- The actual Schwartz position image and its Hilbert-space image have exactly the same
two-neighbor decomposition. -/
theorem harmonic_trk_position_neighbors {d : ℕ} (Q : HarmonicOscillator d) (i : Fin d)
    (n : Fin d → ℕ) :
    positionCLM i (Q.eigenfunction n) =
      (harmonicTRKLadderCoefficient Q i (n i) : ℂ) • Q.eigenfunction (harmonicTRKDown i n) +
      (harmonicTRKLadderCoefficient Q i ((n i : ℝ) + 1) : ℂ) •
        Q.eigenfunction (harmonicTRKUp i n) ∧
    harmonicTRKPositionState Q i n =
      (harmonicTRKLadderCoefficient Q i (n i) : ℂ) • (Q.eigenstate (harmonicTRKDown i n) : Q.HS) +
      (harmonicTRKLadderCoefficient Q i ((n i : ℝ) + 1) : ℂ) •
        (Q.eigenstate (harmonicTRKUp i n) : Q.HS) := by
  sorry

/-- The two native matrix elements carry the exact signed oscillator strengths.
All other native matrix elements vanish. At nᵢ=0 the downward matrix element is zero. -/
theorem harmonic_trk_signed_strengths {d : ℕ} (Q : HarmonicOscillator d) (i : Fin d)
    (n : Fin d → ℕ) :
    harmonicTRKStrength Q i n (harmonicTRKUp i n) = (n i : ℝ) + 1 ∧
    harmonicTRKStrength Q i n (harmonicTRKDown i n) = -(n i : ℝ) ∧
    (∀ k : Fin d → ℕ, k ≠ harmonicTRKUp i n → k ≠ harmonicTRKDown i n →
      inner ℂ (Q.eigenstate k : Q.HS) (harmonicTRKPositionState Q i n) = 0) ∧
    (n i = 0 →
      inner ℂ (Q.eigenstate (harmonicTRKDown i n) : Q.HS) (harmonicTRKPositionState Q i n) = 0) := by
  sorry

/-- The signed oscillator-strength series for an arbitrary native Cartesian oscillator
eigenstate has sum one along each Cartesian coordinate. -/
theorem harmonic_trk_spectral_sum {d : ℕ} (Q : HarmonicOscillator d) (i : Fin d)
    (n : Fin d → ℕ) : HasSum (fun k => harmonicTRKStrength Q i n k) 1 := by
  sorry

end Coelestis.Spectroscopy
