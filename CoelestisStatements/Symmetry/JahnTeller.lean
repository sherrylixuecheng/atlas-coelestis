import Mathlib.Analysis.Matrix.Spectrum

/-!
# SY-10 · The finite-block Jahn–Teller instability (statement)

An orbitally degenerate level has unperturbed energy (E_0) on a finite electronic block of
dimension at least two. Along an active distortion, the restricted electronic Hamiltonian
has a nonzero Hermitian linear coupling (V). The finite unitary symmetry average of (V)
vanishes, as for a coupling in a displacement mode with no totally symmetric component.
A scalar elastic energy (k t^2) with (k ge 0) is included in the total energy.

Cyclicity of trace makes (V) traceless. Its real eigenvalues sum to zero and are not all
zero, so there are slopes of both signs. Their eigenvectors give exact branches in the
linear electronic and quadratic elastic model. For sufficiently small positive
displacements, these branches straddle (E_0), ruling out a local minimum of the lowest
energy in the block at the symmetric geometry.

The active mode and its symmetry average are hypotheses. The result concerns the
restricted block and does not classify molecular point groups, derive the active mode
from the nuclear geometry, or control coupling to other electronic levels.

Catalogue: SY-10.1–SY-10.2.
-/
namespace Coelestis.Symmetry

open Matrix WithLp

set_option autoImplicit false

/-- **SY-10.1.** A nonzero traceless Hermitian coupling has both a negative and a positive
eigenvalue. -/
theorem jahn_teller_opposite_slopes {n : Type*} [Fintype n] [DecidableEq n]
    (V : Matrix n n ℂ) (hHerm : V.IsHermitian) (hActive : V ≠ 0) (hTrace : V.trace = 0) :
    (∃ μ : ℝ, μ < 0 ∧ ∃ v : n → ℂ, v ≠ 0 ∧ V *ᵥ v = (μ : ℂ) • v) ∧
    (∃ ν : ℝ, 0 < ν ∧ ∃ v : n → ℂ, v ≠ 0 ∧ V *ᵥ v = (ν : ℂ) • v) := by
  sorry

/-- **SY-10.2.** An active distortion with vanishing symmetry average splits the degenerate block into
branches on either side of the original energy, for all sufficiently small positive displacements. -/
theorem jahn_teller_block_instability {n G : Type*} [Fintype n] [DecidableEq n]
    [Fintype G] [Nonempty G] (_hDegenerate : 2 ≤ Fintype.card n)
    (V : Matrix n n ℂ) (hHerm : V.IsHermitian) (hActive : V ≠ 0)
    (U : G → Matrix.unitaryGroup n ℂ)
    (hSymm : ∑ g, (U g : Matrix n n ℂ) * V * star (U g : Matrix n n ℂ) = 0)
    (E₀ k : ℝ) (hElastic : 0 ≤ k) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ →
      ∃ Elo Ehi : ℝ, Elo < E₀ ∧ E₀ < Ehi ∧
        ∃ vlo vhi : n → ℂ, vlo ≠ 0 ∧ vhi ≠ 0 ∧
          ((((E₀ + k * t ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) + (t : ℂ) • V) *ᵥ vlo =
            (Elo : ℂ) • vlo) ∧
          ((((E₀ + k * t ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) + (t : ℂ) • V) *ᵥ vhi =
            (Ehi : ℂ) • vhi) := by
  sorry

end Coelestis.Symmetry
