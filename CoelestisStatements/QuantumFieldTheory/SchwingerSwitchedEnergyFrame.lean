import CoelestisStatements.QuantumFieldTheory.SchwingerDiracPairEvolution

/-!
# Switched-field endpoint energy-frame errors (QF-25)

For a crossing channel, kinetic momentum is negative at switch-on
and positive at switch-off. In the corresponding negative-energy
eigenvectors of the two-level Dirac Hamiltonian, the small diabatic
component is bounded by transverse mass divided by the magnitude of
the endpoint momentum. This follows from one row of the eigenvalue
equation and the unit normalization.

The leakage of each physical endpoint vector into the orthogonal
component of the reflection-fixed scattering frame is bounded by
this explicit momentum term and the lower-component norm of the
incoming solution at the relevant time. The finite-time comparison
uses abrupt switching and fixed endpoint energy bases as in
Cohen and McGady, arXiv:0807.1117, Sec. II, equations (7)–(10).
The bounds are for channels crossing the gap inside the pulse.
Uniform tails over transverse momenta and the contributions from
noncrossing and near-endpoint channels require separate estimates.

Catalogue parent: QF-25. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

/-- For normalized negative-energy endpoint eigenvectors, the overlap
with the orthogonal state in each scattering frame is bounded by the
incoming lower-component tail plus the endpoint energy-basis error.
The first two spinors are the physical endpoint eigenvectors. The
last two give incoming-mode values at the start and reflected end. -/
theorem schwinger_switched_energy_frame_leakage (p₀ p₁ M : ℝ)
    (hp₀ : p₀ < 0) (hp₁ : 0 < p₁) (x₀ y₀ x₁ y₁ u₀ v₀ u₁ v₁ : ℂ)
    (hNorm₀ : Complex.normSq x₀ + Complex.normSq y₀ = 1)
    (hNorm₁ : Complex.normSq x₁ + Complex.normSq y₁ = 1)
    (hFrame₀ : Complex.normSq u₀ + Complex.normSq v₀ = 1)
    (hFrame₁ : Complex.normSq u₁ + Complex.normSq v₁ = 1)
    (hEigen₀ : (M : ℂ) * x₀ - (p₀ : ℂ) * y₀ =
      -(Real.sqrt (p₀ ^ 2 + M ^ 2) : ℂ) * y₀)
    (hEigen₁ : (p₁ : ℂ) * x₁ + (M : ℂ) * y₁ =
      -(Real.sqrt (p₁ ^ 2 + M ^ 2) : ℂ) * x₁) :
    ‖v₀ * x₀ - u₀ * y₀‖ ≤ ‖v₀‖ + |M| / (-p₀) ∧
    ‖star u₁ * x₁ - star v₁ * y₁‖ ≤ ‖v₁‖ + |M| / p₁ := by
  sorry

end Coelestis.QuantumFieldTheory
