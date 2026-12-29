import CoelestisStatements.QuantumFieldTheory.SchwingerDiracSpinBlocks
import CoelestisStatements.QuantumFieldTheory.SchwingerDiracScattering

/-!
# QF-233 · Four-component Dirac scattering with arbitrary incident spin

The chiral Dirac Fourier Hamiltonian evolves a four-component spinor with
longitudinal momentum `k+bt`. In its constant orthonormal spin basis the
two channels obey identical two-component scattering equations. Their
squared norms and positive-energy weights add. A nonzero component can
be normalized before applying the two-component scattering theorem,
while a zero component remains zero. The total outgoing weight is
therefore independent of the incident coherent spin superposition.

The affine energy-projector formula is a spectral projection at nonzero
energy. At the isolated zero-energy crossing in the massless channel
the formula takes the value one-half times the identity by convention.
The asymptotic weights are insensitive to the convention at that point.
Many-body vacuum persistence and asymptotic scattering phases are separate.
-/

set_option autoImplicit false

open Matrix Complex Filter
open scoped Topology

namespace Coelestis.QuantumFieldTheory

/-- The squared spinor norm in the chiral coordinates. -/
def schwingerDiracFourNormSq (ψ : Fin 4 → ℂ) : ℝ :=
  ∑ j, Complex.normSq (ψ j)

/-- The affine positive-energy spectral operator, with the half-identity
convention at zero energy. -/
noncomputable def schwingerDiracFourPositiveProjector (m px py p : ℝ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  ((1 / 2 : ℝ) : ℂ) •
    (1 + ((Real.sqrt (p ^ 2 + (Real.sqrt (m ^ 2 + px ^ 2 + py ^ 2)) ^ 2) : ℝ) : ℂ)⁻¹ •
      schwingerDiracFourHamiltonian m px py p)

/-- The full spinor expectation of the instantaneous positive-energy operator. -/
noncomputable def schwingerDiracFourPositiveWeight (m px py p : ℝ) (ψ : Fin 4 → ℂ) : ℝ :=
  (star ψ ⬝ᵥ (schwingerDiracFourPositiveProjector m px py p *ᵥ ψ)).re

/-- The actual four-component Fourier Dirac equation in a constant longitudinal field. -/
def IsSchwingerDiracFourMode (b k m px py : ℝ) (ψ : ℝ → Fin 4 → ℂ) : Prop :=
  ∀ (t : ℝ) (i : Fin 4), HasDerivAt (fun s => ψ s i)
    (-Complex.I * (schwingerDiracFourHamiltonian m px py (k + b * t) *ᵥ ψ t) i) t

/-- A constant unitary spin basis takes the four-component equation to two
independent copies of the two-component equation. -/
theorem schwinger_dirac_four_mode_blocks (b k m px py : ℝ) (ψ : ℝ → Fin 4 → ℂ)
    (U : Matrix (Fin 4) (Fin 4) ℂ) (hRight : U * Uᴴ = 1)
    (hConj : ∀ p : ℝ, Uᴴ * schwingerDiracFourHamiltonian m px py p * U =
      schwingerDiracSpinDirectSum p (Real.sqrt (m ^ 2 + px ^ 2 + py ^ 2)))
    (hMode : IsSchwingerDiracFourMode b k m px py ψ) :
    let M := Real.sqrt (m ^ 2 + px ^ 2 + py ^ 2)
    let x (t : ℝ) := Uᴴ *ᵥ ψ t
    IsSchwingerDiracMode b k M (fun t => x t 0) (fun t => x t 1) ∧
      IsSchwingerDiracMode b k M (fun t => x t 2) (fun t => x t 3) := by
  sorry

/-- Unitarity preserves the norm and the full energy weight is the sum of
the two channel weights, including for coherent superpositions. -/
theorem schwinger_dirac_four_norm_weight_split (m px py p : ℝ) (ψ : Fin 4 → ℂ)
    (U : Matrix (Fin 4) (Fin 4) ℂ) (hLeft : Uᴴ * U = 1) (hRight : U * Uᴴ = 1)
    (hConj : Uᴴ * schwingerDiracFourHamiltonian m px py p * U =
      schwingerDiracSpinDirectSum p (Real.sqrt (m ^ 2 + px ^ 2 + py ^ 2))) :
    let M := Real.sqrt (m ^ 2 + px ^ 2 + py ^ 2)
    let x := Uᴴ *ᵥ ψ
    schwingerDiracFourNormSq ψ =
      (Complex.normSq (x 0) + Complex.normSq (x 1)) +
        (Complex.normSq (x 2) + Complex.normSq (x 3)) ∧
    schwingerDiracFourPositiveWeight m px py p ψ =
      schwingerPositiveEnergyWeight p M (x 0) (x 1) +
        schwingerPositiveEnergyWeight p M (x 2) (x 3) := by
  sorry

/-- Away from zero energy the full positive-energy operator is a Hermitian
projection and the Hamiltonian acts on its range by the positive energy. -/
theorem schwinger_dirac_four_positive_projector (m px py p : ℝ)
    (hEnergy : 0 < p ^ 2 + (m ^ 2 + px ^ 2 + py ^ 2)) :
    let E := Real.sqrt (p ^ 2 + (m ^ 2 + px ^ 2 + py ^ 2))
    let P := schwingerDiracFourPositiveProjector m px py p
    Pᴴ = P ∧ P * P = P ∧
      schwingerDiracFourHamiltonian m px py p * P = (E : ℂ) • P := by
  sorry

/-- The full positive-energy outgoing probability is the Schwinger
occupation for every normalized incoming four-spinor solution. -/
theorem schwinger_dirac_four_scattering_occupation (b k m px py : ℝ) (hb : 0 < b)
    (ψ : ℝ → Fin 4 → ℂ) (hMode : IsSchwingerDiracFourMode b k m px py ψ)
    (hNorm : schwingerDiracFourNormSq (ψ 0) = 1)
    (hIncoming : Tendsto (fun t => schwingerDiracFourPositiveWeight m px py (k + b * t) (ψ t))
      atBot (𝓝 0)) :
    Tendsto (fun t => schwingerDiracFourPositiveWeight m px py (k + b * t) (ψ t))
      atTop (𝓝 (Real.exp (-Real.pi * (m ^ 2 + px ^ 2 + py ^ 2) / b))) := by
  sorry

end Coelestis.QuantumFieldTheory
