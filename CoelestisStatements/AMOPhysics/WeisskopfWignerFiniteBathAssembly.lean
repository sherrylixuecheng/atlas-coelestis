import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# AM-07 · Exact elimination of a finite Weisskopf–Wigner bath

In the rotating frame and single-excitation sector, a finite set of
uncoupled bath modes is coupled to one atomic excitation by a Hermitian
star Hamiltonian. Its diagonal entries are zero for the atomic state
and the actual detunings for bath modes. The off-diagonal pairs are
complex conjugates. The initial state has one atomic excitation and
the bath is empty.

The actual matrix exponential solves the finite Schrödinger initial
value problem. Applying an integrating factor to each bath component
and substituting into the atomic equation gives the exact retarded
Volterra kernel `∑ j, |g j|² exp(−i Δ j u)`. The initial curvature
of the atomic amplitude is minus the total squared coupling.
The bath is finite, and continuum, spectral-linewidth, and Markov limits
are separate.
Catalogue id: AM-07.
-/

set_option autoImplicit false

open Complex Matrix MeasureTheory
open scoped Matrix.Norms.Operator Topology

namespace Coelestis.AMOPhysics

/-- The one-excitation Hamiltonian in the rotating frame. The index
`none` labels the atom and `some j` labels bath mode `j`. -/
noncomputable def weisskopfWignerFiniteBathHamiltonian {ι : Type*} [DecidableEq ι]
    (Δ : ι → ℝ) (g : ι → ℂ) : Matrix (Option ι) (Option ι) ℂ
  | none, none => 0
  | none, some j => star (g j)
  | some j, none => g j
  | some j, some l => if j = l then (Δ j : ℂ) else 0

/-- An excited atom and no bath excitation. -/
def weisskopfWignerFiniteBathInitial {ι : Type*} : Option ι → ℂ
  | none => 1
  | some _ => 0

/-- The actual finite-dimensional evolution under the star Hamiltonian,
with the specified excited-atom initial vector. -/
noncomputable def weisskopfWignerFiniteBathState {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Δ : ι → ℝ) (g : ι → ℂ) (t : ℝ) : Option ι → ℂ :=
  (NormedSpace.exp (t • ((-I : ℂ) • weisskopfWignerFiniteBathHamiltonian Δ g))).mulVec
    weisskopfWignerFiniteBathInitial

/-- Retarded memory kernel of the finite bath, including every complex
coupling through its squared magnitude. -/
noncomputable def weisskopfWignerFiniteBathKernel {ι : Type*} [Fintype ι]
    (Δ : ι → ℝ) (g : ι → ℂ) (u : ℝ) : ℂ :=
  ∑ j, (Complex.normSq (g j) : ℂ) * Complex.exp (-(I * (Δ j : ℂ) * (u : ℂ)))

/-- The finite Hamiltonian is Hermitian and the actual evolution satisfies
the Schrödinger equation and its excited-atom initial data. -/
theorem weisskopfWigner_finite_bath_schrodinger {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Δ : ι → ℝ) (g : ι → ℂ) :
    (weisskopfWignerFiniteBathHamiltonian Δ g).IsHermitian ∧
    weisskopfWignerFiniteBathState Δ g 0 = weisskopfWignerFiniteBathInitial ∧
    ∀ t : ℝ, HasDerivAt (weisskopfWignerFiniteBathState Δ g)
      ((-I : ℂ) • ((weisskopfWignerFiniteBathHamiltonian Δ g).mulVec
        (weisskopfWignerFiniteBathState Δ g t))) t := by
  sorry

/-- Eliminating the actual bath amplitudes gives the finite retarded
Volterra equation, with no supplied memory law. -/
theorem weisskopfWigner_finite_bath_retarded_kernel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Δ : ι → ℝ) (g : ι → ℂ) (t : ℝ) :
    let c := fun s => weisskopfWignerFiniteBathState Δ g s none
    HasDerivAt c (-(∫ s in (0 : ℝ)..t, weisskopfWignerFiniteBathKernel Δ g (t - s) * c s)) t := by
  sorry

/-- The atomic amplitude starts at one, its initial derivative vanishes,
and its second derivative is the negative total squared coupling. -/
theorem weisskopfWigner_finite_bath_initial_curvature {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Δ : ι → ℝ) (g : ι → ℂ) :
    let c := fun s => weisskopfWignerFiniteBathState Δ g s none
    c 0 = 1 ∧ deriv c 0 = 0 ∧
      HasDerivAt (deriv c) (-(∑ j, (Complex.normSq (g j) : ℂ))) 0 := by
  sorry

end Coelestis.AMOPhysics
