import ChemPaperLib.StatisticalMechanics.BoltzmannGibbs
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# MD-12 · Thermodynamic integration on a finite state space (statement)

**Theory (Kirkwood 1935).** Let the energy of every microstate depend on a coupling parameter
`λ`. The Helmholtz free energy `F(λ) = -(1/β) log Σₓ exp(-β U_λ(x))` then changes with `λ` at the
rate of the canonical average of `∂U/∂λ`:

  `dF/dλ = ⟨∂U/∂λ⟩_λ`,

and integrating from `λ = 0` to `λ = 1` gives the thermodynamic integration formula
`F(1) - F(0) = ∫₀¹ ⟨∂U/∂λ⟩_λ dλ`. For the linear (alchemical) path
`U_λ = (1 - λ) U₀ + λ U₁` the integrand is `⟨U₁ - U₀⟩_λ`, its slope is
`-β Var_λ(U₁ - U₀) ≤ 0`, so `F` is concave in `λ`.

**Setting.** A nonempty finite set `X` of microstates (classical configurations or energy
levels counted with their degeneracy as separate states), a fixed inverse temperature `β > 0`,
and a real energy family `U : ℝ → X → ℝ`. Partition function, Boltzmann probabilities and free
energy are those of FormalChem (`ChemPaperLib.StatisticalMechanics.BoltzmannGibbs`: `Z`, `boltz`,
`freeEnergy`), applied to the energies `U λ`. The canonical average of an observable `A` is
`canonicalAvg β E A = Σₓ boltz β E x * A x`.

**Assumptions.** For the derivative formula: at the given `λ`, every `λ ↦ U λ x` has derivative
`dU λ x`. For the integrated formula: this holds at every `λ ∈ [0, 1]` (two-sided derivatives,
also at the endpoints) and every `λ ↦ dU λ x` is continuous on `[0, 1]` (a C¹ family).

**Not covered.** Continuous configuration spaces (Boltzmann integrals), quantum Hamiltonians
`H(λ)` (Hellmann–Feynman for `tr e^{-βH}`), endpoint singularities (soft-core potentials,
particle creation with `U → ∞`), and numerical quadrature error.

**Proof sketch.** `Z(λ)` is a finite sum of `exp(-β U_λ(x))`, with derivative
`Σₓ exp(-β U_λ(x)) (-β ∂U/∂λ)`; dividing by `Z` and by `-β` gives the average. The integrated
form is the fundamental theorem of calculus, the integrand being continuous on `[0, 1]`. On the
linear path, differentiating the Boltzmann weights gives `-β` times the variance.

This file is a statement only: the proofs are `sorry` and it is never part of the default
build. The proofs live in `Coelestis/ClassicalDynamics/ThermodynamicIntegration.lean` under the
same names, and `lake comparator` checks that they prove exactly these statements.

Catalogue id MD-12 (propositions MD-12.1 to MD-12.5).
-/

namespace Coelestis.ClassicalDynamics

open ChemPaperLib.StatisticalMechanics.BoltzmannGibbs
open scoped BigOperators

variable {X : Type*} [Fintype X] [Nonempty X]

/-- Canonical average `⟨A⟩ = Σₓ p(x) A(x)` of an observable `A` in the Boltzmann distribution of
the energies `E` at inverse temperature `β`. -/
noncomputable def canonicalAvg (β : ℝ) (E A : X → ℝ) : ℝ := ∑ x, boltz β E x * A x

/-- Canonical variance `⟨(A - ⟨A⟩)²⟩` of an observable `A`. -/
noncomputable def canonicalVar (β : ℝ) (E A : X → ℝ) : ℝ :=
  ∑ x, boltz β E x * (A x - canonicalAvg β E A) ^ 2

/-- Linear interpolation `U_λ = (1 - λ) U₀ + λ U₁` between two energy functions. -/
def linearPath (U₀ U₁ : X → ℝ) (l : ℝ) : X → ℝ := fun x => (1 - l) * U₀ x + l * U₁ x

/-- **MD-12.1 · Thermodynamic integration, differential form.** If every microstate energy
`U λ x` has derivative `dU λ x` at `λ`, then the free energy `F(λ) = -(1/β) log Z(λ)` has
derivative `⟨∂U/∂λ⟩_λ` at `λ`. -/
theorem freeEnergy_hasDerivAt_canonicalAvg (β : ℝ) (hβ : 0 < β) (U dU : ℝ → X → ℝ) (l : ℝ)
    (hU : ∀ x, HasDerivAt (fun s => U s x) (dU l x) l) :
    HasDerivAt (fun s => freeEnergy β (U s)) (canonicalAvg β (U l) (dU l)) l := by
  sorry

/-- **MD-12.2 · Thermodynamic integration, integrated form.** For a C¹ family of energies on
`[0, 1]` (derivative `dU λ x` at every `λ ∈ [0, 1]`, continuous in `λ` there),
`F(1) - F(0) = ∫₀¹ ⟨∂U/∂λ⟩_λ dλ`. -/
theorem freeEnergy_sub_eq_integral_canonicalAvg (β : ℝ) (hβ : 0 < β) (U dU : ℝ → X → ℝ)
    (hU : ∀ l ∈ Set.Icc (0 : ℝ) 1, ∀ x, HasDerivAt (fun s => U s x) (dU l x) l)
    (hdU : ∀ x, ContinuousOn (fun l => dU l x) (Set.Icc 0 1)) :
    freeEnergy β (U 1) - freeEnergy β (U 0) =
      ∫ l in (0 : ℝ)..1, canonicalAvg β (U l) (dU l) := by
  sorry

/-- **MD-12.3 · Linear-path thermodynamic integration.** For `U_λ = (1 - λ) U₀ + λ U₁`,
`F[U₁] - F[U₀] = ∫₀¹ ⟨U₁ - U₀⟩_λ dλ`. -/
theorem freeEnergy_sub_eq_integral_linearPath (β : ℝ) (hβ : 0 < β) (U₀ U₁ : X → ℝ) :
    freeEnergy β U₁ - freeEnergy β U₀ =
      ∫ l in (0 : ℝ)..1, canonicalAvg β (linearPath U₀ U₁ l) (fun x => U₁ x - U₀ x) := by
  sorry

/-- **MD-12.4 · Curvature on the linear path.** The slope `⟨U₁ - U₀⟩_λ` of the free energy
along the linear path has derivative `-β Var_λ(U₁ - U₀)`. -/
theorem canonicalAvg_linearPath_hasDerivAt (β : ℝ) (hβ : 0 < β) (U₀ U₁ : X → ℝ) (l : ℝ) :
    HasDerivAt (fun s => canonicalAvg β (linearPath U₀ U₁ s) (fun x => U₁ x - U₀ x))
      (-(β * canonicalVar β (linearPath U₀ U₁ l) (fun x => U₁ x - U₀ x))) l := by
  sorry

/-- **MD-12.5 · Concavity of the free energy on the linear path.** `λ ↦ F[(1 - λ) U₀ + λ U₁]`
is concave on `ℝ`, since its second derivative is `-β Var_λ(U₁ - U₀) ≤ 0`. -/
theorem freeEnergy_linearPath_concaveOn (β : ℝ) (hβ : 0 < β) (U₀ U₁ : X → ℝ) :
    ConcaveOn ℝ Set.univ (fun l => freeEnergy β (linearPath U₀ U₁ l)) := by
  sorry

end Coelestis.ClassicalDynamics
