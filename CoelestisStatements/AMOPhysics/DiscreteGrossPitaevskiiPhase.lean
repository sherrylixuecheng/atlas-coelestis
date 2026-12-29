import Mathlib
import CoelestisStatements.AMOPhysics.DiscreteGrossPitaevskiiGroundState

/-!
# AM-27 · Finite-lattice Gross–Pitaevskii ground state: connected hopping, complex phase, trap

Setting: a nonempty finite lattice `ι`, an arbitrary real site potential `V`, a symmetric
nonnegative hopping matrix `w` whose positive entries connect the lattice, and a repulsive
on-site coupling `g > 0`. Real amplitudes use `discreteGPEnergy` (AM-42). Complex amplitudes
`ψ : ι → ℂ` of unit squared mass `∑ ‖ψ i‖ ^ 2 = 1` use

`discreteGPEnergyComplex V w g ψ = ∑ (V i ‖ψ i‖² + g/2 ‖ψ i‖⁴) - ∑∑ w i j Re (conj (ψ i) ψ j)`,

which equals `discreteGPEnergy` on real amplitudes.

`DiscreteGrossPitaevskiiGroundState` proves uniqueness only up to a real sign and only when
every pair of distinct sites is joined by positive hopping. That excludes the nearest-neighbour
hopping of a finite-difference Laplacian. This module removes both restrictions:

* `discrete_gp_minimizer_connected`: a supplied positive stationary state is the unique real
  minimizer up to sign when the hopping graph is only connected (the density term forces
  `v i ^ 2 = u i ^ 2`, the hopping term forces equal ratios along edges, and connectivity
  carries the common sign across the lattice).
* `discrete_gp_ground_state_unique_connected`: existence, positivity, stationarity and real
  uniqueness up to sign on a connected lattice.
* `discrete_gp_complex_ground_state`: for complex amplitudes the positive ground state is a
  minimizer, and the minimizers are exactly its multiples by a unit complex number (uniqueness
  up to a global phase). Proof: `|ψ|` lowers the energy (`Re (conj a b) ≤ |a| |b|`), so `|ψ|`
  is a real minimizer and equals `u`; equality in the hopping term along each edge gives
  `ψ j u i = ψ i u j`, and connectivity makes `ψ i / u i` constant.
* `discrete_gp_complex_minimizer_stationary`: every complex minimizer solves the complex
  stationary equation `V ψ - w ψ + g |ψ|² ψ = μ ψ`.
* `discrete_gp_harmonic_chain_ground_state`: the same conclusion for the finite-difference
  harmonic trap on `n + 1` grid points with spacing `a` and Dirichlet walls
  (`fdHarmonicPotential`, nearest-neighbour hopping `1 / (2 a²)`, units `ħ = m = 1`).

Not covered: the continuum problem on `ℝ³` (existence in `H¹`, decay and regularity of the
minimizer, the Euler–Lagrange equation as a PDE), convergence of the lattice ground state to the
continuum one as `a → 0` and `n a → ∞`, and the dilute many-body limit.
-/

set_option autoImplicit false

namespace Coelestis.AMOPhysics

open scoped BigOperators ComplexConjugate

variable {ι : Type*} [Fintype ι]

/-- Discrete Gross–Pitaevskii energy with complex amplitudes. The hopping sum runs over
ordered pairs and uses `Re (conj (ψ i) * ψ j)`. -/
noncomputable def discreteGPEnergyComplex (V : ι → ℝ) (w : ι → ι → ℝ) (g : ℝ)
    (ψ : ι → ℂ) : ℝ :=
  (∑ i, (V i * ‖ψ i‖ ^ 2 + g / 2 * ‖ψ i‖ ^ 4)) - ∑ i, ∑ j, w i j * (conj (ψ i) * ψ j).re

/-- Nearest-neighbour hopping of strength `τ` on the chain `0, 1, …, n`. -/
def chainHopping (n : ℕ) (τ : ℝ) (i j : Fin (n + 1)) : ℝ :=
  if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then τ else 0

/-- Finite-difference harmonic trap on the grid `x i = a (i - n / 2)`: the diagonal kinetic
term `1 / a²` of `-½ Δ` plus `½ ω² x²` (units `ħ = m = 1`). -/
noncomputable def fdHarmonicPotential (n : ℕ) (a ω : ℝ) (i : Fin (n + 1)) : ℝ :=
  1 / a ^ 2 + ω ^ 2 / 2 * (a * ((i : ℝ) - n / 2)) ^ 2

/-! ### Real amplitudes on a connected lattice -/

/-- A positive stationary state is the unique real minimizer up to sign when the hopping graph
is connected and the on-site coupling is repulsive. -/
theorem discrete_gp_minimizer_connected (V : ι → ℝ) (w : ι → ι → ℝ) (g μ : ℝ)
    (u v : ι → ℝ) (hsymm : ∀ i j, w i j = w j i) (hw : ∀ i j, 0 ≤ w i j)
    (hconnected : ∀ i j, Relation.ReflTransGen (fun a b => 0 < w a b) i j)
    (hg : 0 < g) (hu : ∀ i, 0 < u i) (hMass : ∑ i, v i ^ 2 = ∑ i, u i ^ 2)
    (hStationary : ∀ i, V i * u i - (∑ j, w i j * u j) + g * u i ^ 3 = μ * u i) :
    discreteGPEnergy V w g u ≤ discreteGPEnergy V w g v ∧
      (discreteGPEnergy V w g v = discreteGPEnergy V w g u ↔ v = u ∨ v = -u) := by
  sorry

/-- On a connected finite lattice with repulsive coupling, the GP ground state exists, is strictly
positive and stationary, and every normalized real minimizer equals it up to an overall sign. -/
theorem discrete_gp_ground_state_unique_connected [Nonempty ι]
    (V : ι → ℝ) (w : ι → ι → ℝ) (g : ℝ)
    (hsymm : ∀ i j, w i j = w j i) (hw : ∀ i j, 0 ≤ w i j)
    (hconnected : ∀ i j, Relation.ReflTransGen (fun a b => 0 < w a b) i j) (hg : 0 < g) :
    ∃ u : ι → ℝ, (∀ i, 0 < u i) ∧ ∑ i, u i ^ 2 = 1 ∧
      (∃ μ : ℝ, ∀ i, V i * u i - (∑ j, w i j * u j) + g * u i ^ 3 = μ * u i) ∧
      ∀ v : ι → ℝ, ∑ i, v i ^ 2 = 1 →
        discreteGPEnergy V w g u ≤ discreteGPEnergy V w g v ∧
          (discreteGPEnergy V w g v = discreteGPEnergy V w g u ↔ v = u ∨ v = -u) := by
  sorry

/-! ### Complex amplitudes -/

/-- On a connected finite lattice with repulsive coupling, the positive GP ground state minimizes
the complex energy at unit mass, and the complex minimizers are exactly its multiples by a unit
complex number: uniqueness up to a global phase. -/
theorem discrete_gp_complex_ground_state [Nonempty ι]
    (V : ι → ℝ) (w : ι → ι → ℝ) (g : ℝ)
    (hsymm : ∀ i j, w i j = w j i) (hw : ∀ i j, 0 ≤ w i j)
    (hconnected : ∀ i j, Relation.ReflTransGen (fun a b => 0 < w a b) i j) (hg : 0 < g) :
    ∃ u : ι → ℝ, (∀ i, 0 < u i) ∧ ∑ i, u i ^ 2 = 1 ∧
      (∃ μ : ℝ, ∀ i, V i * u i - (∑ j, w i j * u j) + g * u i ^ 3 = μ * u i) ∧
      ∀ ψ : ι → ℂ, ∑ i, ‖ψ i‖ ^ 2 = 1 →
        discreteGPEnergyComplex V w g (fun i => (u i : ℂ)) ≤ discreteGPEnergyComplex V w g ψ ∧
          (discreteGPEnergyComplex V w g ψ =
              discreteGPEnergyComplex V w g (fun i => (u i : ℂ)) ↔
            ∃ c : ℂ, ‖c‖ = 1 ∧ ψ = fun i => c * (u i : ℂ)) := by
  sorry

/-- On a connected finite lattice with repulsive coupling, every complex minimizer of the energy
at unit mass solves the complex stationary GP equation with a real chemical potential. -/
theorem discrete_gp_complex_minimizer_stationary [Nonempty ι]
    (V : ι → ℝ) (w : ι → ι → ℝ) (g : ℝ)
    (hsymm : ∀ i j, w i j = w j i) (hw : ∀ i j, 0 ≤ w i j)
    (hconnected : ∀ i j, Relation.ReflTransGen (fun a b => 0 < w a b) i j) (hg : 0 < g)
    (ψ : ι → ℂ) (hψ : ∑ i, ‖ψ i‖ ^ 2 = 1)
    (hmin : IsMinOn (discreteGPEnergyComplex V w g) {φ : ι → ℂ | ∑ i, ‖φ i‖ ^ 2 = 1} ψ) :
    ∃ μ : ℝ, ∀ i, (V i : ℂ) * ψ i - (∑ j, (w i j : ℂ) * ψ j) + (g * ‖ψ i‖ ^ 2 : ℝ) * ψ i =
      (μ : ℂ) * ψ i := by
  sorry

/-! ### Finite-difference harmonic trap -/

/-- Finite-difference harmonic trap with Dirichlet walls and repulsive coupling: the positive
lattice ground state exists, is stationary, and is the unique complex minimizer at unit mass up to
a global phase. -/
theorem discrete_gp_harmonic_chain_ground_state (n : ℕ) (a ω g : ℝ) (ha : a ≠ 0)
    (hg : 0 < g) :
    ∃ u : Fin (n + 1) → ℝ, (∀ i, 0 < u i) ∧ ∑ i, u i ^ 2 = 1 ∧
      (∃ μ : ℝ, ∀ i, fdHarmonicPotential n a ω i * u i -
          (∑ j, chainHopping n (1 / (2 * a ^ 2)) i j * u j) + g * u i ^ 3 = μ * u i) ∧
      ∀ ψ : Fin (n + 1) → ℂ, ∑ i, ‖ψ i‖ ^ 2 = 1 →
        discreteGPEnergyComplex (fdHarmonicPotential n a ω) (chainHopping n (1 / (2 * a ^ 2))) g
            (fun i => (u i : ℂ)) ≤
          discreteGPEnergyComplex (fdHarmonicPotential n a ω)
            (chainHopping n (1 / (2 * a ^ 2))) g ψ ∧
          (discreteGPEnergyComplex (fdHarmonicPotential n a ω)
                (chainHopping n (1 / (2 * a ^ 2))) g ψ =
              discreteGPEnergyComplex (fdHarmonicPotential n a ω)
                (chainHopping n (1 / (2 * a ^ 2))) g (fun i => (u i : ℂ)) ↔
            ∃ c : ℂ, ‖c‖ = 1 ∧ ψ = fun i => c * (u i : ℂ)) := by
  sorry

end Coelestis.AMOPhysics
