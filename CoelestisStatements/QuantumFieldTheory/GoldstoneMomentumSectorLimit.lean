import CoelestisStatements.QuantumFieldTheory.GoldstoneTightSpectralLimit
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-!
# QF-11 · A positive-energy null atom in the limit of momentum sectors

In units where the propagation speed is one, every mode in volume `n`
has spatial momentum `p n` and energy `‖p n‖ + ε n i`. The sector
momenta approach a nonzero three-momentum. The positive excess energies
`ε` have a vanishing first charge moment and a bounded first field
moment. Charge and field strengths stay bounded, with a persistent pairing.

A subsequence of the actual joint energy–momentum measures converges weakly.
Its strictly positive-energy massless shell has weight at least `b² / K`,
all at the point `(‖pLimit‖, pLimit)` in the limiting sector. Compactness in the
excess coordinate supplies its atom and the continuous energy–momentum
map transports it to the shell.

Deriving the excess charge estimate from conserved currents and locality,
constructing the limiting relativistic state, and identifying a particle
pole are separate steps. For the current-field mass-shell argument see
Goldstone, Salam and Weinberg, Phys. Rev. 127, 965–970 (1962), §III,
DOI 10.1103/PhysRev.127.965.

Catalogue parent: QF-11. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory
open scoped NNReal Topology

namespace Coelestis.QuantumFieldTheory

local notation "Momentum" => EuclideanSpace ℝ (Fin 3)

/-- A vanishing excess charge moment forces an atom on the positive-energy
null shell in a convergent nonzero momentum sector. -/
theorem goldstone_nonzero_null_atom_in_momentum_sector
    {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    (p : ℕ → Momentum) (pLimit : Momentum) (hp : Tendsto p atTop (𝓝 pLimit)) (hNonzero : pLimit ≠ 0)
    (ε : ∀ n, ι n → ℝ≥0) (q a : ∀ n, ι n → ℂ) {b K M C : ℝ}
    (hb : 0 < b) (hK : 0 < K) (hExcess : ∀ n i, 0 < ε n i)
    (hPair : ∀ᶠ n in atTop, b ≤ ‖∑ i, q n i * a n i‖)
    (hCharge : ∀ᶠ n in atTop, (∑ i, ‖q n i‖ ^ 2) ≤ K)
    (hField : ∀ᶠ n in atTop, (∑ i, ‖a n i‖ ^ 2) ≤ M)
    (hFieldMoment : ∀ᶠ n in atTop, (∑ i, (ε n i : ℝ) * ‖a n i‖ ^ 2) ≤ C)
    (hChargeMoment : Tendsto (fun n => ∑ i, (ε n i : ℝ) * ‖q n i‖ ^ 2) atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (ν : FiniteMeasure (ℝ × Momentum)), StrictMono φ ∧
      (∀ f : BoundedContinuousFunction (ℝ × Momentum) ℝ, Tendsto
        (fun n => ∑ i, ‖a (φ n) i‖ ^ 2 *
          f ((ε (φ n) i : ℝ) + ‖p (φ n)‖, p (φ n)))
        atTop (𝓝 (∫ z, f z ∂(ν : Measure (ℝ × Momentum))))) ∧
      (ν : Measure (ℝ × Momentum)).real
          {z | 0 < z.1 ∧ z.1 ^ 2 - ‖z.2‖ ^ 2 = 0} =
        (ν : Measure (ℝ × Momentum)).real {(‖pLimit‖, pLimit)} ∧
      b ^ 2 / K ≤ (ν : Measure (ℝ × Momentum)).real {(‖pLimit‖, pLimit)} := by
  sorry

end Coelestis.QuantumFieldTheory
