import CoelestisStatements.Correlation.GoldstoneConnectedSeries
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.VertexGraph
import Mathlib.Data.Real.Basic
import LeanCondensedMatter.SecondQuantization.Fermionic.Thermal.TimedFieldContraction
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import LeanCondensedMatter.Math.Analysis.OrderedSimplex.Integral
import Mathlib.LinearAlgebra.Matrix.Block
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.DysonDiagramExpansion.OrderedVacuum

/-!
# CR-07 · Direct time-ordered vacuum coefficient from the thermal linked cluster sum

For finitely many free fermion modes with a nondegenerate gapped occupation
ground state, the zero-temperature coefficient is the finite sum of connected
vacuum Wick diagrams evaluated by Goldstone's ordered energy denominators.
Each surviving diagram has nonzero ground-state contractions along the
internal arcs between its ordered vertices. Each cut between consecutive
vertices contributes the reciprocal of minus the sum of the line energies
crossing that cut. The statement retains the normalization used for the
labelled thermal diagrams.

The reduction organizes each diagram into oriented cyclic arcs before taking
the zero-temperature limit. Connectedness rules out two empty cyclic cuts.
A positive-energy wrap cut gives a zero limiting contribution, while a
zero-energy wrap cut gives the product of the internal excitation denominators.
-/

set_option autoImplicit false

namespace Coelestis.Correlation

open Combinatorics Filter SecondQuantization SecondQuantization.Common
open SecondQuantization.Fermionic Topology
open scoped BigOperators

noncomputable section

variable {Mode : Type*} [LinearOrder Mode] [Fintype Mode]

/-- The cut indexed by `cut` follows that vertex. The last cut wraps around the ordered
time interval. A wrapping line takes the complementary arc to the internal arc. -/
def goldstoneArcCrosses {n : ℕ} (a b cut : Fin n) (wraps : Bool) : Prop :=
  if wraps then (a ≤ cut ↔ b ≤ cut) else ¬ (a ≤ cut ↔ b ≤ cut)

/-- The excitation energy at a cyclic cut is the sum of the energies of the propagating
lines that cross it. The left endpoint of the normalized pair sets the arc and its energy. -/
noncomputable def goldstonePairingCutEnergy {Leg : Type*} [Fintype Leg] [LinearOrder Leg] {n : ℕ}
    (pairing : PairingOn Leg) (vertex : Leg → Fin n) (wraps : Leg → Bool)
    (energy : Leg → ℝ) (cut : Fin n) : ℝ := by
  classical
  exact ∑ pair ∈ pairing.pairs,
    if goldstoneArcCrosses (vertex pair.1) (vertex pair.2) cut (wraps pair.1)
    then energy pair.1 else 0

/-- A single ordered Goldstone vacuum diagram, with one energy denominator for
each cut between consecutive vertices. A contraction that requires a nonzero
thermal occupation of an excitation makes the diagram vanish in this order. -/
def goldstoneOrderedVacuumAmplitude {Label : Type*} {width : Label → ℕ}
    (legs : ∀ q, Fin (width q) → FieldLabel Mode) (ε : Mode → ℝ) (g : Label → ℂ)
    {n : ℕ} (x : VertexDiagram.OrderedData (fun q => Fin (width q)) (n + 1)) : ℂ := by
  classical
  let field := fun a : Lex (Σ i : Fin (n + 1), Fin (width (x.1 i))) => legs (x.1 a.1) a.2
  let shift := fun a => (field a).energyShift ε
  exact if ∀ pr ∈ x.2.pairs, shift pr.1 ≤ 0 then
    (∏ i, g (x.1 i)) *
      x.2.evaluation (x.2.weight .fermion) (fun a b => (field a).exchangeValue .fermion (field b)) *
      ∏ cut : Fin n,
        ((-(goldstonePairingCutEnergy x.2 (fun a => a.1) (fun _ => false)
          (fun a => |shift a|) cut.castSucc) : ℝ) : ℂ)⁻¹
  else 0

/-- The connected, labelled vacuum coefficient with the thermal factorial normalization. -/
def goldstoneOrderedVacuumCoefficient {Label : Type*} [Fintype Label] {width : Label → ℕ}
    (legs : ∀ q, Fin (width q) → FieldLabel Mode) (ε : Mode → ℝ) (g : Label → ℂ)
    (n : ℕ) : ℂ :=
  ((n + 1).factorial : ℂ)⁻¹ *
    ∑ d : {d : VertexDiagram (fun q => Fin (width q))
        (Finset.univ : Finset (Fin (n + 1))) // d.IsConnected},
      ∑ order : Fin (n + 1) ≃ ↥(Finset.univ : Finset (Fin (n + 1))),
        goldstoneOrderedVacuumAmplitude legs ε g (VertexDiagram.orderedDataEquiv order d.1)

variable {Label : Type*} [Fintype Label] {width : Label → ℕ}

/-- At each positive order, the rescaled connected thermal diagram sum tends
to the direct Goldstone vacuum coefficient with its ordered energy denominators. -/
theorem goldstone_gap_connected_coeff_tendsto_ordered_vacuum
    (heven : ∀ a, 2 ∣ width a)
    (legs : ∀ q, Fin (width q) → FieldLabel Mode) (ε : Mode → ℝ) (g : Label → ℂ)
    {c₀ : Occupation Mode} {Δ : ℝ} (hΔ : 0 < Δ)
    (hGap : ∀ c, c ≠ c₀ → fermionEnergy ε c₀ + Δ ≤ fermionEnergy ε c)
    (n : ℕ) :
    Tendsto (fun β : ℝ => (-(β : ℂ)⁻¹) * ((n + 1).factorial : ℂ)⁻¹ *
      ∑ d : {d : VertexDiagram (fun q => Fin (width q))
          (Finset.univ : Finset (Fin (n + 1))) // d.IsConnected},
        wickDiagramAmplitude legs ε β g d.1) atTop
      (𝓝 (goldstoneOrderedVacuumCoefficient legs ε g n)) := by
  sorry

/-- On the explicit gap-controlled disk, the directly evaluated Goldstone
vacuum series sums to the interacting ground-energy shift for Hermitian
interactions and real coupling. -/
theorem goldstone_gap_ordered_vacuum_hasSum
    (heven : ∀ a, 2 ∣ width a)
    (legs : ∀ q, Fin (width q) → FieldLabel Mode) (ε : Mode → ℝ) (g : Label → ℂ)
    {c₀ : Occupation Mode} {Δ v r : ℝ} (hΔ : 0 < Δ)
    (hGap : ∀ c, c ≠ c₀ → fermionEnergy ε c₀ + Δ ≤ fermionEnergy ε c)
    (hV : ∀ m, ∑ n, ‖matrixCoeff
      (fieldInteractionOn Finset.univ create annihilate legs g) m n‖ ≤ v)
    (hr : 0 < r) (hrv : r * v ≤ Δ / 8) :
    let V := fieldInteractionOn Finset.univ create annihilate legs g
    ∃ G : ℂ → ℂ,
      (∀ z ∈ Metric.ball (0 : ℂ) r,
        HasSum (fun n => goldstoneOrderedVacuumCoefficient legs ε g n * z ^ (n + 1)) (G z)) ∧
      ∀ _hHerm : ∀ m n, matrixCoeff V m n = star (matrixCoeff V n m),
        ∀ lam : ℝ, (lam : ℂ) ∈ Metric.ball (0 : ℂ) r → ∀ E E₀ : ℝ,
          IsGroundEnergy (continuousInteractingHamiltonian (fermionEnergy ε) V lam) E →
          IsGroundEnergy (continuousInteractingHamiltonian (fermionEnergy ε) V 0) E₀ →
          G lam = ((E - E₀ : ℝ) : ℂ) := by
  sorry

end

end Coelestis.Correlation
