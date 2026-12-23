import Coelestis.ClassicalDynamics.HybridMonteCarlo

/-!
# Tests for MD-15 · Hybrid Monte Carlo detailed balance

* A two-state warm-up: states `true` (energy `0`) and `false` (energy `log 2`), counting measure
  `δ_true + δ_false`, proposal `S = not` (an involution preserving counting measure). The uphill
  move `true → false` is accepted with probability `1/2`, the downhill move with probability `1`,
  so `π(true) K(true, false) = 1 · 1/2 = 1/2 · 1 = π(false) K(false, true)`.
* Phase-space witnesses: the identity integrator satisfies the reversibility hypothesis, and the
  Gaussian HMC theorem applies to a free particle (`F = 0`) with unit mass in one dimension.
-/

namespace Coelestis.ClassicalDynamics

open MeasureTheory ProbabilityTheory ChemPaperLib.ComputationalChemistry.MolecularDynamics
open scoped ENNReal

noncomputable section

/-- Counting measure on two states. -/
private def twoPointMeasure : Measure Bool := Measure.dirac true + Measure.dirac false

private theorem not_measurePreserving : MeasurePreserving not twoPointMeasure twoPointMeasure := by
  refine ⟨measurable_from_top, ?_⟩
  rw [twoPointMeasure, Measure.map_add _ _ measurable_from_top,
    Measure.map_dirac' measurable_from_top, Measure.map_dirac' measurable_from_top]
  simp [add_comm]

/-- Energies `H(true) = 0`, `H(false) = log 2`, so `π(true) : π(false) = 2 : 1`. -/
private def twoPointEnergy : Bool → ℝ := fun b => if b then 0 else Real.log 2

private theorem twoPointEnergy_measurable : Measurable twoPointEnergy := measurable_from_top

/-- Non-vacuity: the two-point swap satisfies every hypothesis of detailed balance. -/
example : (metropolisKernel twoPointEnergy_measurable (measurable_from_top (f := not))).IsReversible
    (boltzmannMeasure twoPointMeasure twoPointEnergy) :=
  metropolisKernel_isReversible _ _ _ not_measurePreserving Bool.not_not

/-- Known answer: the uphill move is accepted with probability `1/2`. -/
private theorem twoPoint_accept_true : hmcAccept twoPointEnergy not true = 1 / 2 := by
  have h2 : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log two_pos, one_div]
  simp only [hmcAccept, twoPointEnergy, Bool.not_true, ite_true, Bool.false_eq_true, ite_false,
    zero_sub, h2]
  norm_num

/-- Known answer: the downhill move is always accepted. -/
private theorem twoPoint_accept_false : hmcAccept twoPointEnergy not false = 1 := by
  simp only [hmcAccept, twoPointEnergy, Bool.not_false, ite_true, Bool.false_eq_true, ite_false,
    sub_zero, Real.exp_log two_pos]
  norm_num

/-- Known answer: `K(true, {false}) = 1/2`. -/
example : metropolisKernel twoPointEnergy_measurable (measurable_from_top (f := not)) true {false} =
    ENNReal.ofReal (1 / 2) := by
  rw [metropolisKernel_apply _ _ _ (MeasurableSet.singleton _), twoPoint_accept_true]
  simp

/-- Non-vacuity on phase space: the identity map is a volume-preserving, reversible integrator. -/
example : (hmcMetropolisKernel (Φ := id) (H := fun z : Phase (Fin 1) => kineticEnergy 1 z.2)
    ((measurable_kineticEnergy 1).comp measurable_snd) measurable_id).IsReversible
      (boltzmannMeasure volume fun z : Phase (Fin 1) => kineticEnergy 1 z.2) :=
  hmc_isReversible _ (MeasurePreserving.id volume) fun z => momFlip_momFlip z

/-- Non-vacuity of the full Gaussian HMC theorem: a free particle (`U = 0`, `F = 0`), unit mass,
ten Verlet steps of size `0.1`. -/
example : (hmcKernel (H := fun z : Phase (Fin 1) => 0 + kineticEnergy 1 z.2)
    (measurable_const.add ((measurable_kineticEnergy 1).comp measurable_snd))
    ((verletStep_measurePreserving 1 (F := fun _ => 0) measurable_const 0.1).iterate 10).measurable
    (kineticEnergy 1)).Invariant
      (boltzmannMeasure volume fun z : Phase (Fin 1) => 0 + kineticEnergy 1 z.2) :=
  hmcVerlet_gaussian_invariant (U := fun _ => 0) measurable_const _ (fun _ => one_pos)
    (fun _ => rfl) measurable_const 0.1 10

end

end Coelestis.ClassicalDynamics
