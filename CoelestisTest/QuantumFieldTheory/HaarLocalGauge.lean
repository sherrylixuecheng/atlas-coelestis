import Coelestis.QuantumFieldTheory.HaarLocalGauge

/-! QF-141 · Tests for `haar_localGauge_average_invariant`.

Witness: the gauge group `Perm Bool ≅ ℤ₂` acting diagonally on the two endpoint spins
`(a, b) : Bool × Bool` of a link, with its normalized Haar measure (mass `1/2` on each
element), and the gauge-invariant link observable `A(a, b) = +1` if `a = b`, `−1` otherwise.
Every hypothesis is discharged. Known answer: the Haar average at `(true, false)` is `−1`,
computed directly and by the theorem. -/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

open MeasureTheory
open scoped ENNReal

local instance : MeasurableSpace (Equiv.Perm Bool) := ⊤

local instance : DiscreteMeasurableSpace (Equiv.Perm Bool) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

/-- Normalized Haar measure on `Perm Bool`. -/
private noncomputable def haarBool : Measure (Equiv.Perm Bool) :=
  (2⁻¹ : ℝ≥0∞) • (Measure.dirac 1 + Measure.dirac (Equiv.swap true false))

private instance : IsProbabilityMeasure haarBool := ⟨by
  simp only [haarBool, Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul,
    one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩

/-- Gauge-invariant link observable. -/
private noncomputable def alignA (x : Bool × Bool) : ℝ := if x.1 = x.2 then 1 else -1

private lemma alignA_invariant (g : Equiv.Perm Bool) (x : Bool × Bool) :
    alignA (g • x) = alignA x := by
  obtain ⟨a, b⟩ := x
  simp [alignA, Equiv.Perm.smul_def]

example : (∫ g, alignA (g • (true, false)) ∂haarBool) = alignA (true, false) :=
  haar_localGauge_average_invariant haarBool alignA alignA_invariant (true, false)

-- Known answers.
example : alignA (true, false) = -1 := by simp [alignA]

example : (∫ g, alignA (g • (true, false)) ∂haarBool) = -1 := by
  rw [haarBool, integral_smul_measure,
    integral_add_measure Integrable.of_finite Integrable.of_finite, integral_dirac,
    integral_dirac]
  norm_num [alignA, Equiv.Perm.smul_def]

example {G Ω : Type*} [Group G] [MeasurableSpace G] [MeasurableSpace Ω] [MulAction G Ω]
    (haar : Measure G) [IsProbabilityMeasure haar] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hInvariant : ∀ g : G, MeasurePreserving (fun x : Ω => g • x) μ μ) :
    (∫ _ : Ω, (2 : ℝ) ∂μ) = 2 := by
  rw [haar_localGauge_expectation_eq_average haar μ (fun _ => 2) hInvariant
    (integrable_const _)]
  simp

end Coelestis.QuantumFieldTheory
