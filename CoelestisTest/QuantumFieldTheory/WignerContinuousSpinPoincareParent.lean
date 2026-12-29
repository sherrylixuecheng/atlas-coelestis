import CoelestisStatements.QuantumFieldTheory.WignerContinuousSpinPoincareParent

/-! QF-02 · A normalized packet exists at unit continuous-spin radius. -/

open MatrixGroups MeasureTheory

namespace Coelestis.QuantumFieldTheory

noncomputable section

local notation "V3" => EuclideanSpace ℝ (Fin 3)
local notation "X" => {p : V3 // p ≠ 0}
local notation "Spin" => SL(2, ℂ)
local notation "ν₀" => weinbergWittenMasslessMeasure.comap (Subtype.val : X → V3)
local notation "F" => Lp ℂ 2 wignerCircleMeasure

local instance spinBorelMeasurable : MeasurableSpace Spin := borel Spin
local instance spinBorelSpace : BorelSpace Spin := ⟨rfl⟩

example : ∃ f : Lp F 2 ν₀, ‖f‖ = 1 := by
  letI := (wigner_null_circle_poincare_strongly_continuous 1 zero_lt_one).1
  exact exists_norm_eq (Lp F 2 ν₀) (by norm_num : (0 : ℝ) ≤ 1)

end

end Coelestis.QuantumFieldTheory
