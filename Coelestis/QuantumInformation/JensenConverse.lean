import QuantumInfo.ForMathlib.HayataGroup.TraceInequality.JensenOperatorInequality
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# QI-109 · Converse from the two-operator Hansen–Pedersen inequality

The imported two-operator contraction Jensen inequality implies operator
convexity on nonnegative spectra. Choose the two contractions to be scalar
square-root multiples of the identity. Their squared coefficients sum to
one and their compressed operators give the usual convex mixture.
-/

namespace Coelestis.QuantumInformation

open LownerHeinzTheorem JensenOperatorInequality

/-- Two-operator Jensen on nonnegative spectra implies operator convexity on that interval. -/
theorem jensen_two_operator_implies_convexOn {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {f : ℝ → ℝ} (h : CondV (ℋ := H) f) :
    OperatorConvexOn (ℋ := H) (Set.Ici (0 : ℝ)) f := by
  intro A B t hA hB ht ht' hSpecA hSpecB
  let a := Real.sqrt (1 - t)
  let b := Real.sqrt t
  have ha : a ^ 2 = 1 - t := Real.sq_sqrt (sub_nonneg.mpr ht')
  have hb : b ^ 2 = t := Real.sq_sqrt ht
  let X := a • (1 : L H)
  let Y := b • (1 : L H)
  have hmul (c : ℝ) (K : L H) :
      star (c • (1 : L H)) * K * (c • (1 : L H)) = c ^ 2 • K := by
    simp [star_smul, smul_mul_assoc, mul_smul_comm, smul_smul, pow_two]
  have hXY : star X * X + star Y * Y ≤ (1 : L H) := by
    dsimp [X, Y]
    rw [show star (a • (1 : L H)) * (a • (1 : L H)) =
        star (a • (1 : L H)) * (1 : L H) * (a • (1 : L H)) by rw [mul_one],
      show star (b • (1 : L H)) * (b • (1 : L H)) =
        star (b • (1 : L H)) * (1 : L H) * (b • (1 : L H)) by rw [mul_one],
      hmul, hmul, ha, hb, ← add_smul, sub_add_cancel, one_smul]
  simpa only [X, Y, hmul, ha, hb] using h hA hB hSpecA hSpecB hXY

end Coelestis.QuantumInformation
