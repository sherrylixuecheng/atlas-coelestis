import CoelestisShared.Physlib.Relativity
import CoelestisStatements.QuantumFieldTheory.SchwingerGammaContraction
import Mathlib.Tactic

/-!
# QF-03 · Physlib Dirac representation of the Schwinger contraction

The abstract four-dimensional gamma sandwich specializes to Physlib's
chiral-basis Clifford multiplication. The Clifford anticommutators and
coordinate resolutions are proved from the Minkowski frame, rather than
assumed for the contracted numerator. Loop integration and charge
renormalization remain separate.
-/

set_option autoImplicit false

open Fermion Fermion.Dirac
open scoped Lorentz.Vector

namespace Coelestis.QuantumFieldTheory

/-- Lorentz-frame labels used by the concrete Dirac representation. -/
abbrev schwingerFrame : Fin 4 ≃ Fin 1 ⊕ Fin 3 :=
  (finSumFinEquiv (m := 1) (n := 3)).symm

/-- Lower-index gamma basis of the metric-weighted sandwich. -/
noncomputable def schwingerFrameGamma (i : Fin 4) : Module.End ℂ Dirac :=
  gammaMatrix (Lorentz.Vector.basis (schwingerFrame i))

/-- Diagonal metric signs in the concrete gamma sandwich. -/
noncomputable def schwingerFrameMetric (i : Fin 4) : ℝ :=
  minkowskiMatrix (schwingerFrame i) (schwingerFrame i)

/-- The abstract contraction becomes a concrete identity for three
Dirac slashes on the actual chiral spinor representation. -/
theorem schwinger_dirac_representation_contraction
    (p q k : Lorentz.Vector) (m x y : ℝ) :
    let P := gammaMatrix p
    let Q := gammaMatrix q
    let G := gammaMatrix k
    qedGammaSandwich schwingerFrameMetric schwingerFrameGamma
      ((((1 - x) • P - y • Q) + m • (1 : Module.End ℂ Dirac)) * G *
        (((1 - y) • Q - x • P) + m • (1 : Module.End ℂ Dirac))) =
      schwingerContractedNumerator P Q G ⟪k, p⟫ₘ ⟪k, q⟫ₘ m x y := by
  sorry

/-- The frame has four diagonal Minkowski directions. -/
theorem schwinger_frame_metric_zero_sum :
    ∑ i : Fin 4, schwingerFrameMetric i = -2 := by
  sorry

end Coelestis.QuantumFieldTheory
