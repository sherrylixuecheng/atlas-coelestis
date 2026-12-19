import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# KN-29 · Positive mass-action base point for the enzyme occupancy port

For a single elementary binding complex, construct positive association,
dissociation and catalytic constants and a positive steady reaction state
from the dimensionless occupancy parameters. The nonlinear elementary
mass-action rate has an exact fluctuation expansion. Its linear part is
the local equation used in the upstream cap alternative.
Global routing and realization of the unstable path are separate.
-/
namespace Coelestis.Kinetics

/-- Physical rates and base concentrations realizing the local occupancy
port, including the exact first- and second-order fluctuation terms. -/
theorem positive_occupancy_local_port {u B t E J : ℝ}
    (hu : 0 < u) (hB : 0 < B) (ht : 0 < t) (hE : 0 < E) (hJ : 0 < J) :
    let a := (1 + t) / (B * u * E)
    let kOff := t / B
    let kCat := 1 / B
    let S := u * J * B
    let C := J * B
    0 < a ∧ 0 < kOff ∧ 0 < kCat ∧ 0 < S ∧ 0 < C ∧
    a * E * S - (kOff + kCat) * C = 0 ∧ kCat * C = J ∧
    ∀ X y z : ℝ,
      a * (E - z) * (S + X) - (kOff + kCat) * (C + B * y) =
      a * E * X - a * S * z - (kOff + kCat) * (B * y) - a * z * X := by
  sorry

end Coelestis.Kinetics
