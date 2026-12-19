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
  dsimp only
  let a := (1 + t) / (B * u * E)
  let r := t / B
  let k := 1 / B
  let S := u * J * B
  let C := J * B
  have hA : 0 < a := div_pos (add_pos one_pos ht) (mul_pos (mul_pos hB hu) hE)
  have hS : 0 < S := mul_pos (mul_pos hu hJ) hB
  have hC : 0 < C := mul_pos hJ hB
  have hBase : a * E * S - (r + k) * C = 0 := by
    dsimp [a, r, k, S, C]
    field_simp [hB.ne', hu.ne', hE.ne']
    ring
  have hFlux : k * C = J := by
    dsimp [k, C]
    field_simp [hB.ne']
  refine ⟨hA, div_pos ht hB, one_div_pos.mpr hB, hS, hC, hBase, hFlux, ?_⟩
  intro X y z
  change a * (E - z) * (S + X) - (r + k) * (C + B * y) =
      a * E * X - a * S * z - (r + k) * (B * y) - a * z * X
  nlinarith only [hBase]

end Coelestis.Kinetics
