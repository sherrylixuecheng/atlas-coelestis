import Coelestis.Thermodynamics.KelvinOnsagerRelation
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests for the second Kelvin relation

1. **Non-vacuity**: the field-free matrix `L = !![2, 3; 3, 5]` at `T = 2` with trivial parameter
   type, identity reversal and even parities `ε = (1, 1)` satisfies all hypotheses.
2. **Known answers**: `S = 3/(2 · 2) = 3/4`, `Π = 3/2 = T S`; a field-dependent family
   `L(B) = !![2, 3 + B; 3 − B, 5]` with reversal `B ↦ −B` satisfies Onsager–Casimir and gives
   `Π(1) = 1 = 2 · S(−1)`, while `Π(1) ≠ T S(1)`; the open-circuit field for `∇T = 4` is `E = 3`.
-/

namespace Coelestis.Thermodynamics.Test

open Coelestis.Thermodynamics

private noncomputable def L0 : Matrix (Fin 2) (Fin 2) ℝ := !![2, 3; 3, 5]

example : seebeck L0 2 = 3 / 4 ∧ peltier L0 = 3 / 2 := by
  norm_num [seebeck, peltier, L0]

example : peltier L0 = 2 * seebeck L0 2 :=
  peltier_eq_mul_seebeck (Λ := Unit) id (fun _ => L0) (fun _ => 1) (fun _ => Or.inl rfl) rfl
    (fun _ i j => by fin_cases i <;> fin_cases j <;> simp [L0]) (by norm_num) () rfl
    (by norm_num [L0])

example : chargeFlux L0 2 3 4 = 0 := by norm_num [chargeFlux, L0]

private noncomputable def LB (B : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![2, 3 + B; 3 - B, 5]

example : peltier (LB 1) = 2 * seebeck (LB (-1)) 2 :=
  peltier_eq_mul_seebeck_reverse (fun B => -B) LB (fun _ => 1) (fun _ => Or.inl rfl) rfl
    (fun B i j => by (fin_cases i <;> fin_cases j <;> simp [LB]); ring) (by norm_num) 1
    (by norm_num [LB])

example : peltier (LB 1) = 1 ∧ peltier (LB 1) ≠ 2 * seebeck (LB 1) 2 := by
  norm_num [peltier, seebeck, LB]

end Coelestis.Thermodynamics.Test
