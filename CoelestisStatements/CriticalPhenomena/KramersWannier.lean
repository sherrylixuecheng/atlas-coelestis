import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# CP-04 · Kramers–Wannier duality map and the self-dual coupling (statement)

**Theory.** Kramers and Wannier (1941) related the high- and low-temperature expansions of the
square-lattice Ising model with nearest-neighbour coupling `K = βJ`: the partition function at `K`
matches the one at the dual coupling `K*` defined by `tanh K* = e^{−2K}`, equivalently
`sinh 2K · sinh 2K* = 1`. The map `K ↦ K*` exchanges high and low temperature. It is a strictly
decreasing involution of `(0, ∞)` with a unique fixed point `K_c`, where `sinh 2K_c = 1`, that is
`K_c = ½ log(1 + √2)`. Assuming the model has a single transition, it must sit at that point.

**Setting.** Real couplings `K > 0` (ferromagnetic, finite temperature). The dual coupling is
defined by the explicit formula `K* = ½ log((1 + e^{−2K})/(1 − e^{−2K}))`, which is `artanh(e^{−2K})`;
`eq_dualCoupling_of_tanh` shows it is the only real solution of `tanh K* = e^{−2K}`. Outside
`K > 0` the formula has no physical meaning, and every theorem assumes `K > 0`.

**Not covered here.** This entry is the self-duality of the coupling map only. Not formalized: the
lattice itself, the high- and low-temperature expansions, and the duality identity between
finite-lattice (or toroidal) partition functions at `K` and `K*`, including its boundary
conditions and prefactors. Identifying `K_c` with the critical point of the 2D Ising model
assumes that the transition is unique; that assumption is not stated or proved here (it follows
from Onsager's solution, CP-05, or later rigorous work). No statement about free energies,
magnetization or the thermodynamic limit is made.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/CriticalPhenomena/KramersWannier.lean` under the same names.
-/

namespace Coelestis.CriticalPhenomena

/-- Kramers–Wannier dual coupling `K* = ½ log((1 + e^{−2K})/(1 − e^{−2K})) = artanh(e^{−2K})`. -/
noncomputable def dualCoupling (K : ℝ) : ℝ :=
  (1 / 2) * Real.log ((1 + Real.exp (-2 * K)) / (1 - Real.exp (-2 * K)))

/-- The self-dual coupling `K_c = ½ log(1 + √2)`. -/
noncomputable def criticalCoupling : ℝ :=
  (1 / 2) * Real.log (1 + Real.sqrt 2)

/-- **Kramers–Wannier relation.** For `K > 0`, `tanh K* = e^{−2K}`. -/
theorem tanh_dualCoupling {K : ℝ} (hK : 0 < K) :
    Real.tanh (dualCoupling K) = Real.exp (-2 * K) := by
  sorry

/-- The dual coupling is the only real `L` with `tanh L = e^{−2K}`. -/
theorem eq_dualCoupling_of_tanh {K L : ℝ} (hK : 0 < K) (hTanh : Real.tanh L = Real.exp (-2 * K)) :
    L = dualCoupling K := by
  sorry

/-- **Symmetric form.** For `K > 0`, `sinh 2K · sinh 2K* = 1`. -/
theorem sinh_two_mul_dualCoupling {K : ℝ} (hK : 0 < K) :
    Real.sinh (2 * K) * Real.sinh (2 * dualCoupling K) = 1 := by
  sorry

/-- The dual of a positive coupling is positive. -/
theorem dualCoupling_pos {K : ℝ} (hK : 0 < K) : 0 < dualCoupling K := by
  sorry

/-- **Involution.** For `K > 0`, `K** = K`. -/
theorem dualCoupling_dualCoupling {K : ℝ} (hK : 0 < K) :
    dualCoupling (dualCoupling K) = K := by
  sorry

/-- **Duality reverses order.** `K ↦ K*` is strictly decreasing on `(0, ∞)`. -/
theorem dualCoupling_strictAntiOn : StrictAntiOn dualCoupling (Set.Ioi 0) := by
  sorry

/-- **Self-dual point.** For `K > 0`, `K* = K` exactly when `sinh 2K = 1`. -/
theorem dualCoupling_eq_self_iff {K : ℝ} (hK : 0 < K) :
    dualCoupling K = K ↔ Real.sinh (2 * K) = 1 := by
  sorry

/-- **Kramers–Wannier critical coupling.** `K_c = ½ log(1 + √2)` satisfies `sinh 2K_c = 1`. -/
theorem sinh_two_mul_criticalCoupling : Real.sinh (2 * criticalCoupling) = 1 := by
  sorry

/-- `K_c > 0`. -/
theorem criticalCoupling_pos : 0 < criticalCoupling := by
  sorry

/-- **Uniqueness of the self-dual point.** On `(0, ∞)`, `K* = K` exactly when `K = K_c`. -/
theorem dualCoupling_eq_self_iff_eq_criticalCoupling {K : ℝ} (hK : 0 < K) :
    dualCoupling K = K ↔ K = criticalCoupling := by
  sorry

end Coelestis.CriticalPhenomena
