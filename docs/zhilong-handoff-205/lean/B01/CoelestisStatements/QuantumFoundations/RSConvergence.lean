import CoelestisStatements.QuantumFoundations.WignerTwoNPlusOne

import Mathlib.Combinatorics.Enumerative.Catalan.Basic

import Mathlib.Analysis.Normed.Ring.InfiniteSum

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# QM-06 · Convergence of the Rayleigh–Schrödinger series for a nondegenerate level

Finite basis, `H(z) = diag(e) + z V` with real `e` and any complex `V`. Let `d > 0` bound the gaps
`|e g − e i|` from below and let `v` bound the action of `V` in the supremum norm,
`‖V x‖ ≤ v ‖x‖` (for instance the largest absolute row sum). The recursive corrections of QM-08
satisfy `‖ψ⁽ᵏ⁾‖ ≤ C_k (v/d)ᵏ` with the Catalan numbers `C_k`, because the recursion reproduces
the Catalan convolution. Since `C_k ≤ 4ᵏ`, both series converge absolutely for `4 |z| v < d`, and a
Cauchy product shows that their sums satisfy the exact eigenvalue equation.

`rsEquations_degenerate_unsolvable`: without nondegeneracy the coefficient equations can have no
solution at all, already for two levels and a Hermitian `V`.

The optimal radius `d / (2 ‖V‖)` in operator norm, and series for a degenerate level, are not
covered. Catalogue: QM-06 (extends QM-08.1). Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFoundations

open Matrix FQChem.StatePrep.PerturbationTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Catalan majorant of the Rayleigh–Schrödinger state corrections.** -/
theorem rsState_norm_le (e : ι → ℝ) (V : Matrix ι ι ℂ) (g : ι) {d v : ℝ} (hd : 0 < d)
    (hv : 0 ≤ v) (hGap : ∀ i, i ≠ g → d ≤ |e g - e i|)
    (hV : ∀ x : ι → ℂ, ‖V *ᵥ x‖ ≤ v * ‖x‖) (k : ℕ) :
    ‖rsState e V g k‖ ≤ catalan k * (v / d) ^ k := by
  sorry

/-- **The convergent Rayleigh–Schrödinger series give an exact eigenpair.** For `4 |z| v < d` the
state and energy series converge absolutely, the state has reference component one, and the sums
solve the eigenvalue equation of `diag(e) + z V`. -/
theorem rs_series_eigenpair (e : ι → ℝ) (V : Matrix ι ι ℂ) (g : ι) {d v : ℝ} (hd : 0 < d)
    (hv : 0 ≤ v) (hGap : ∀ i, i ≠ g → d ≤ |e g - e i|)
    (hV : ∀ x : ι → ℂ, ‖V *ᵥ x‖ ≤ v * ‖x‖) {z : ℂ} (hz : 4 * (‖z‖ * v) < d) :
    (∀ i, Summable fun k => ‖z ^ k * rsState e V g k i‖) ∧
      (Summable fun k => ‖z ^ k * rsEnergy e V g k‖) ∧
      (∑' k, z ^ k * rsState e V g k g) = 1 ∧
      (Matrix.diagonal (fun i => (e i : ℂ)) + z • V) *ᵥ
          (fun i => ∑' k, z ^ k * rsState e V g k i) =
        (∑' k, z ^ k * rsEnergy e V g k) • fun i => ∑' k, z ^ k * rsState e V g k i := by
  sorry

/-- **Nondegeneracy cannot be dropped.** For two equal levels and the Hermitian swap, the
Rayleigh–Schrödinger coefficient equations have no solution. -/
theorem rsEquations_degenerate_unsolvable :
    (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ).IsHermitian ∧
      ¬ ∃ (ψ : ℕ → Fin 2 → ℂ) (E : ℕ → ℂ),
        RSEquations (fun _ : Fin 2 => (0 : ℝ)) !![0, 1; 1, 0] 0 ψ E := by
  sorry

end Coelestis.QuantumFoundations
