import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic
import ChemPaperLib.Electrochemistry.Marcus

/-!
# OR-05 · Where the Bell–Evans–Polanyi barrier is monotone

**Theory.** `marcusBarrier λ ΔE = (λ + ΔE)²/(4λ)` is the energy of the crossing of two equal
parabolas above the reactant minimum.

**Results.** For `λ > 0` and `x < y` the barrier grows from `x` to `y` exactly when
`x + y > -2λ` (`marcusBarrier_lt_iff`), so it is strictly increasing on `[c, ∞)` exactly when
`-λ ≤ c` (`marcusBarrier_strictMonoOn_iff`) and not on the whole line (`bep_not_strictMono`).
The failure belongs to the diabatic crossing. For the highest point of the lower curve
`min (R x) (P x + d)` along any path set `S`, a shift of the product curve changes the barrier
monotonically and with slope between 0 and 1 (`envelope_barrier_bounds`), for arbitrary shapes.

**Proof sketch.** Factor the difference of squares; compare the minimum pointwise.

**Not covered.** Electronic coupling, tunnelling, several dimensions.
Catalogue id: OR-05 (counterexample). Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.Organic

open ChemPaperLib.Electrochemistry.Marcus

/-- Exact comparison of two diabatic barriers. -/
theorem marcusBarrier_lt_iff {lam x y : ℝ} (hlam : 0 < lam) (hxy : x < y) :
    marcusBarrier lam x < marcusBarrier lam y ↔ -(2 * lam) < x + y := by
  sorry

/-- The barrier increases on `[c, ∞)` exactly when `c` is not below `-λ`. -/
theorem marcusBarrier_strictMonoOn_iff {lam c : ℝ} (hlam : 0 < lam) :
    StrictMonoOn (marcusBarrier lam) (Set.Ici c) ↔ -lam ≤ c := by
  sorry

/-- For `λ = 1` the barrier is `1/4` at `ΔE = -2` and `0` at `ΔE = -1`. -/
theorem bep_not_strictMono :
    marcusBarrier 1 (-2) = 1 / 4 ∧ marcusBarrier 1 (-1) = 0 ∧ ¬ Monotone (marcusBarrier 1) := by
  sorry

/-- Bell–Evans–Polanyi bounds for the lower envelope of arbitrary curves: raising the product
curve by `d₂ - d₁ ≥ 0` raises the highest point of the lower curve by between `0` and
`d₂ - d₁`. -/
theorem envelope_barrier_bounds {X : Type*} {S : Set X} {R P : X → ℝ} {d₁ d₂ b₁ b₂ : ℝ}
    (hd : d₁ ≤ d₂) (h₁ : IsLUB ((fun x => min (R x) (P x + d₁)) '' S) b₁)
    (h₂ : IsLUB ((fun x => min (R x) (P x + d₂)) '' S) b₂) :
    b₁ ≤ b₂ ∧ b₂ ≤ b₁ + (d₂ - d₁) := by
  sorry

end Coelestis.Organic
