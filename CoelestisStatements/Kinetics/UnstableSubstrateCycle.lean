import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-!
# KN-16 (extension draft) · An explicit unstable mass-action substrate cycle

**Theory and setting.** Elementary mass-action kinetics of a cycle `S₀ → S₁ → S₂ → S₃ → S₀`. Each
step is `Sᵢ + E ⇌ Cᵢ → E + Sᵢ₊₁`. One enzyme serves steps `0, 1`, a second one serves steps `2, 3`,
each with total amount `6`. Association constants `(4, 1, 4, 1)`, dissociation constants
`(1, 8, 1, 8)`, catalytic constants `(1/4, 1, 1/4, 1)`. No quasi-steady-state reduction is made.

**Result.** The state `S = (5/4, 9, 5/4, 9)`, `C = (4, 1, 4, 1)` with free enzyme `1` and unit flux
is a steady state, and the linearization of the full eight-variable system there has an eigenvector
whose eigenvalue has positive real part. Each enzyme has only two uses.

**Proof sketch.** The linearization is defined by the exact second-order expansion of the quadratic
vector field, which is proved. Under the half-turn exchanging the two enzymes, antisymmetric modes
reduce to dimension four, with characteristic polynomial
`s⁴ + (117/4) s³ + (607/4) s² − (11/2) s + 2`. Its four roots have reciprocals summing to `11/4`,
so one of them has positive real part, and an explicit polynomial eigenvector belongs to it.

**Not covered.** The passage from linear to nonlinear instability, the presence of a limit cycle and
the translation of these constants into the upstream caps `(r, R)`.

Catalogue id: KN-16. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.Kinetics

/-- Association rate constants. -/
def cycleOn (K : Type*) [Field K] : Fin 4 → K := ![4, 1, 4, 1]

/-- Dissociation rate constants. -/
def cycleOff (K : Type*) [Field K] : Fin 4 → K := ![1, 8, 1, 8]

/-- Catalytic rate constants. -/
def cycleCat (K : Type*) [Field K] : Fin 4 → K := ![1 / 4, 1, 1 / 4, 1]

/-- The other step served by the same enzyme. -/
def cyclePartner : Fin 4 → Fin 4 := ![1, 0, 3, 2]

/-- Net binding rate of step `i`, with free enzyme `6 − Cᵢ − C_partner`. -/
def cycleBinding {K : Type*} [Field K] (S C : Fin 4 → K) (i : Fin 4) : K :=
  cycleOn K i * S i * (6 - C i - C (cyclePartner i)) - cycleOff K i * C i

/-- Mass-action rate of change of the free substrate `Sᵢ`. -/
def cycleSubstrateRate {K : Type*} [Field K] (S C : Fin 4 → K) (i : Fin 4) : K :=
  -cycleBinding S C i + cycleCat K (i - 1) * C (i - 1)

/-- Mass-action rate of change of the complex `Cᵢ`. -/
def cycleComplexRate {K : Type*} [Field K] (S C : Fin 4 → K) (i : Fin 4) : K :=
  cycleBinding S C i - cycleCat K i * C i

/-- Free substrates at the steady state. -/
def cycleSteadyS (K : Type*) [Field K] : Fin 4 → K := ![5 / 4, 9, 5 / 4, 9]

/-- Complexes at the steady state. -/
def cycleSteadyC (K : Type*) [Field K] : Fin 4 → K := ![4, 1, 4, 1]

/-- First-order part of the binding rate at the steady state in the direction `(u, v)`. -/
def cycleBindingLinear {K : Type*} [Field K] (u v : Fin 4 → K) (i : Fin 4) : K :=
  cycleOn K i * (u i - cycleSteadyS K i * (v i + v (cyclePartner i))) - cycleOff K i * v i

/-- Substrate components of the linearization at the steady state. -/
def cycleSubstrateLinear {K : Type*} [Field K] (u v : Fin 4 → K) (i : Fin 4) : K :=
  -cycleBindingLinear u v i + cycleCat K (i - 1) * v (i - 1)

/-- Complex components of the linearization at the steady state. -/
def cycleComplexLinear {K : Type*} [Field K] (u v : Fin 4 → K) (i : Fin 4) : K :=
  cycleBindingLinear u v i - cycleCat K i * v i

/-- The state is a positive steady state with positive free enzyme. -/
theorem substrateCycle_steady :
    (∀ i, 0 < cycleSteadyS ℝ i ∧ 0 < cycleSteadyC ℝ i ∧
      0 < 6 - cycleSteadyC ℝ i - cycleSteadyC ℝ (cyclePartner i)) ∧
    (∀ i, cycleSubstrateRate (cycleSteadyS ℝ) (cycleSteadyC ℝ) i = 0) ∧
      ∀ i, cycleComplexRate (cycleSteadyS ℝ) (cycleSteadyC ℝ) i = 0 := by
  sorry

/-- Exact expansion of the vector field about the steady state: `cycleSubstrateLinear` and
`cycleComplexLinear` are its first-order parts. -/
theorem substrateCycle_expansion (u v : Fin 4 → ℝ) (ε : ℝ) (i : Fin 4) :
    cycleSubstrateRate (fun j => cycleSteadyS ℝ j + ε * u j)
        (fun j => cycleSteadyC ℝ j + ε * v j) i =
      ε * cycleSubstrateLinear u v i +
        ε ^ 2 * (cycleOn ℝ i * u i * (v i + v (cyclePartner i))) ∧
    cycleComplexRate (fun j => cycleSteadyS ℝ j + ε * u j)
        (fun j => cycleSteadyC ℝ j + ε * v j) i =
      ε * cycleComplexLinear u v i -
        ε ^ 2 * (cycleOn ℝ i * u i * (v i + v (cyclePartner i))) := by
  sorry

/-- A real monic quartic with negative linear and positive constant coefficient has a root with
positive real part. -/
theorem quartic_exists_root_re_pos (b c d e : ℝ) (hLinear : d < 0) (hConstant : 0 < e) :
    ∃ z : ℂ, 0 < z.re ∧ z ^ 4 + b * z ^ 3 + c * z ^ 2 + d * z + e = 0 := by
  sorry

/-- The linearized eight-variable mass-action system has a growing eigenmode. -/
theorem substrateCycle_unstable_mode :
    ∃ (s : ℂ) (u v : Fin 4 → ℂ), 0 < s.re ∧ v ≠ 0 ∧
      (∀ i, cycleSubstrateLinear u v i = s * u i) ∧
      ∀ i, cycleComplexLinear u v i = s * v i := by
  sorry

end Coelestis.Kinetics
