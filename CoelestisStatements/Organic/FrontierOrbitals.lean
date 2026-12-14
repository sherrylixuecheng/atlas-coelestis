import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# OR-01 · Frontier molecular orbital theory at the Hückel level: the two-orbital problem (statement)

**Theory.** An elementary Hückel model used to illustrate frontier-orbital interactions reduces a
chosen occupied/empty orbital pair to a two-orbital secular problem: orbitals with Coulomb integrals
`α₁`, `α₂` coupled by a resonance integral `β`. This model describes the resulting energy splitting
and occupancy-dependent orbital-energy change; by itself it does not establish that a particular
orbital pair controls a reaction. The lower level is stabilized and the upper level raised; for a
nondegenerate pair the lower-level stabilization is, to second order, `β² / |α₁ − α₂|`. Two
electrons (one occupied lower orbital) gain stabilization, while four electrons (both orbitals
filled) gain nothing in this orthogonal-basis model.

**Setting.** A real symmetric `2 × 2` Hückel matrix `H = [[α₁, β], [β, α₂]]` in an orthogonal basis
(overlap matrix the identity), all entries real, `β` of either sign. The secular equation is
`det (H − E · 1) = 0`. Its two roots are
`E∓ = (α₁ + α₂)/2 ∓ √(((α₁ − α₂)/2)² + β²)`.

**Statements.**
* `fmo_secular_iff`: the secular equation holds exactly for `E = E₋` or `E = E₊`.
* `fmo_lower_le_min`, `fmo_max_le_upper`: `E₋ ≤ min α₁ α₂` and `max α₁ α₂ ≤ E₊`, so the
  stabilization `min α₁ α₂ − E₋` of the lower level is nonnegative.
* `fmo_stabilization_bounds`: for a nondegenerate pair with orbital 1 the lower one, `α₁ < α₂`, and
  gap `Δ = α₂ − α₁`, the stabilization `α₁ − E₋` satisfies
  `β²/Δ − β⁴/Δ³ ≤ α₁ − E₋ ≤ β²/Δ`, i.e. the second-order estimate `β²/Δ` is an upper bound with
  error at most `β⁴/Δ³`. The bounds hold for every real `β`, not only small ones.
* `fmo_twoElectron_stabilization`: two electrons moved from the lower unperturbed orbital into `E₋`
  change the orbital energy by `2E₋ − 2 min α₁ α₂ ≤ 0`.
* `fmo_fourElectron_noNet`, `fmo_trace`: with both levels doubly occupied the orbital energy is
  `2E₋ + 2E₊ = 2α₁ + 2α₂`, unchanged from the noninteracting pair; `E₋ + E₊ = tr H`.

**Assumptions.** Independent electrons with orbital energies summed (Hückel total energy), each
spatial orbital holding at most two electrons; only the two frontier orbitals interact; the basis is
orthogonal. The electron counts are encoded in the form of the energy expressions, not derived.

**Not covered.** The overlap-included (nonorthogonal, `S ≠ 0`) secular problem, in which the
four-electron interaction is net destabilizing (closed-shell repulsion); the degenerate first-order
case `α₁ = α₂` beyond the exact roots (`E∓ = α ∓ |β|`); interactions of more than two orbitals,
whether frontier-orbital mixing dominates a particular reaction or predicts its outcome,
orbital-coefficient (regioselectivity) factors, charge-control (Klopman–Salem) terms, and Fukui's
frontier electron density.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/Organic/FrontierOrbitals.lean` under the same names.
-/

namespace Coelestis.Organic

/-- Two-orbital Hückel matrix: Coulomb integrals `α₁`, `α₂` on the diagonal and resonance integral
`β` off the diagonal, in an orthogonal basis. -/
def fmoHamiltonian (α₁ α₂ β : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![α₁, β; β, α₂]

/-- Lower (bonding) root `E₋ = (α₁ + α₂)/2 − √(((α₁ − α₂)/2)² + β²)`. -/
noncomputable def fmoLower (α₁ α₂ β : ℝ) : ℝ :=
  (α₁ + α₂) / 2 - Real.sqrt (((α₁ - α₂) / 2) ^ 2 + β ^ 2)

/-- Upper (antibonding) root `E₊ = (α₁ + α₂)/2 + √(((α₁ − α₂)/2)² + β²)`. -/
noncomputable def fmoUpper (α₁ α₂ β : ℝ) : ℝ :=
  (α₁ + α₂) / 2 + Real.sqrt (((α₁ - α₂) / 2) ^ 2 + β ^ 2)

/-- **Secular equation.** `det (H − E·1) = 0` holds exactly at the two roots `E₋`, `E₊`. -/
theorem fmo_secular_iff (α₁ α₂ β E : ℝ) :
    (fmoHamiltonian α₁ α₂ β - E • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 ↔
      E = fmoLower α₁ α₂ β ∨ E = fmoUpper α₁ α₂ β := by
  sorry

/-- **Stabilization is nonnegative.** The lower level lies at or below both Coulomb integrals. -/
theorem fmo_lower_le_min (α₁ α₂ β : ℝ) : fmoLower α₁ α₂ β ≤ min α₁ α₂ := by
  sorry

/-- The upper level lies at or above both Coulomb integrals. -/
theorem fmo_max_le_upper (α₁ α₂ β : ℝ) : max α₁ α₂ ≤ fmoUpper α₁ α₂ β := by
  sorry

/-- **Second-order estimate with error bound.** For `α₁ < α₂` (orbital 1 lower) the
stabilization `α₁ − E₋` lies between `β²/Δ − β⁴/Δ³` and `β²/Δ`, where `Δ = α₂ − α₁`. -/
theorem fmo_stabilization_bounds (α₁ α₂ β : ℝ) (hGap : α₁ < α₂) :
    β ^ 2 / (α₂ - α₁) - β ^ 4 / (α₂ - α₁) ^ 3 ≤ α₁ - fmoLower α₁ α₂ β ∧
      α₁ - fmoLower α₁ α₂ β ≤ β ^ 2 / (α₂ - α₁) := by
  sorry

/-- **Two electrons.** Moving two electrons from the lower unperturbed orbital into `E₋` gives a
nonnegative net stabilization `2 min α₁ α₂ − 2E₋`. -/
theorem fmo_twoElectron_stabilization (α₁ α₂ β : ℝ) :
    0 ≤ 2 * min α₁ α₂ - 2 * fmoLower α₁ α₂ β := by
  sorry

/-- **Four electrons.** With both levels doubly occupied the orbital energy equals that of the
noninteracting pair (orthogonal basis; no overlap repulsion). -/
theorem fmo_fourElectron_noNet (α₁ α₂ β : ℝ) :
    2 * fmoLower α₁ α₂ β + 2 * fmoUpper α₁ α₂ β = 2 * α₁ + 2 * α₂ := by
  sorry

/-- The two roots sum to the trace of the Hückel matrix. -/
theorem fmo_trace (α₁ α₂ β : ℝ) :
    fmoLower α₁ α₂ β + fmoUpper α₁ α₂ β = (fmoHamiltonian α₁ α₂ β).trace := by
  sorry

end Coelestis.Organic
