import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Kronig–Penney band condition below the barrier top and the delta-barrier limit (CD-03)

Setting. One cell of the square-potential Kronig–Penney chain: a well of width `a` at potential
zero followed by a barrier of width `b` and height `V0`; the period is `a + b`. Transfer matrices
act on the column `(ψ, ψ')` from left to right, so the one-cell matrix is the barrier matrix
times the well matrix, and the discriminant is half its trace (the convention of the imported
parent CD-03). For energies `0 < E < V0` the well wave number is `α = √(2mE)/ħ` and the barrier
decay constant is `β = √(2m(V0 − E))/ħ`; the barrier transfer matrix is the evanescent one
`[[cosh βb, sinh βb / β], [β sinh βb, cosh βb]]`.

Results.
* `kpBelowBarrier_half_trace`: for `α ≠ 0`, `β ≠ 0`, half the one-cell trace equals
  `cos(αa) cosh(βb) + (β² − α²)/(2αβ) · sin(αa) sinh(βb)`.
* `kpBelowBarrier_band_condition`: with the physical wave numbers (`m > 0`, `ħ > 0`,
  `0 < E < V0`), the Bloch condition `cos(k(a+b)) = tr M / 2` is the sinh/cosh band condition.
* `kpAboveBarrier_continuation`: the parent's above-barrier closed form
  `cos(q_b b) cos(q_w w) − ((q_b/q_w + q_w/q_b)/2) sin(q_b b) sin(q_w w)`, read over `ℂ`, evaluated
  at `q_w = α`, `q_b = iβ`, is exactly the below-barrier expression (analytic continuation).
* `kpBelowBarrier_delta_limit`: along any filter on which `b → 0`, `β b > 0` eventually and
  `β² b → 2P/a`, the discriminant tends to `cos(αa) + P · (sin(αa)/(αa))`.
* `kpBelowBarrier_delta_limit_fixed_strength`: the delta-barrier limit itself. Normalization:
  `P = m V0 a b / ħ²` is held fixed as `b → 0⁺`. Then `2mV0/ħ² = 2P/(ab)` and `2mE/ħ² = α²`, so
  `β² = 2P/(ab) − α²` exactly; the theorem takes this `β` and assumes `P > 0`, `a > 0`.

Proof sketch. The trace is a 2×2 product followed by `α α⁻¹ = β β⁻¹ = 1`. The continuation uses
`cos(xi) = cosh x`, `sin(xi) = i sinh x` and `i² = −1`. For the limit, `βb = √((β²b)·b) → 0`,
`sinh y / y → 1` is the derivative of `sinh` at zero, and the discriminant is rewritten as
`cos(αa) cosh(βb) + ((β²b − α²b)/(2α)) sin(αa) (sinh(βb)/(βb))`.

Not covered: derivation of the transfer matrices or of Bloch wavefunctions from the Schrödinger
equation, the energy `E = V0` itself, existence or location of band gaps, and uniformity of the
delta limit in the energy.

Catalogue id: extension of CD-03. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.CondensedMatter

open Filter Topology

/-- Well wave number `√(2mE)/ħ`. -/
noncomputable def kpWellWaveNumber (m hbar E : ℝ) : ℝ :=
  Real.sqrt (2 * m * E) / hbar

/-- Barrier decay constant `√(2m(V0 − E))/ħ` below the barrier top. -/
noncomputable def kpBarrierDecayConstant (m hbar V0 E : ℝ) : ℝ :=
  Real.sqrt (2 * m * (V0 - E)) / hbar

/-- Transfer matrix on `(ψ, ψ')` across the well of width `a` with wave number `α`. -/
noncomputable def kpWellTransfer (α a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos (α * a), Real.sin (α * a) / α; -(α * Real.sin (α * a)), Real.cos (α * a)]

/-- Evanescent transfer matrix on `(ψ, ψ')` across a barrier of width `b`, decay constant `β`. -/
noncomputable def kpEvanescentTransfer (β b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cosh (β * b), Real.sinh (β * b) / β; β * Real.sinh (β * b), Real.cosh (β * b)]

/-- One-cell transfer matrix below the barrier top: well first, barrier second. -/
noncomputable def kpBelowBarrierCellTransfer (α β a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  kpEvanescentTransfer β b * kpWellTransfer α a

/-- The below-barrier Kronig–Penney discriminant. -/
noncomputable def kpBelowBarrierDiscriminant (α β a b : ℝ) : ℝ :=
  Real.cos (α * a) * Real.cosh (β * b) +
    (β ^ 2 - α ^ 2) / (2 * α * β) * Real.sin (α * a) * Real.sinh (β * b)

/-- The parent's above-barrier closed form, read over `ℂ`: well wave number `qw`, well width `w`,
barrier wave number `qb`, barrier width `b`. -/
noncomputable def kpAboveBarrierDiscriminantC (qw w qb b : ℂ) : ℂ :=
  Complex.cos (qb * b) * Complex.cos (qw * w) -
    ((qb / qw + qw / qb) / 2) * Complex.sin (qb * b) * Complex.sin (qw * w)

/-- Half the one-cell trace below the barrier top is the sinh/cosh discriminant. -/
theorem kpBelowBarrier_half_trace (α β a b : ℝ) (hα : α ≠ 0) (hβ : β ≠ 0) :
    (kpBelowBarrierCellTransfer α β a b).trace / 2 = kpBelowBarrierDiscriminant α β a b := by
  sorry

/-- Below the barrier top, the Bloch condition `cos(k(a+b)) = tr M / 2` is the sinh/cosh band
condition with the physical wave numbers. -/
theorem kpBelowBarrier_band_condition {m hbar E V0 : ℝ} (hMass : 0 < m) (hHbar : 0 < hbar)
    (hEnergyPos : 0 < E) (hBelowTop : E < V0) (a b k : ℝ) :
    (Real.cos (k * (a + b)) =
        (kpBelowBarrierCellTransfer (kpWellWaveNumber m hbar E)
          (kpBarrierDecayConstant m hbar V0 E) a b).trace / 2) ↔
      Real.cos (k * (a + b)) =
        kpBelowBarrierDiscriminant (kpWellWaveNumber m hbar E)
          (kpBarrierDecayConstant m hbar V0 E) a b := by
  sorry

/-- Analytic continuation: the above-barrier closed form at barrier wave number `iβ` is the
below-barrier discriminant. -/
theorem kpAboveBarrier_continuation (α β a b : ℝ) (hα : α ≠ 0) (hβ : β ≠ 0) :
    kpAboveBarrierDiscriminantC (α : ℂ) (a : ℂ) ((β : ℂ) * Complex.I) (b : ℂ) =
      ((kpBelowBarrierDiscriminant α β a b : ℝ) : ℂ) := by
  sorry

/-- Delta-barrier limit along a general filter: barrier width to zero with `β² b → 2P/a`. -/
theorem kpBelowBarrier_delta_limit {ι : Type*} {l : Filter ι} (α a P : ℝ) (β b : ι → ℝ)
    (hPos : ∀ᶠ t in l, 0 < β t ∧ 0 < b t)
    (hWidth : Tendsto b l (𝓝 0))
    (hStrength : Tendsto (fun t => β t ^ 2 * b t) l (𝓝 (2 * P / a))) :
    Tendsto (fun t => kpBelowBarrierDiscriminant α (β t) a (b t)) l
      (𝓝 (Real.cos (α * a) + P * (Real.sin (α * a) / (α * a)))) := by
  sorry

/-- The delta-barrier limit at fixed strength `P = m V0 a b / ħ²`: with `β² = 2P/(ab) − α²`,
the discriminant tends to `cos(αa) + P sin(αa)/(αa)` as `b → 0⁺`. -/
theorem kpBelowBarrier_delta_limit_fixed_strength {α a P : ℝ} (hWell : 0 < a)
    (hStrengthPos : 0 < P) :
    Tendsto (fun b : ℝ => kpBelowBarrierDiscriminant α
        (Real.sqrt (2 * P / (a * b) - α ^ 2)) a b) (𝓝[>] 0)
      (𝓝 (Real.cos (α * a) + P * (Real.sin (α * a) / (α * a)))) := by
  sorry

end Coelestis.CondensedMatter

