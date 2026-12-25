import Mathlib

set_option autoImplicit false

/-!
# FL-13 · Squire's theorem for parallel shear flow (statement)

**Theory.** A viscous incompressible parallel shear flow `u = (U(y), 0, 0)` between walls at
`y = a` and `y = b` is perturbed by a three-dimensional normal mode whose wall-normal velocity is
`v = φ(y) exp(i(αx + βz − αct))`: streamwise wavenumber `α`, spanwise wavenumber `β`, complex wave
speed `c = c_r + i c_i`, Reynolds number `Re`. Eliminating pressure and the other velocity components
from the linearised Navier–Stokes equations gives the **Orr–Sommerfeld equation** (standard form, divided by
`iαRe`):

  `(U − c)(φ'' − k²φ) − U''φ = (iαRe)⁻¹ (φ'''' − 2k²φ'' + k⁴φ)`,   `k² = α² + β²`,

with the no-slip conditions `φ = φ' = 0` at both walls. **Squire's transformation** (1933): put
`α̃ = k = √(α² + β²)` and `α̃ R̃e = α Re`, i.e. `R̃e = α Re / α̃`, and keep `φ` and `c`. Then
`α̃² + 0² = k²` and `i α̃ R̃e = i α Re`, so the equation for the three-dimensional mode `(α, β, Re)` is
literally the equation for the two-dimensional mode `(α̃, 0, R̃e)`. Since `|α| ≤ α̃`, `R̃e ≤ Re`:
whenever a 3D mode is neutral (`c_i = 0`) or unstable (`c_i > 0`) at `Re`, a 2D mode with the same
`φ, c` is neutral or unstable at the smaller Reynolds number `R̃e`. Hence the critical Reynolds number
is attained by two-dimensional disturbances. The scaling `α̃ = √(α² + β²)`, `R̃e = αRe/α̃` is
Squire's, with `c` unchanged.

**Setting.** `U : ℝ → ℝ` and `φ : ℝ → ℂ`; derivatives are Mathlib's `iteratedDeriv` (for `φ`, the
complex-valued derivative in the real variable `y`). `OrrSommerfeldEq U α β Re φ c y` is the equation
above at one point `y`, written with the factor `iαRe` as `I * ((α * Re : ℝ) : ℂ)` in a denominator.
`IsOrrSommerfeldMode a b U α β Re φ c` is the eigenvalue problem on the closed channel `[a, b]`:
`φ` is `C⁴` on `ℝ`, the equation holds at every `y ∈ [a, b]`, and `φ = φ' = 0` at `y = a, b`.
`squireAlpha α β = √(α² + β²)`, `squireReynolds α β Re = α Re / √(α² + β²)`.
No hypotheses are needed for the equivalences: if `αRe = 0` both sides divide by `0`
(Lean's junk value, giving the same truncated equation) and if `α = β = 0` both Squire quantities are
`0`, so the identity still holds. The corollaries assume the physical range `α > 0`, `Re > 0`
(`β` arbitrary); then `α̃ > 0` and `0 < R̃e ≤ Re`.
`HasOrrSommerfeldMode a b U P α β Re` says that a mode `(φ, c)` exists whose amplitude is nonzero at
some point of the channel `[a, b]` and whose wave speed satisfies the predicate `P`: `P c := c.im = 0`
for neutral modes, `P c := 0 < c.im` for growing ones (growth rate `α c_i`). Requiring `φ ≠ 0` inside
the channel matters: the equation and the walls only constrain `φ` on `[a, b]`, so a `φ` that vanishes
there but not elsewhere would be a fake mode of every flow. It also excludes the degenerate channels
`a ≥ b` (for `a = b` the walls force `φ(a) = 0`; for `a > b` the channel is empty). The critical
Reynolds number for disturbances of class `P` is the infimum of the positive Reynolds numbers at which
such a mode exists, over `α > 0` and all `β` (3D) or over `α > 0` with `β = 0` (2D).

Propositions:
* FL-13.1 `orrSommerfeldEq_iff_squire`: pointwise, the 3D equation for `(α, β, Re)` holds iff the 2D
  equation for `(squireAlpha α β, 0, squireReynolds α β Re)` holds, with the same `φ`, `c`.
* FL-13.2 `isOrrSommerfeldMode_iff_squire`: the same for the full eigenvalue problem with walls.
* FL-13.3 `squireReynolds_pos_le`: for `α > 0`, `Re > 0`: `0 < squireReynolds α β Re ≤ Re`
  (with equality iff `β = 0`, not stated).
* FL-13.9 `squire_mode`: a 3D mode of class `P` at `(α, β, Re)`, `α > 0`, `Re > 0`, is, with the
  same amplitude and wave speed, a 2D mode of class `P` at `(α̃, 0, R̃e)` with `α̃ > 0`,
  `0 < R̃e ≤ Re`.
* FL-13.10 `squire_criticalReynolds`: the critical Reynolds number over 3D disturbances of class `P`
  equals the one over 2D disturbances. If no mode of class `P` exists both sets are empty and both
  infima are `0` by Lean's convention `sInf ∅ = 0`; the statement then has no content.
* FL-13.4 and FL-13.5 (retired 2026-12-25) asked only for `φ ≠ 0` on all of `ℝ` and were satisfied by
  amplitudes vanishing on the channel.

**Not covered here.** Existence of neutral or growing eigenvalues, the neutral curve and the value
of the critical Reynolds number (e.g. 5772 for plane Poiseuille flow) are not stated. The
derivation of the Orr–Sommerfeld equation from the linearised Navier–Stokes equations (FL-05) is not
formalised: the equation is taken as the definition. Squire's companion equation for the normal
vorticity, unbounded domains (boundary layers, `y ∈ [0, ∞)`), compressible, stratified or
non-parallel flows, and the comparison of growth rates `α̃ c_i ≥ α c_i` are not stated.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/ContinuumMechanics/Squire.lean` under the same names, and
`lake comparator` checks that they prove exactly these statements. Catalogue id FL-13 (propositions
FL-13.1–FL-13.3, FL-13.6–FL-13.10).
-/

open Complex

namespace Coelestis.ContinuumMechanics

/-- The **Orr–Sommerfeld equation** at the point `y` for base flow `U`, streamwise wavenumber `α`,
spanwise wavenumber `β`, Reynolds number `Re`, wall-normal amplitude `φ` and wave speed `c`:
`(U − c)(φ'' − k²φ) − U''φ = (φ'''' − 2k²φ'' + k⁴φ) / (iαRe)` with `k² = α² + β²`. -/
def OrrSommerfeldEq (U : ℝ → ℝ) (α β Re : ℝ) (φ : ℝ → ℂ) (c : ℂ) (y : ℝ) : Prop :=
  ((U y : ℂ) - c) * (iteratedDeriv 2 φ y - ((α ^ 2 + β ^ 2 : ℝ) : ℂ) * φ y)
      - ((iteratedDeriv 2 U y : ℝ) : ℂ) * φ y
    = (iteratedDeriv 4 φ y - 2 * ((α ^ 2 + β ^ 2 : ℝ) : ℂ) * iteratedDeriv 2 φ y
        + ((α ^ 2 + β ^ 2 : ℝ) : ℂ) ^ 2 * φ y) / (I * ((α * Re : ℝ) : ℂ))

/-- The Orr–Sommerfeld **eigenvalue problem** in the channel `a ≤ y ≤ b`: `φ` is `C⁴`, satisfies the
Orr–Sommerfeld equation on `[a, b]` and the no-slip conditions `φ = φ' = 0` at both walls. -/
structure IsOrrSommerfeldMode (a b : ℝ) (U : ℝ → ℝ) (α β Re : ℝ) (φ : ℝ → ℂ) (c : ℂ) : Prop where
  smooth : ContDiff ℝ 4 φ
  eq : ∀ y ∈ Set.Icc a b, OrrSommerfeldEq U α β Re φ c y
  wall_lower : φ a = 0 ∧ deriv φ a = 0
  wall_upper : φ b = 0 ∧ deriv φ b = 0

/-- Squire's two-dimensional wavenumber `α̃ = √(α² + β²)`. -/
noncomputable def squireAlpha (α β : ℝ) : ℝ := Real.sqrt (α ^ 2 + β ^ 2)

/-- Squire's two-dimensional Reynolds number `R̃e = α Re / √(α² + β²)`, so that `α̃ R̃e = α Re`. -/
noncomputable def squireReynolds (α β Re : ℝ) : ℝ := α * Re / Real.sqrt (α ^ 2 + β ^ 2)

/-- Formalization result · Orr–Sommerfeld equation respects equality of its parameters. -/
theorem orrSommerfeldEq_congr {U : ℝ → ℝ} {α β Re α' β' Re' : ℝ} {φ : ℝ → ℂ} {c : ℂ} {y : ℝ}
    (hK : α ^ 2 + β ^ 2 = α' ^ 2 + β' ^ 2) (hARe : α * Re = α' * Re') :
    OrrSommerfeldEq U α β Re φ c y ↔ OrrSommerfeldEq U α' β' Re' φ c y := by
  sorry

/-- Proof auxiliary · Squire transformation preserves the squared total wavenumber. -/
theorem squire_k2 (α β : ℝ) : squireAlpha α β ^ 2 + 0 ^ 2 = α ^ 2 + β ^ 2 := by
  sorry

/-- Proof auxiliary · Squire transformation preserves the wavenumber–Reynolds product. -/
theorem squire_mul (α β Re : ℝ) : squireAlpha α β * squireReynolds α β Re = α * Re := by
  sorry

/-- FL-13.1 · Squire's transformation, pointwise: the 3D Orr–Sommerfeld equation for `(α, β, Re)`
holds at `y` iff the 2D equation for `(α̃, 0, R̃e)` holds at `y`, with the same `φ` and `c`. -/
theorem orrSommerfeldEq_iff_squire (U : ℝ → ℝ) (α β Re : ℝ) (φ : ℝ → ℂ) (c : ℂ) (y : ℝ) :
    OrrSommerfeldEq U α β Re φ c y ↔
      OrrSommerfeldEq U (squireAlpha α β) 0 (squireReynolds α β Re) φ c y := by
  sorry

/-- FL-13.2 · Squire's transformation for the channel eigenvalue problem: `(φ, c)` is a 3D
Orr–Sommerfeld mode for `(α, β, Re)` iff it is a 2D mode for `(α̃, 0, R̃e)`. -/
theorem isOrrSommerfeldMode_iff_squire (a b : ℝ) (U : ℝ → ℝ) (α β Re : ℝ) (φ : ℝ → ℂ) (c : ℂ) :
    IsOrrSommerfeldMode a b U α β Re φ c ↔
      IsOrrSommerfeldMode a b U (squireAlpha α β) 0 (squireReynolds α β Re) φ c := by
  sorry

/-- FL-13.3 · For `α > 0` and `Re > 0` Squire's Reynolds number is positive and at most `Re`; the
2D wavenumber is positive. -/
theorem squireReynolds_pos_le (α β Re : ℝ) (hα : 0 < α) (hRe : 0 < Re) :
    0 < squireAlpha α β ∧ 0 < squireReynolds α β Re ∧ squireReynolds α β Re ≤ Re := by
  sorry

/-- A channel mode of class `P`: an Orr–Sommerfeld mode `(φ, c)` on `[a, b]` whose amplitude is
nonzero at some point of the channel and whose wave speed satisfies `P` (`P c := c.im = 0` neutral,
`P c := 0 < c.im` growing). -/
def HasOrrSommerfeldMode (a b : ℝ) (U : ℝ → ℝ) (P : ℂ → Prop) (α β Re : ℝ) : Prop :=
  ∃ (φ : ℝ → ℂ) (c : ℂ), IsOrrSommerfeldMode a b U α β Re φ c ∧
    (∃ y ∈ Set.Icc a b, φ y ≠ 0) ∧ P c

/-- FL-13.9 · **Squire's theorem, mode form.** Every 3D mode of class `P` with `α > 0` at Reynolds
number `Re > 0` is, with the same amplitude and wave speed, a 2D mode of class `P` at the positive
wavenumber `α̃` and a Reynolds number `0 < R̃e ≤ Re`. -/
theorem squire_mode {a b : ℝ} {U : ℝ → ℝ} {P : ℂ → Prop} {α β Re : ℝ}
    (hα : 0 < α) (hRe : 0 < Re) (hMode : HasOrrSommerfeldMode a b U P α β Re) :
    0 < squireAlpha α β ∧ 0 < squireReynolds α β Re ∧ squireReynolds α β Re ≤ Re ∧
      HasOrrSommerfeldMode a b U P (squireAlpha α β) 0 (squireReynolds α β Re) := by
  sorry

/-- FL-13.10 · **Squire's theorem, critical Reynolds number.** The infimum of the positive Reynolds
numbers at which a mode of class `P` exists is the same over 3D disturbances (`α > 0`, any `β`) and
over 2D disturbances (`α > 0`, `β = 0`). -/
theorem squire_criticalReynolds (a b : ℝ) (U : ℝ → ℝ) (P : ℂ → Prop) :
    sInf {Re : ℝ | 0 < Re ∧ ∃ α β, 0 < α ∧ HasOrrSommerfeldMode a b U P α β Re} =
      sInf {Re : ℝ | 0 < Re ∧ ∃ α, 0 < α ∧ HasOrrSommerfeldMode a b U P α 0 Re} := by
  sorry

end Coelestis.ContinuumMechanics
