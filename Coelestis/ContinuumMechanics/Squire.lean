import Mathlib

set_option autoImplicit false

/-!
# FL-13 · Squire's theorem for parallel shear flow (proof)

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
is attained by two-dimensional disturbances. This row of the proof queue is stated correctly: the
scaling `α̃ = √(α² + β²)`, `R̃e = αRe/α̃` is Squire's, with `c` unchanged.

**Setting.** `U : ℝ → ℝ` and `φ : ℝ → ℂ`; derivatives are Mathlib's `iteratedDeriv` (for `φ`, the
complex-valued derivative in the real variable `y`). `OrrSommerfeldEq U α β Re φ c y` is the equation
above at one point `y`, written with the factor `iαRe` as `I * ((α * Re : ℝ) : ℂ)` in a denominator.
`IsOrrSommerfeldMode a b U α β Re φ c` is the eigenvalue problem on the closed channel `[a, b]`:
`φ` is `C⁴` on `ℝ`, the equation holds at every `y ∈ [a, b]`, and `φ = φ' = 0` at `y = a, b`.
`squireAlpha α β = √(α² + β²)`, `squireReynolds α β Re = α Re / √(α² + β²)`.
No hypotheses are needed for the equivalences: if `αRe = 0` both sides divide by `0`
(Lean's junk value, giving the same truncated equation) and if `α = β = 0` both Squire quantities are
`0`, so the identity still holds. The corollaries assume the physical range `α > 0`, `Re > 0`
(`β` arbitrary); then `α̃ > 0` and `0 < R̃e ≤ Re`. A mode is *nontrivial* if `φ ≠ 0`; *neutral* means
`c.im = 0`, *unstable* means `c.im > 0` (growth rate `α c_i`).

Propositions:
* FL-13.1 `orrSommerfeldEq_iff_squire`: pointwise, the 3D equation for `(α, β, Re)` holds iff the 2D
  equation for `(squireAlpha α β, 0, squireReynolds α β Re)` holds, with the same `φ`, `c`.
* FL-13.2 `isOrrSommerfeldMode_iff_squire`: the same for the full eigenvalue problem with walls.
* FL-13.3 `squireReynolds_pos_le`: for `α > 0`, `Re > 0`: `0 < squireReynolds α β Re ≤ Re`
  (with equality iff `β = 0`, not stated).
* FL-13.4 `squire_neutral`: a nontrivial neutral 3D mode at `Re` gives a nontrivial neutral 2D mode
  at wavenumber `α̃ > 0` and Reynolds number `0 < R̃e ≤ Re`.
* FL-13.5 `squire_unstable`: the same for an unstable 3D mode (`c.im > 0`).

**Not covered here.** Existence of eigenvalues, the neutral curve and the value of the critical
Reynolds number (e.g. 5772 for plane Poiseuille flow) are not needed and not stated; nor is the
statement in terms of an infimum over all modes (it follows directly from FL-13.4/13.5). The
derivation of the Orr–Sommerfeld equation from the linearised Navier–Stokes equations (FL-05) is not
formalised: the equation is taken as the definition. Squire's companion equation for the normal
vorticity, unbounded domains (boundary layers, `y ∈ [0, ∞)`), compressible, stratified or
non-parallel flows, and the comparison of growth rates `α̃ c_i ≥ α c_i` are not stated.

**Proof sketch.** The equation depends on `(α, β, Re)` only through `k² = α² + β²` and the product
`αRe` (`orrSommerfeldEq_congr`). Squire's map preserves both: `α̃² + 0² = α² + β²` because
`√x² = x` for `x ≥ 0`, and `α̃ · R̃e = αRe` by cancelling `α̃` (if `α̃ = 0` then `α = 0` and both sides
are `0`). The wall conditions and smoothness do not involve the parameters. For the bound,
`α ≤ |α| ≤ √(α² + β²)`, so `αRe/α̃ ≤ Re` when `Re > 0`. The corollaries reuse `φ` and `c`.
Only Mathlib is used.

This file holds the proofs; the reviewed statements are in
`CoelestisStatements/ContinuumMechanics/Squire.lean` under the same names, and `lake comparator`
checks that these proofs prove exactly those statements. Catalogue id FL-13 (propositions
FL-13.1–FL-13.5).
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

/-- The Orr–Sommerfeld equation depends on `(α, β, Re)` only through `α² + β²` and `αRe`. -/
theorem orrSommerfeldEq_congr {U : ℝ → ℝ} {α β Re α' β' Re' : ℝ} {φ : ℝ → ℂ} {c : ℂ} {y : ℝ}
    (hK : α ^ 2 + β ^ 2 = α' ^ 2 + β' ^ 2) (hARe : α * Re = α' * Re') :
    OrrSommerfeldEq U α β Re φ c y ↔ OrrSommerfeldEq U α' β' Re' φ c y := by
  unfold OrrSommerfeldEq
  rw [hK, hARe]

/-- Squire's wavenumber squared: `α̃² + 0² = α² + β²`. -/
theorem squire_k2 (α β : ℝ) : squireAlpha α β ^ 2 + 0 ^ 2 = α ^ 2 + β ^ 2 := by
  unfold squireAlpha
  rw [Real.sq_sqrt (by positivity)]
  ring

/-- Squire's product: `α̃ · R̃e = α Re`. -/
theorem squire_mul (α β Re : ℝ) : squireAlpha α β * squireReynolds α β Re = α * Re := by
  unfold squireReynolds
  by_cases hk : squireAlpha α β = 0
  · have hα : α = 0 := by
      have h := squire_k2 α β
      rw [hk] at h
      nlinarith [sq_nonneg α, sq_nonneg β]
    unfold squireAlpha at hk
    simp [hα]
  · exact mul_div_cancel₀ _ hk

/-- FL-13.1 · Squire's transformation, pointwise: the 3D Orr–Sommerfeld equation for `(α, β, Re)`
holds at `y` iff the 2D equation for `(α̃, 0, R̃e)` holds at `y`, with the same `φ` and `c`. -/
theorem orrSommerfeldEq_iff_squire (U : ℝ → ℝ) (α β Re : ℝ) (φ : ℝ → ℂ) (c : ℂ) (y : ℝ) :
    OrrSommerfeldEq U α β Re φ c y ↔
      OrrSommerfeldEq U (squireAlpha α β) 0 (squireReynolds α β Re) φ c y :=
  orrSommerfeldEq_congr (squire_k2 α β).symm (squire_mul α β Re).symm

/-- FL-13.2 · Squire's transformation for the channel eigenvalue problem: `(φ, c)` is a 3D
Orr–Sommerfeld mode for `(α, β, Re)` iff it is a 2D mode for `(α̃, 0, R̃e)`. -/
theorem isOrrSommerfeldMode_iff_squire (a b : ℝ) (U : ℝ → ℝ) (α β Re : ℝ) (φ : ℝ → ℂ) (c : ℂ) :
    IsOrrSommerfeldMode a b U α β Re φ c ↔
      IsOrrSommerfeldMode a b U (squireAlpha α β) 0 (squireReynolds α β Re) φ c := by
  constructor
  · intro h
    exact ⟨h.smooth, fun y hy => (orrSommerfeldEq_iff_squire U α β Re φ c y).1 (h.eq y hy),
      h.wall_lower, h.wall_upper⟩
  · intro h
    exact ⟨h.smooth, fun y hy => (orrSommerfeldEq_iff_squire U α β Re φ c y).2 (h.eq y hy),
      h.wall_lower, h.wall_upper⟩

/-- FL-13.3 · For `α > 0` and `Re > 0` Squire's Reynolds number is positive and at most `Re`; the
2D wavenumber is positive. -/
theorem squireReynolds_pos_le (α β Re : ℝ) (hα : 0 < α) (hRe : 0 < Re) :
    0 < squireAlpha α β ∧ 0 < squireReynolds α β Re ∧ squireReynolds α β Re ≤ Re := by
  have hk : 0 < squireAlpha α β := Real.sqrt_pos.2 (by positivity)
  have hαk : α ≤ squireAlpha α β :=
    (le_abs_self α).trans (Real.abs_le_sqrt (by nlinarith [sq_nonneg β]))
  refine ⟨hk, div_pos (mul_pos hα hRe) hk, ?_⟩
  change α * Re / squireAlpha α β ≤ Re
  rw [div_le_iff₀ hk]
  nlinarith

/-- FL-13.4 · **Squire's theorem, neutral modes.** If a nontrivial 3D mode with `α > 0` is neutral
(`c.im = 0`) at Reynolds number `Re > 0`, then a nontrivial neutral 2D mode exists at a positive
wavenumber `α̃` and a Reynolds number `0 < R̃e ≤ Re`. -/
theorem squire_neutral (a b : ℝ) (U : ℝ → ℝ) (α β Re : ℝ) (φ : ℝ → ℂ) (c : ℂ)
    (hα : 0 < α) (hRe : 0 < Re) (hMode : IsOrrSommerfeldMode a b U α β Re φ c)
    (hNontriv : φ ≠ 0) (hNeutral : c.im = 0) :
    ∃ α₂ Re₂ : ℝ, 0 < α₂ ∧ 0 < Re₂ ∧ Re₂ ≤ Re ∧
      ∃ (φ₂ : ℝ → ℂ) (c₂ : ℂ), φ₂ ≠ 0 ∧ c₂.im = 0 ∧ IsOrrSommerfeldMode a b U α₂ 0 Re₂ φ₂ c₂ := by
  obtain ⟨hk, hR, hle⟩ := squireReynolds_pos_le α β Re hα hRe
  exact ⟨_, _, hk, hR, hle, φ, c, hNontriv, hNeutral,
    (isOrrSommerfeldMode_iff_squire a b U α β Re φ c).1 hMode⟩

/-- FL-13.5 · **Squire's theorem, unstable modes.** If a nontrivial 3D mode with `α > 0` is
unstable (`c.im > 0`) at Reynolds number `Re > 0`, then a nontrivial unstable 2D mode exists at a
positive wavenumber `α̃` and a Reynolds number `0 < R̃e ≤ Re`. -/
theorem squire_unstable (a b : ℝ) (U : ℝ → ℝ) (α β Re : ℝ) (φ : ℝ → ℂ) (c : ℂ)
    (hα : 0 < α) (hRe : 0 < Re) (hMode : IsOrrSommerfeldMode a b U α β Re φ c)
    (hNontriv : φ ≠ 0) (hUnstable : 0 < c.im) :
    ∃ α₂ Re₂ : ℝ, 0 < α₂ ∧ 0 < Re₂ ∧ Re₂ ≤ Re ∧
      ∃ (φ₂ : ℝ → ℂ) (c₂ : ℂ), φ₂ ≠ 0 ∧ 0 < c₂.im ∧ IsOrrSommerfeldMode a b U α₂ 0 Re₂ φ₂ c₂ := by
  obtain ⟨hk, hR, hle⟩ := squireReynolds_pos_le α β Re hα hRe
  exact ⟨_, _, hk, hR, hle, φ, c, hNontriv, hUnstable,
    (isOrrSommerfeldMode_iff_squire a b U α β Re φ c).1 hMode⟩

end Coelestis.ContinuumMechanics
