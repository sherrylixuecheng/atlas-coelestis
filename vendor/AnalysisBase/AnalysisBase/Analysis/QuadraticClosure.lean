import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Quadratic closure of a self-improving scalar inequality

One scalar lemma, with no PDE content: a finite nonnegative quantity `M` that satisfies the
*self-referential* quadratic bound

`M² ≤ A + θ₁·M + θ₂·M²`,   `θ₂ ≤ 1/2`

obeys the closed bound `M ≤ 2√A + 2θ₁`.  This is the last step of a bootstrap argument, where
`A` carries the initial datum, `θ₁` the additive (linear-in-`M`) forcing and `θ₂` the small
multiplicative forcing that must be absorbed.

## Main results

* `QuadraticClosure.sqrt_add_sq_le` — `√(A + θ²) ≤ √A + θ` for `A, θ ≥ 0` (the subadditivity of
  `√` in the shape the closure needs; Mathlib has no `Real.sqrt_add_le`).
* `QuadraticClosure.quadratic_closure` — the closure itself.

## Finiteness is a hypothesis in the source and is carried by the type here

The paper statement this formalizes hypothesizes `M < ∞` and observes that dropping it makes the
inequality vacuous (`M = +∞` satisfies it and says nothing).  In Lean `M : ℝ` is finite by
construction, so the hypothesis is discharged at the type — **which means the obligation moves to
the caller**: whoever produces `M` as a supremum must supply the boundedness that makes the
supremum a real number rather than the junk value `0`.  A caller taking `M := sSup (E '' S)` needs
`BddAbove (E '' S)` for exactly this reason.

## Sharpness

The sharp route (solving `½M² − θ₁M − A ≤ 0`) gives `M ≤ 2θ₁ + √(2A)`, better in the
`A`-coefficient by `√2`.  The Young route below is used instead because it costs one square
expansion and one division by `4`, and in the intended application the `A`-term is not the
binding one.
-/

namespace QuadraticClosure

/-- **Subadditivity of `√` in the shape the closure needs.**  For `0 ≤ A` and `0 ≤ θ`,

`√(A + θ²) ≤ √A + θ`.

Mathlib carries no `Real.sqrt_add_le`; this is the `y = θ²` case of `√(x+y) ≤ √x + √y`, stated
with the square already taken because that is how the closure produces it. -/
theorem sqrt_add_sq_le {A θ : ℝ} (hA : 0 ≤ A) (hθ : 0 ≤ θ) :
    Real.sqrt (A + θ ^ 2) ≤ Real.sqrt A + θ := by
  have hs : (0 : ℝ) ≤ Real.sqrt A := Real.sqrt_nonneg A
  have hsq : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA
  have hkey : A + θ ^ 2 ≤ (Real.sqrt A + θ) ^ 2 := by
    nlinarith [mul_nonneg hs hθ]
  calc Real.sqrt (A + θ ^ 2)
      ≤ Real.sqrt ((Real.sqrt A + θ) ^ 2) := Real.sqrt_le_sqrt hkey
    _ = Real.sqrt A + θ := Real.sqrt_sq (by linarith)

/-- **Quadratic closure.**  Let `M, A, θ₁ ≥ 0` and `0 ≤ θ₂ ≤ 1/2` satisfy the self-referential
bound

`M² ≤ A + θ₁·M + θ₂·M²`.

Then `M ≤ 2√A + 2θ₁`.

Proof: Young in the exact form `θ₁M ≤ θ₁² + ¼M²` (i.e. `0 ≤ (θ₁ − ½M)²` expanded) and
`θ₂M² ≤ ½M²` give `M² ≤ (A + θ₁²) + ¾M²`, hence `M² ≤ 4(A + θ₁²)`, hence
`M ≤ 2√(A + θ₁²) ≤ 2(√A + θ₁)` by `sqrt_add_sq_le`.

The subtraction of `¾M²` is legitimate exactly because `M` is a real number; see the module
docstring on where that obligation lands for a caller whose `M` is a supremum.

`_hθ₂ : 0 ≤ θ₂` is the lower half of the source's `θ₂ ∈ [0, ½]`.  It is kept in the signature so
the hypothesis list matches the source, and named with a leading underscore because the proof
needs only the upper half (`θ₂M² ≤ ½M²` follows from `θ₂ ≤ ½` and `M² ≥ 0` alone). -/
theorem quadratic_closure {M A θ₁ θ₂ : ℝ} (hM : 0 ≤ M) (hA : 0 ≤ A) (hθ₁ : 0 ≤ θ₁)
    (_hθ₂ : 0 ≤ θ₂) (hθ₂half : θ₂ ≤ 1 / 2)
    (hquad : M ^ 2 ≤ A + θ₁ * M + θ₂ * M ^ 2) :
    M ≤ 2 * Real.sqrt A + 2 * θ₁ := by
  -- Young: `θ₁ M ≤ θ₁² + ¼ M²`
  have hyoung : θ₁ * M ≤ θ₁ ^ 2 + M ^ 2 / 4 := by nlinarith [sq_nonneg (θ₁ - M / 2)]
  -- the small multiplicative term is at most half of `M²`
  have habs : θ₂ * M ^ 2 ≤ M ^ 2 / 2 := by nlinarith [sq_nonneg M]
  -- hence `M² ≤ 4(A + θ₁²)`
  have hsq : M ^ 2 ≤ 4 * (A + θ₁ ^ 2) := by linarith
  have hAθ : (0 : ℝ) ≤ A + θ₁ ^ 2 := by positivity
  -- take square roots
  have hle : M ≤ 2 * Real.sqrt (A + θ₁ ^ 2) := by
    have h4 : Real.sqrt (4 * (A + θ₁ ^ 2)) = 2 * Real.sqrt (A + θ₁ ^ 2) := by
      rw [show (4 : ℝ) * (A + θ₁ ^ 2) = 2 ^ 2 * (A + θ₁ ^ 2) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    calc M = Real.sqrt (M ^ 2) := (Real.sqrt_sq hM).symm
      _ ≤ Real.sqrt (4 * (A + θ₁ ^ 2)) := Real.sqrt_le_sqrt hsq
      _ = 2 * Real.sqrt (A + θ₁ ^ 2) := h4
  have hsub : Real.sqrt (A + θ₁ ^ 2) ≤ Real.sqrt A + θ₁ := sqrt_add_sq_le hA hθ₁
  linarith

end QuadraticClosure
