import CoelestisStatements.QuantumInformation.FuchsVanDeGraaf

/-!
# Helstrom bound for binary quantum state discrimination (statements)

Finite-dimensional density matrices `ρ₀ ρ₁ : QIT.State a` over a finite index type `a`, prior
weights `p₀ p₁ : ℝ` with `p₀ + p₁ = 1`, and a two-outcome measurement `(M₀, 1 − M₀)` with
`0 ≤ M₀ ≤ 1` (both `M₀` and `1 − M₀` positive semidefinite). The success probability is
`P(M₀) = p₀ Re tr(M₀ ρ₀) + p₁ Re tr((1 − M₀) ρ₁)` and `Δ = p₀ ρ₀ − p₁ ρ₁`. The trace norm is
Lean-QIT's `‖M‖₁ = tr √(Mᴴ M)` (`QIT.traceNorm`), the same one QI-30 uses.

Stated here:

* `helstrom_upper`: `P(M₀) ≤ ½ (1 + ‖Δ‖₁)` for every such `M₀`;
* `helstrom_attained`: if `Δ = V diag(r) Vᴴ` with `Vᴴ V = 1` and `r` real, the projector
  `P₊ = V diag(1_{rᵢ > 0}) Vᴴ` onto the positive spectral subspace of `Δ` satisfies
  `0 ≤ P₊ ≤ 1`, `P₊² = P₊` and `P(P₊) = ½ (1 + ‖Δ‖₁)`;
* `helstrom_max`: `½ (1 + ‖Δ‖₁)` is the greatest success probability over all two-outcome
  measurements (the spectral decomposition is taken from Mathlib's spectral theorem);
* `helstrom_equal_priors`: for `p₀ = p₁ = ½` the maximum is `½ (1 + D(ρ₀, ρ₁))`, with the
  trace distance `D = ½ ‖ρ₀ − ρ₁‖₁` of QI-30 (`fvdgTraceDistance`).

The priors are not assumed nonnegative: the bound and its attainment hold for any real weights
with `p₀ + p₁ = 1`, which includes every probability vector.

Proof sketch. `P(M₀) = p₁ + Re tr(M₀ Δ)` because `tr ρ₁ = 1`. Write `Δ = Δ₊ − Δ₋` with the
spectral positive and negative parts. Then `Re tr(M₀ Δ₋) ≥ 0` and `Re tr((1 − M₀) Δ₊) ≥ 0`, so
`Re tr(M₀ Δ) ≤ tr Δ₊ = Σ max(rᵢ, 0) = ½ (Σ |rᵢ| + Σ rᵢ) = ½ (‖Δ‖₁ + p₀ − p₁)`, using
`‖V diag(r) Vᴴ‖₁ = Σ |rᵢ|` and `tr Δ = p₀ − p₁`. The projector `P₊` gives `tr(P₊ Δ) = tr Δ₊`.

Not covered: infinite-dimensional states, more than two hypotheses (the finite-ensemble dual
certificate is the imported QI-94), and uniqueness of the optimal measurement.

Catalogue id: QI-139 (extension of QI-94).
Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.QuantumInformation

open QIT Matrix
open scoped ComplexOrder MatrixOrder

noncomputable section

variable {a : Type*} [Fintype a] [DecidableEq a]

/-- Success probability `p₀ Re tr(M₀ ρ₀) + p₁ Re tr((1 − M₀) ρ₁)` of the two-outcome
measurement `(M₀, 1 − M₀)` guessing `ρ₀` on outcome 0 and `ρ₁` on outcome 1. -/
def helstromScore (p0 p1 : ℝ) (ρ0 ρ1 : State a) (M0 : CMatrix a) : ℝ :=
  p0 * (M0 * ρ0.matrix).trace.re + p1 * ((1 - M0) * ρ1.matrix).trace.re

/-- The Helstrom operator `Δ = p₀ ρ₀ − p₁ ρ₁`. -/
def helstromDelta (p0 p1 : ℝ) (ρ0 ρ1 : State a) : CMatrix a :=
  (p0 : ℂ) • ρ0.matrix - (p1 : ℂ) • ρ1.matrix

/-- The projector `V diag(1_{rᵢ > 0}) Vᴴ` onto the positive spectral subspace of
`V diag(r) Vᴴ`. -/
def helstromProjector (V : CMatrix a) (r : a → ℝ) : CMatrix a :=
  V * diagonal (fun i => ((if 0 < r i then 1 else 0 : ℝ) : ℂ)) * Vᴴ

/-- `‖V diag(r) Vᴴ‖₁ = Σ |rᵢ|` for unitary `V` and real `r`. -/
theorem helstrom_traceNorm_conjDiag (V : CMatrix a) (hV : Vᴴ * V = 1) (r : a → ℝ) :
    traceNorm (V * diagonal (fun i => (r i : ℂ)) * Vᴴ) = ∑ i, |r i| := by
  sorry

/-- Helstrom upper bound: every two-outcome measurement `(M₀, 1 − M₀)` with `0 ≤ M₀ ≤ 1`
has success probability at most `½ (1 + ‖p₀ ρ₀ − p₁ ρ₁‖₁)`. -/
theorem helstrom_upper (p0 p1 : ℝ) (ρ0 ρ1 : State a) (hsum : p0 + p1 = 1) (M0 : CMatrix a)
    (hM0 : M0.PosSemidef) (hM0I : (1 - M0).PosSemidef) :
    helstromScore p0 p1 ρ0 ρ1 M0 ≤ 1 / 2 * (1 + traceNorm (helstromDelta p0 p1 ρ0 ρ1)) := by
  sorry

/-- Helstrom attainment: for a spectral decomposition `Δ = V diag(r) Vᴴ` of
`Δ = p₀ ρ₀ − p₁ ρ₁`, the projector onto the positive spectral subspace of `Δ` is a valid
effect (`0 ≤ P₊ ≤ 1`, `P₊² = P₊`) whose success probability is `½ (1 + ‖Δ‖₁)`. -/
theorem helstrom_attained (p0 p1 : ℝ) (ρ0 ρ1 : State a) (hsum : p0 + p1 = 1)
    (V : CMatrix a) (hV : Vᴴ * V = 1) (r : a → ℝ)
    (hΔ : helstromDelta p0 p1 ρ0 ρ1 = V * diagonal (fun i => (r i : ℂ)) * Vᴴ) :
    (helstromProjector V r).PosSemidef ∧ (1 - helstromProjector V r).PosSemidef ∧
      helstromProjector V r * helstromProjector V r = helstromProjector V r ∧
      helstromScore p0 p1 ρ0 ρ1 (helstromProjector V r) =
        1 / 2 * (1 + traceNorm (helstromDelta p0 p1 ρ0 ρ1)) := by
  sorry

/-- Helstrom closed form: `½ (1 + ‖p₀ ρ₀ − p₁ ρ₁‖₁)` is the greatest success probability over
all two-outcome measurements `(M₀, 1 − M₀)` with `0 ≤ M₀ ≤ 1`. -/
theorem helstrom_max (p0 p1 : ℝ) (ρ0 ρ1 : State a) (hsum : p0 + p1 = 1) :
    IsGreatest {s : ℝ | ∃ M0 : CMatrix a, M0.PosSemidef ∧ (1 - M0).PosSemidef ∧
        s = helstromScore p0 p1 ρ0 ρ1 M0}
      (1 / 2 * (1 + traceNorm (helstromDelta p0 p1 ρ0 ρ1))) := by
  sorry

/-- For equal priors, `‖½ ρ₀ − ½ ρ₁‖₁` is the QI-30 trace distance `D(ρ₀, ρ₁)`. -/
theorem helstrom_traceNorm_equal_priors (ρ0 ρ1 : State a) :
    traceNorm (helstromDelta (1 / 2) (1 / 2) ρ0 ρ1) = fvdgTraceDistance ρ0 ρ1 := by
  sorry

/-- Equal priors: the optimal success probability is `½ (1 + D(ρ₀, ρ₁))`, with the QI-30 trace
distance `D(ρ₀, ρ₁) = ½ ‖ρ₀ − ρ₁‖₁`. -/
theorem helstrom_equal_priors (ρ0 ρ1 : State a) :
    IsGreatest {s : ℝ | ∃ M0 : CMatrix a, M0.PosSemidef ∧ (1 - M0).PosSemidef ∧
        s = helstromScore (1 / 2) (1 / 2) ρ0 ρ1 M0}
      (1 / 2 * (1 + fvdgTraceDistance ρ0 ρ1)) := by
  sorry

end

end Coelestis.QuantumInformation
