import LandauDamping.Limit.Existence.Barrier.Main
import LandauDamping.Limit.Existence.Barrier.UnconditionalHi

/-!
# Conjugate symmetry of the *glued* constructed field, from the horizon family

`Limit.conjSymmetric_of_duhamel` (`Limit/Existence/Barrier/Main.lean`) propagates conjugate
symmetry from the datum to a Duhamel solution **on one two-sided window** `[-σ, σ]`: the reflected
field `𝒞w` solves the same Duhamel problem with the same datum — `Limit.regProfileRhsZero_conjRefl`
is the equivariance of the order-`0` vector field — and `Limit.duhamel_unique_long` identifies the
two. The unconditional existence chain, however, does not produce one solution on one window: it
produces a *horizon family* `c : ℕ → ℝ → MixedCoeffField d d`, each member solving on its own
`[-n, n]`, and reads them off through `Limit.glue`.

This module is the one-line bridge between those two shapes. At a time `t` the glued field *is* the
member at the covering horizon (`Limit.glue_apply`, definitional), and `t` lies in that member's own
window (`Limit.abs_le_glueIndex`), so the window statement applies verbatim.

## Why this matters, and what it is not

⚠ **This is not `MATH-P08-conjsym-open`.** That register entry is about the *equivalence* "`f` real
a.e. ⟺ `f̂` conjugate-symmetric", whose backward direction needs a Mathlib conjugation law for
`Lp.fourierTransform` that does not exist. What is proved here is bare conjugate symmetry of **one
constructed object**, by propagation from a conjugate-symmetric datum through an ODE-uniqueness
argument — no Fourier conjugation law is used anywhere beneath it, and none of its inputs mentions
one. The general entry stands unchanged; see `MATH-R8-epsilonlimitsetup-uniform-regclass`'s lead
paragraph on correction (4′), which is what this module pays.

## Main result

* `Limit.conjSymmetric_glue_of_horizonFamily`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory PeriodicBox

open scoped ComplexConjugate

noncomputable section

variable {d : ℕ}

/-- **The glued field of a Duhamel horizon family is conjugate-symmetric at every real time.**

Each member `c n` is a Duhamel solution on its own window `[-n, n]` from the *same* datum `c_in`,
with continuous velocity fibres, an interval-integrable right-hand side and an envelope bound
`EnvBound q₀ (B n)` there. `Limit.conjSymmetric_of_duhamel` therefore applies to it at `σ = n`, and
`Limit.glue c t` is by definition `c (Limit.glueIndex t) t` at a horizon that covers `t`.

The envelope constant `B` is a bare function of the horizon: nothing here reads its shape, so the
statement is indifferent to the `Limit.barrierHi` grading its only caller supplies.

Regime: every real time (both signs — the windows are two-sided), every `d`, every `0 < ε`, every
`0 ≤ q₀` (**no** `q₀ > d` here, that threshold entering only through the estimates that build the
family), every `W` with `C_W > 0`, `γ ≥ 1` and `Ŵ` conjugate-symmetric, every conjugate-symmetric
equilibrium and datum.

Faithfulness: exact (a helper; no source label). -/
theorem conjSymmetric_glue_of_horizonFamily {ε q0 Sf0 C_W gamma : ℝ} {B : ℕ → ℝ}
    (hε : 0 < ε) (hq0 : 0 ≤ q0) (hSf0 : 0 ≤ Sf0) (hCW : 0 < C_W) (hgam : 1 ≤ gamma)
    (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (hWconj : ∀ l : LatticeVec d, W (-l) = conj (W l))
    {f0 : (Fin d → ℕ) → MixedCoeffField d d} (hf0 : EnvBound (q0 + 1) Sf0 (f0 0))
    (hf0cont : ∀ m : LatticeVec d, Continuous (f0 0 m)) (hf0conj : conjRefl (f0 0) = f0 0)
    {c_in : MixedCoeffField d d} (hinconj : conjRefl c_in = c_in)
    {c : ℕ → ℝ → MixedCoeffField d d}
    (hcont : ∀ n : ℕ, ∀ t ∈ Set.Icc (-(n : ℝ)) (n : ℝ), ∀ k : LatticeVec d,
      Continuous (c n t k))
    (hint : ∀ n : ℕ, ∀ t ∈ Set.Icc (-(n : ℝ)) (n : ℝ),
      ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
        IntervalIntegrable (fun s => regProfileRhsZero ε W f0 s (c n s) k η) volume 0 t)
    (hduh : ∀ n : ℕ, ∀ t ∈ Set.Icc (-(n : ℝ)) (n : ℝ),
      ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
        c n t k η = c_in k η + ∫ s in (0 : ℝ)..t, regProfileRhsZero ε W f0 s (c n s) k η)
    (henv : ∀ n : ℕ, ∀ t ∈ Set.Icc (-(n : ℝ)) (n : ℝ), EnvBound q0 (B n) (c n t)) :
    ∀ (t : ℝ) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      glue c t (-k) (-η) = conj (glue c t k η) := by
  intro t k η
  have hmem : t ∈ Set.Icc (-((glueIndex t : ℕ) : ℝ)) ((glueIndex t : ℕ) : ℝ) :=
    abs_le.mp (abs_le_glueIndex t)
  have h := conjSymmetric_of_duhamel (σ := ((glueIndex t : ℕ) : ℝ)) (S := B (glueIndex t))
    hε hq0 (Nat.cast_nonneg _) hSf0 hCW hgam W hW hWconj hf0 hf0cont hf0conj hinconj
    (hcont (glueIndex t)) (hint (glueIndex t)) (hduh (glueIndex t)) (henv (glueIndex t))
  simpa only [glue_apply] using h t hmem k η

end

end Limit

end LandauDamping
