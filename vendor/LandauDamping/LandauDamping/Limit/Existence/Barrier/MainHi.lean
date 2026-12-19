import LandauDamping.Limit.Existence.Barrier.GradedGrowth

/-!
# P20 graded barrier, item 22 — the graded a-priori barrier, in `hbarrierHi`'s exact shape

`_formalization/p20_apriori_barrier.blueprint.md` §10, item 22, `label:prop:P00-continuation` (the
graded form). `Limit/Existence/Barrier/GradedGrowth.lean`'s per-order Grönwall
(`Limit.envBound_momentOf_le_of_duhamel`, item 21) quantified over the horizon `σ` and over the
solution `w`, in the shape

    ∀ σ ≥ 0, ∀ w,  (w has smooth velocity fibres on [−σ, σ])
                 → (w's graded right-hand side is interval-integrable from 0 on [−σ, σ])
                 → (w lies in the graded envelope space on [−σ, σ], with SOME sequence of constants)
                 → (w solves the graded Duhamel problem from 0 on [−σ, σ] with datum f^in)
                 → ∀ t ∈ [−σ, σ], ∀ β, EnvBound q₀ (B σ (∑ β)) (momentOf w t β) ,

with `B = Limit.barrierHi d hε q₀ C_W γ N_in S_{f⁰} S_in`, built from the parameters and the datum
alone. That is **character for character** the `hbarrierHi` hypothesis of all four consumers —
`Limit.exists_family_regProfileHiSolution`,
`Limit.exists_global_regProfileHiSolution_of_barrier` (`Limit/Existence/ContinuationHi.lean`),
`Limit.exists_globalData13_solution_fields_glued_of_barrierHi`
(`Limit/Existence/Gevrey/FieldsGlobalHi.lean`) and
`Limit.exists_globalData13_solution_fields_glued_of_barrierHi_gev`
(`Limit/Existence/Gevrey/ClosureGlobalHi.lean`) — after the one clamp
`Limit.barrierGradeHi_of_nonneg` that makes the grading globally monotone.
`Limit/Existence/Barrier/UnconditionalHi.lean` performs those four compositions.

## Two corrections to the blueprint's printed plan, both simplifications

The blueprint prints item 22 as item 21 *plus* a separately-written degenerate branch at `σ = 0`
(*"the window is `{0}`, the integral is `0` by `intervalIntegral.integral_same`"*), mirroring
`Limit.barrier_regProfileRhsZero`'s own `rcases eq_or_lt_of_le hσ`. **That branch does not exist
here, and its absence is not a gap.** Item 21 landed at `hσ : 0 ≤ σ` rather than the blueprint's
`0 < σ`: the strict inequality was there only to feed the open-to-closed transfer of item 20, and
the graded step never differentiates, so every inequality of the graded chain already holds on the
closed window (`Barrier/GradedGrowth.lean`'s module docstring records the measurement). At `σ = 0`
the window is `{0}`, both Grönwalls run at `ρ = 0`, and item 21's estimate is the datum's own — a
genuine instance rather than a special case. Item 22 is therefore item 21 with its `σ` and `w`
moved into the conclusion, and nothing else.

The second correction is inherited: item 21's own induction is the **cumulative** one
(`∀ β, ∑ j, β j ≤ n → …`), not the blueprint's printed `= n`. That shape change is internal to item
21; the statement below is the blueprint's, unchanged.

## ⚠ The disclosed divergence this file's conclusion carries: the `max 1` at order `0`

`Limit.barrierHi … σ 0 = max 1 (Limit.barrierConst … σ …)`, not `Limit.barrierConst … σ …` bare.
The clamp is forced by `Limit.rhsMomentEnvConst_le_of_order`'s field `hone : 1 ≤ Sh 0` — the
background term of the graded right-hand side carries no budget of its own and is absorbed against
it — and `Limit.barrierConst` has no lower bound of `1`. It only *enlarges* the constant, so it
weakens the conclusion at order `0` and at no other order; at every `n ≥ 1` the recursion's `max`
arms already dominate `1`.

**This is the declaration the divergence attaches to**, which is why `DEC-P20-graded-order0-clamp`
is filed here rather than at `Limit.barrierHiConst`, where the definition lives but where no
conclusion about a solution exists yet (blueprint §10.6 item 7, and `Barrier/GradedBudget.lean`'s
module docstring, both say so explicitly). Concretely: at order `0` this theorem is strictly weaker
than `Limit.barrier_regProfileRhsZero`, and the graded global headline is at order `0` strictly
weaker than `Limit.exists_global_regProfileRhsZeroSolution_unconditional`. Neither order-`0`
statement is superseded or replaced by this one.

## What is **not** hypothesized: conjugate symmetry of `w`

As at order `0`, and for the same reason. Item 17 (`Limit.barrierHi_zeroth`) obtains it at `β = 0`
from `Limit.conjSymmetric_of_duhamel`, propagated from the datum, and no higher order needs it —
blueprint §10.1(c): the exact `L²` cancellation the two-norm argument runs on is confined to
`n = 0`, because above order `0` the equation is *linear* in the unknown, the field factor reading
the family only through its zeroth moment.

## Interval and regime

Every horizon `σ ≥ 0`, on the closed two-sided window `[−σ, σ]` about the base time `0`; every `d`,
every `0 < ε`, every `q₀` with `(d : ℝ) < q₀` (`MATH-P20-barrier-q0-threshold`), every `W` with
`C_W > 0`, `γ ≥ 1` and `Ŵ` conjugate-symmetric, every conjugate-symmetric equilibrium and datum
carrying a `Limit.MomentData`. Every constant is at the **absolute** horizon `σ`. Every multi-index
`β`, with **no truncation**.

## Source

`IntakeTex/P00_regularized_profile_vp_gwp_pedantic.tex`, `prop:P00-continuation` /
`eq:P00-continuation`, in the graded form: the continuation criterion at every velocity-moment
order rather than only at `β = 0`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ComplexConjugate ContDiff

noncomputable section

variable {d : ℕ}

/-! ## Item 22 — the graded barrier headline -/

/-- **Blueprint item 22 / `prop:P00-continuation`, graded: the a-priori barrier for
`eq:reg-profile` at every velocity-moment order, quantified over the horizon and over the
solution.**

Every graded Duhamel solution from `0` with datum `f^in` that has smooth velocity fibres, an
interval-integrable graded right-hand side, and **lies in the graded envelope space on the window**
obeys

    EnvBound q₀ ( Limit.barrierHi d hε q₀ C_W γ N_in S_{f⁰} S_in σ (∑ i, β i) ) (momentOf w t β)

at every `t ∈ [−σ, σ]` and every multi-index `β`, with a constant built from the parameters and the
datum alone — its equilibrium budget `S_{f⁰}`, its own budget `S_in`, and its `L²` size `N_in` —
and **not** from the solution's own a-priori sequence, which is existentially quantified and occurs
nowhere in the conclusion. That last point is what makes this an a-priori estimate rather than a
restatement of its own hypothesis: any graded solution in the envelope space, however large its own
constants, is bounded by the same barrier.

⚠ **This theorem fills the `hbarrierHi` slot of all four consumers**, character for character,
after the clamp `Limit.barrierGradeHi_of_nonneg` supplies the globally-monotone grading
`B : ℝ → ℕ → ℝ` those headlines ask for — the graded twin of what
`Limit.barrierGrade` does at order `0`. The four compositions are
`Limit/Existence/Barrier/UnconditionalHi.lean`.

⚠ **The degenerate horizon `σ = 0` is a genuine instance, not a special case.** Item 21 landed at
`0 ≤ σ`; see the module docstring for why the blueprint's separately-scheduled `σ = 0` branch is
not needed and is not present.

⚠ **At order `0` the constant is `max 1 (Limit.barrierConst … σ …)`.** This only enlarges the
constant, but it does weaken the conclusion at that one order relative to
`Limit.barrier_regProfileRhsZero`, and it is forced by
`Limit.rhsMomentEnvConst_le_of_order`'s `hone : 1 ≤ Sh 0` (`DEC-P20-graded-order0-clamp`; module
docstring, and `Barrier/GradedBudget.lean`'s).

Interval and regime: as the module docstring — `0 ≤ σ`, the closed window `[−σ, σ]`, every `d`,
every `0 < ε`, every `q₀` with `(d : ℝ) < q₀`, every `W` with `C_W > 0`, `γ ≥ 1` and `Ŵ`
conjugate-symmetric, every `β` with no truncation.

Faithfulness: **weaker, in five disclosed ways, four of them inherited from item 21 and from the
order-`0` barrier it spends once.** (1) The constant is horizon-graded, which is faithful to
`eq:P00-continuation` and is GATE P20-A branch (A-i)'s departure from the landed hypothesis shape
(`DEC-P20-barrier-horizon-uniform`). (2) The estimate is two-sided in time where the source states
`[0, T]`. (3) It carries `Limit.barrierHi_zeroth`'s conjugate-symmetry hypotheses on `Ŵ`, on the
equilibrium and on the datum (`MATH-P08-Wreal`), and the datum's `L²` size `N_in`, which
`ass:P00-potential` as landed does not supply — the *solution's* own conjugate symmetry is proved,
not assumed. (4) It needs `q₀ > d` (`MATH-P20-barrier-q0-threshold`) and the a-priori graded
envelope on the window (`DEC-P20-barrier-local-boundedness-graded`), which the source obtains from
its standing `f_ε ∈ C([0,T]; X_*)`. (5) — the one that is new at this grading — its order-`0` value
is `max 1` of the order-`0` barrier's, an artefact of `Limit.barrierHiConst`'s clamp
(`DEC-P20-graded-order0-clamp`). -/
theorem barrier_regProfileHi {ε q0 C_W gamma Nin : ℝ} {Sf0 Sin : ℕ → ℝ} (hε : 0 < ε)
    (hd : (d : ℝ) < q0) (hCW : 0 < C_W) (hgam : 1 ≤ gamma) (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (hWconj : ∀ l : LatticeVec d, W (-l) = conj (W l))
    {f0 f_in : (Fin d → ℕ) → MixedCoeffField d d} (D : MomentData d q0 Sf0 Sin f0 f_in)
    (hf0conj : conjRefl (f0 0) = f0 0) (hinconj : conjRefl (f_in 0) = f_in 0)
    (hNin : mixedL2Norm (f_in 0) ≤ Nin) :
    ∀ (σ : ℝ) (w : ℝ → MixedCoeffField d d), 0 ≤ σ →
      (∀ t ∈ Set.Icc (-σ) σ, ∀ k : LatticeVec d,
        ContDiff ℝ ∞ (fun ζ : X d => w t k (xToEuclidean ζ))) →
      (∀ t ∈ Set.Icc (-σ) σ, ∀ β : Fin d → ℕ, ∀ (k : LatticeVec d)
          (η : EuclideanSpace ℝ (Fin d)),
        IntervalIntegrable
          (fun s => regProfileRhs ε W f0 s (momentOf w s) β k η) volume 0 t) →
      (∃ S : ℕ → ℝ, ∀ t ∈ Set.Icc (-σ) σ, ∀ β : Fin d → ℕ,
        EnvBound q0 (S (∑ i, β i)) (momentOf w t β)) →
      (∀ t ∈ Set.Icc (-σ) σ, ∀ β : Fin d → ℕ, ∀ (k : LatticeVec d)
          (η : EuclideanSpace ℝ (Fin d)),
        momentOf w t β k η
          = f_in β k η + ∫ s in (0 : ℝ)..t, regProfileRhs ε W f0 s (momentOf w s) β k η) →
      ∀ t ∈ Set.Icc (-σ) σ, ∀ β : Fin d → ℕ,
        EnvBound q0 (barrierHi d hε q0 C_W gamma Nin Sf0 Sin σ (∑ i, β i))
          (momentOf w t β) := by
  intro σ w hσ hsm hint henv hduh
  exact envBound_momentOf_le_of_duhamel hε hd hσ hCW hgam W hW hWconj D hf0conj hinconj hNin
    hsm hint henv hduh

end

end Limit

end LandauDamping
