import LandauDamping.Limit.Existence.Barrier.UnconditionalHi
import LandauDamping.Limit.GlobalData.ConjSym
import LandauDamping.Limit.Profile.Solution

/-!
# P22 Layer A — a genuine `Limit.RegProfileSolution` at the unconditionally constructed field

`Limit.RegProfileSolution` (`Limit/Profile/Solution.lean`) is the solution concept every P10/P11/P13
consumer of `eq:reg-profile` is stated against — `Limit.volterra_flat_of_solution`
(`Limit/Profile/Volterra.lean`) takes one, and so does everything downstream of it. Until this
module **nothing in the tree constructed one**, so every such consumer was conditional on an object
that had no exhibited inhabitant beyond the degenerate witnesses of `Limit/AdmissibleWitness.lean`.

This module builds one from the P20/P20b graded existence chain, and then hands back, at that same
solution, the clauses the `GlobalData13`/`GlobalDataEner` assembly needs:

    Limit.exists_globalData13_solution_fields_glued_of_barrierHi_gev_unconditional
      ── A1's graded-equation conjunct ──▶
    Limit.regProfileSolution_of_glue
      ───────────────────────────────────▶
    Limit.exists_regProfileSolution_globalData13_unconditional

## The two declarations

* `regProfileSolution_of_glue` (item A2) is the **bundle match**: it takes the glued field's smooth
  velocity fibres and the graded equation, and produces a `Limit.RegProfileSolution` whose moment
  family is `Limit.momentOf (Limit.glue c)` on the nose. Nothing in it is existential except its own
  conclusion, so it is the reusable half.
* `exists_regProfileSolution_globalData13_unconditional` (item A3) is the deliverable: the same
  construction run off the barrier-free graded headline, with the datum pinning, the bi-graded
  a-priori envelope, the smooth fibres, the three `GlobalData13` clauses and the pointwise Gevrey
  envelope all restated at the constructed solution's own moment family.

## `RegProfileSolution`'s seven fields, and where each comes from

Checked field by field against the live structure rather than against a plan
(`run_acceleration.md` §8.1): a hypothesis bundle is a claim about someone else's signature and it
rots the same way a citation does.

* `a` — `Limit.momentOf (Limit.glue c)`, **pinned**, not a binder.
* `f0` — `f0`, pinned.
* `hf0vel` — `Limit.MomentData.hf0vel` (`ass:P07-f0`).
* `hf0hom` — a bare hypothesis here; `Limit.EquilibriumClass.hf0hom` supplies it.
* `hvel` — `Limit.isVelocityMomentFamily_momentOf`, which is **unconditional**, truncated to
  `multiIndexLeDeg d ⌊P.m⌋` by `Limit.isVelocityMomentFamilyOn_of_full`.
* `hmeas` — `Limit.aestronglyMeasurable_momentOf` at
  `(Limit.continuous_of_contDiff_chart _).measurable`. Neither smoothness nor `L²` membership
  enters: `fderiv` is measurable for every function.
* `heqn` — the **graded** equation conjunct of P22 item A1, restricted to `t ≥ 0` and to
  `multiIndexLeDeg d ⌊P.m⌋`, through `Limit.regProfileRhs_apply`.

**The field list matched the plan.** The one place the plan was heavier than the mathematics is
`hf0hom`: `Limit.EquilibriumClass` was named as its carrier, and taking the whole class would have
imported `ass:P10a-analytic`, `eq:P10a-star` and eight further fields into a statement that reads
exactly one of them. The bare homogeneity hypothesis is taken instead, which makes both theorems
strictly stronger and costs any holder of an `EquilibriumClass` a single projection.

## What is NOT claimed here

* **Nothing about `ε`.** `Limit.RegProfileSolution P ε W` is indexed by `ε` and the constructed
  solution solves the *regularized* equation at that `ε`; no `ε → 0` statement is made or implied.
* **No nondegeneracy.** `run_acceleration.md` §7's standing rule — an inhabitation claim ships with
  a nondegeneracy theorem — is met here not by a new conjunct but by the conclusion's own second and
  third clauses: the solution takes the datum `f_in` at `t = 0` at **every** order, so the all-zero
  witness satisfies this theorem only at the all-zero datum, and the datum is a binder of the
  theorem rather than a choice of its proof.
* **The Gevrey constant is `tau`-graded.** The last clause's constant is
  `Limit.gevFamilyConst … tau …` read at the covering horizon's slice of `Limit.barrierHi`, which is
  what the landed `Limit.gevBound_momentOf_glue_graded` proves; it is not uniform in `tau`, and the
  three `GlobalData13` consumers do not need it to be (each binds its constant implicitly and is
  invoked at one fixed `tau`).

## Interval and regime

All of `ℝ` for the solution field, the datum pinning, the bi-graded envelope and the smooth fibres;
`Set.Ici (0 : ℝ)` for the three `GlobalData13` clauses and for the Gevrey envelope, and for
`RegProfileSolution.heqn` itself, whose equation is asserted at `t ≥ 0` on the truncated range
`multiIndexLeDeg d ⌊P.m⌋` (`GATE P20-B` branch (B-γ), `DEC-P20-moment-construction`). Every `d`,
every `0 < ε`, every `q₀` with `(d : ℝ) < q₀`, every `W` with `C_W > 0`, `γ ≥ 1` and `Ŵ`
conjugate-symmetric, every conjugate-symmetric equilibrium and datum admitted by
`Limit.MomentData d q0 Sf0 Sin f0 f_in` and `Limit.GevData d P Gf0 Gin f0 f_in`.

## Source

`IntakeTex/P15_epsilon_limit_and_scattering_pedantic.tex`, `eq:reg-profile` / `def:P15-eqn`, for the
solution concept; `IntakeTex/P00_regularized_profile_vp_gwp_pedantic.tex`, `prop:P00-continuation`,
for the global existence and the a-priori bound the construction runs on;
`IntakeTex/P13_density_bootstrap_improvement_pedantic.tex`, hypotheses H34/H35/H36 of `thm:P13-main`
as transcribed in `LandauDamping/Gevrey/GlobalClosure/Data.lean`, for the three clauses.
-/

namespace LandauDamping

namespace Limit

open CoordSobolev CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ComplexConjugate ContDiff ENNReal

noncomputable section

variable {d : ℕ}

/-! ## Item A2 — the bundle match -/

/-- **P22 item A2 — a `Limit.RegProfileSolution` at the glued global field.**

All seven fields, at `a := Limit.momentOf (Limit.glue c)` and `f0 := f0`:

* `hvel` is free — `Limit.isVelocityMomentFamily_momentOf` is unconditional (the naming equation is
  two readings of the same application of the *total* operator
  `CoordSobolev.iteratedCoordDerivX`, so no smoothness enters), and
  `Limit.isVelocityMomentFamilyOn_of_full` truncates it to `multiIndexLeDeg d ⌊P.m⌋`;
* `hmeas` is `Limit.aestronglyMeasurable_momentOf` fed by fibrewise measurability, which `hsm`
  supplies through `Limit.continuous_of_contDiff_chart`. **Neither smoothness nor `L²` membership
  reaches `hmeas`**: `fderiv` is measurable for every function, differentiable or not, which is the
  observation `Limit.aestronglyMeasurable_momentOf_picardLimitZero` records with the words *"so
  `hmeas` is not an obstruction after all"*;
* `heqn` is `heqn` above, forgotten at `t < 0` and outside the truncated multi-index range. The two
  right-hand sides are the same term — `Limit.regProfileRhs` is *defined* as
  `RegProfileSolution.heqn`'s derivative slot, and `Limit.regProfileRhs_apply` is `rfl`.

The conclusion pins both objects rather than merely asserting existence, so a caller can restate
any clause it already knows about `Limit.momentOf (Limit.glue c)` at `S.a` by rewriting. That is
what makes item A3 a composition rather than a re-derivation.

⚠ **`hf0hom` is taken bare, not as a `Limit.EquilibriumClass`.** It is the only field of that class
this construction reads, and `Limit.EquilibriumClass.hf0hom` supplies it in one projection. See the
module docstring.

Interval and regime: `hsm` and `heqn` are asked on all of `ℝ` and at every multi-index; what the
structure records is the equation at `t ≥ 0` on `multiIndexLeDeg d ⌊P.m⌋`, which is
`Limit.RegProfileSolution`'s own disclosed truncation (`GATE P20-B` branch (B-γ)) and not a
narrowing introduced here.

Faithfulness: exact — `Limit.RegProfileSolution`'s seven fields, no field weakened and no field
replaced by a binder. -/
theorem regProfileSolution_of_glue (P : LDParameters d) {ε : ℝ} {W : LatticeVec d → ℂ}
    {f0 : (Fin d → ℕ) → MixedCoeffField d d} {c : ℕ → ℝ → MixedCoeffField d d}
    (hf0vel : IsVelocityMomentFamily f0)
    (hf0hom : ∀ (α : Fin d → ℕ) (k : LatticeVec d), k ≠ 0 →
      ∀ η : EuclideanSpace ℝ (Fin d), f0 α k η = 0)
    (hsm : ∀ (t : ℝ) (k : LatticeVec d),
      ContDiff ℝ ∞ (fun ζ : X d => glue c t k (xToEuclidean ζ)))
    (heqn : ∀ (t : ℝ) (β : Fin d → ℕ) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      HasDerivAt (fun s => momentOf (glue c) s β k η)
        (regProfileRhs ε W f0 t (momentOf (glue c) t) β k η) t) :
    ∃ S : RegProfileSolution P ε W, S.a = momentOf (glue c) ∧ S.f0 = f0 := by
  refine ⟨{ a := momentOf (glue c)
            f0 := f0
            hf0vel := hf0vel
            hf0hom := hf0hom
            hvel := fun t =>
              isVelocityMomentFamilyOn_of_full (multiIndexLeDeg d (Nat.floor P.m))
                (isVelocityMomentFamily_momentOf (glue c) t)
            hmeas := fun t α =>
              aestronglyMeasurable_momentOf (glue c) t
                (fun k => (continuous_of_contDiff_chart (hsm t k)).measurable) α
            heqn := fun t _ht α _hα k η => ?_ }, rfl, rfl⟩
  simpa only [regProfileRhs_apply] using heqn t α k η

/-! ## Item A3 — the deliverable -/

/-- **P22 item A3 — a `Limit.RegProfileSolution` exists at every admissible datum, with NO barrier
and NO Gevrey hypothesis on the solution, and it carries the `GlobalData13` clauses.**

The composition of item A2 with
`Limit.exists_globalData13_solution_fields_glued_of_barrierHi_gev_unconditional`. Its surviving
hypotheses are the standing data bundles `Limit.MomentData` and `Limit.GevData` — statements about
`f⁰` and `f^in` alone, never about the constructed solution — plus the equilibrium's spatial
homogeneity and the five order-`0`-inherited hypotheses of `Limit.barrier_regProfileHi`
(`(d : ℝ) < q₀`, the three conjugate symmetries, the datum's `L²` size). **Nothing about the barrier
and nothing about the constructed solution is assumed.**

Twelve conclusions, at one and the same `S`:

1. `S.f0 = f0` — the solution's equilibrium is the given one, not some other;
2. `∀ β, S.a 0 β = f_in β` — the datum at `t = 0` at **every** velocity-moment order;
3. the bi-graded a-priori envelope of `eq:P00-continuation`,
   `EnvBound q₀ (barrierHi … ⌈|t|⌉ (∑ i, β i)) (S.a t β)`, at every real `t` and every `β`;
4. smooth velocity fibres of the order-`0` field, at every time;
5.–7. the three `GlobalData13` clauses `S3RegX` / `Integrable` / `weightedCoeffSq ≠ ⊤` on
   `Set.Ici (0 : ℝ)`, at the weight `sobolevGevreyWeight (P.sigma + 1) (lam P tau) P.s`;
8. the pointwise Gevrey envelope at radius `Limit.gevUpgradeRadius P tau`, which Layers C and D
   consume;
9. `∀ t, IsVelocityMomentFamily (S.a t)` — the **full** (untruncated) velocity-moment naming, which
   `GlobalData13.hvel` and `Limit.traceRreg_le_enerFun` both read (P23 blueprint item G3);
10. the **radius-free** graded Gevrey envelope: clause 8 at *every* `lam'` with
   `0 ≤ lam' < P.lam1`, not only at `Limit.gevUpgradeRadius P tau` (P23 blueprint item G1);
11. the order-`0` equation `eq:reg-profile` at **every real `t`**, not only at `t ≥ 0` (P23
   blueprint item H1);
12. **conjugate symmetry of the order-`0` field**, `S.a t 0 (−k, −η) = conj (S.a t 0 (k, η))`, at
   every real `t`.

⚠ **Clause 12 is `Limit.global_bound_of_classes`' `hcconj` licence, PROVED rather than assumed, and
this is what it costs.** It costs nothing: `Limit.conjSymmetric_of_duhamel` propagates conjugate
symmetry from the datum to a Duhamel solution on one window — the reflected field solves the same
Duhamel problem from the same datum, by the equivariance `Limit.regProfileRhsZero_conjRefl`, and
`Limit.duhamel_unique_long` identifies the two — and the horizon family's own interval
integrability and Duhamel identity, which this proof already binds and used to discard, are its
only new inputs. `Limit.conjSymmetric_glue_of_horizonFamily` is the one-line bridge.
⚠ **This is not a discharge of `MATH-P08-conjsym-open`.** That entry is about the *equivalence*
"real a.e. ⟺ conjugate-symmetric transform", whose backward direction needs a Mathlib conjugation
law for `Lp.fourierTransform`. What clause 12 gives is bare conjugate symmetry of **one constructed
object**, by ODE uniqueness; nothing beneath it mentions a Fourier conjugation law. The general
entry stands. See `MATH-R8-epsilonlimitsetup-uniform-regclass`, correction (4′).

⚠ **Why clause 11 is not redundant given `RegProfileSolution.heqn`, and why it had to be added.**
`Limit.RegProfileSolution.heqn` records the equation only for `0 ≤ t`, and **no** other field of
that structure constrains `S.a t` at `t < 0` — not `hvel` (an algebraic identity, true of the zero
family), not `hmeas`, not `hf0hom`. So from the bundle alone the map `t ↦ S.a t 0 k η` is not even
continuous on `t < 0`, and *joint* continuity in `(t, η)` — which
`Limit.volterra_integrability_of_solution` takes as its global `hcont`, because the landed
`hbgξ`/`hnlξ` clauses quantify over every real time — is not derivable. Clause 11 is what
`Limit.continuous_solution_in_time` (`Limit/GlobalData/TimeReg.lean`) consumes as `heqnR`.
It is **free** here, by exactly the mechanism of clause 9: `Limit.regProfileSolution_of_glue`'s own
`heqn` argument is already global in `t`, this proof already binds it (`gheqn`) and used to discard
everything above `t ≥ 0`. Nothing about the construction changed; a term that was being thrown away
is now returned. See `DEC-P23-regprofilesolution-heqn-one-sided`.

⚠ **Why clause 10 is not redundant given clause 8.** `Limit.gevUpgradeRadius P tau` moves with
`tau`, so clause 8 is an envelope at a *different* radius at every time and no single `GevBound`
covers a window of times. Clause 10 lets a caller fix one radius — `gevUpgradeRadius P (max T 0)`
— and read the envelope at that radius at every `t ∈ [0, T]`; that is exactly what
`Limit.gevWindow_of_solution` (`Limit/GlobalData/GevWindow.lean`) does. Neither clause implies the
other formally, and clause 10 is a strengthening: no hypothesis moves.

⚠ **What this does and does not close.** It closes the "nothing constructs a
`Limit.RegProfileSolution`" half of the roadmap's `volterra_flat_of_solution` row — the object now
exists at every admissible datum. It closes none of that theorem's nine integrability hypotheses,
which are P22 Layer E's, and it says nothing about the density Volterra equation.

⚠ **Clause 3's constant is horizon-graded and clause 8's is `tau`-graded**, both inherited verbatim.
The first is GATE P20-A branch (A-i) and is *faithful* to `eq:P00-continuation`, whose constant
grows with the horizon; the second is what `Limit.gevBound_momentOf_glue_graded` proves and what the
three `GlobalData13` consumers spend.

Interval and regime: as the module docstring — all of `ℝ` for clauses 2–4, `Set.Ici (0 : ℝ)` for
clauses 5–8 and for `RegProfileSolution.heqn`; the truncated range `multiIndexLeDeg d ⌊P.m⌋`.

Faithfulness: weaker: inherits `Limit.barrier_regProfileHi`'s five disclosed departures verbatim
(the pointwise-envelope carrier `Limit.EnvBound` in place of `X_*` with a horizon-graded constant,
the two-sided window where the source states `[0, T]`, `MATH-P08-Wreal`'s three conjugate symmetries
plus the datum's `L²` size, `(d : ℝ) < q₀`, and the order-`0` `max 1` clamp) together with
`Limit.GevData`'s mode-uniform datum half, whose mode-by-mode form is all
`Limit.InitialClass.hbddin` supplies. -/
theorem exists_regProfileSolution_globalData13_unconditional (P : LDParameters d)
    {ε q0 C_W gamma Nin Gf0 Gin : ℝ} {Sf0 Sin : ℕ → ℝ}
    (hε : 0 < ε) (hd : (d : ℝ) < q0) (hCW : 0 < C_W) (hgam : 1 ≤ gamma)
    (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (hWconj : ∀ l : LatticeVec d, W (-l) = conj (W l))
    {f0 f_in : (Fin d → ℕ) → MixedCoeffField d d} (D : MomentData d q0 Sf0 Sin f0 f_in)
    (GD : GevData d P Gf0 Gin f0 f_in)
    (hf0hom : ∀ (α : Fin d → ℕ) (k : LatticeVec d), k ≠ 0 →
      ∀ η : EuclideanSpace ℝ (Fin d), f0 α k η = 0)
    (hf0conj : conjRefl (f0 0) = f0 0) (hinconj : conjRefl (f_in 0) = f_in 0)
    (hNin : mixedL2Norm (f_in 0) ≤ Nin) :
    ∃ S : RegProfileSolution P ε W,
      S.f0 = f0
        ∧ (∀ β : Fin d → ℕ, S.a 0 β = f_in β)
        ∧ (∀ (t : ℝ) (β : Fin d → ℕ),
            EnvBound q0 (barrierHi d hε q0 C_W gamma Nin Sf0 Sin (glueIndex t : ℝ) (∑ i, β i))
              (S.a t β))
        ∧ (∀ (t : ℝ) (k : LatticeVec d),
            ContDiff ℝ ∞ (fun ζ : X d => S.a t 0 k (xToEuclidean ζ)))
        ∧ (∀ tau ∈ Set.Ici (0 : ℝ), ∀ k : LatticeVec d,
            S3RegX (Nat.floor P.m) (fun ζ : X d =>
              ((sobolevGevreyWeight (P.sigma + 1) (lam P tau) P.s k (xToEuclidean ζ) : ℝ) : ℂ)
                * S.a tau 0 k (xToEuclidean ζ)))
        ∧ (∀ tau ∈ Set.Ici (0 : ℝ), ∀ k : LatticeVec d,
            ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
              Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
                (sobolevGevreyWeight (P.sigma + 1) (lam P tau) P.s k ξ
                  * ‖S.a tau α k ξ‖) ^ 2) volume)
        ∧ (∀ tau ∈ Set.Ici (0 : ℝ), ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
            weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P tau) P.s)
              (mixedCoeffUncurry (S.a tau α)) ≠ ⊤)
        ∧ (∀ tau ∈ Set.Ici (0 : ℝ), ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
            GevBound (gevUpgradeRadius P tau) P.s
              (gevFamilyConst d hε P (gevUpgradeRadius P tau) ((glueIndex tau : ℕ) : ℝ) C_W
                (barrierHi d hε q0 C_W gamma Nin Sf0 Sin ((glueIndex tau : ℕ) : ℝ) 0) Gf0 Gin tau
                (barrierHi d hε q0 C_W gamma Nin Sf0 Sin ((glueIndex tau : ℕ) : ℝ)))
              (S.a tau α))
        ∧ (∀ t : ℝ, IsVelocityMomentFamily (S.a t))
        ∧ (∀ lam' : ℝ, 0 ≤ lam' → lam' < P.lam1 → ∀ tau ∈ Set.Ici (0 : ℝ),
            ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
              GevBound lam' P.s
                (gevFamilyConst d hε P lam' ((glueIndex tau : ℕ) : ℝ) C_W
                  (barrierHi d hε q0 C_W gamma Nin Sf0 Sin ((glueIndex tau : ℕ) : ℝ) 0) Gf0 Gin tau
                  (barrierHi d hε q0 C_W gamma Nin Sf0 Sin ((glueIndex tau : ℕ) : ℝ)))
                (S.a tau α))
        ∧ (∀ (t : ℝ) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
            HasDerivAt (fun s => S.a s 0 k η)
              (regProfileRhs ε W S.f0 t (S.a t) 0 k η) t)
        ∧ (∀ (t : ℝ) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
            S.a t 0 (-k) (-η) = conj (S.a t 0 k η))
        ∧ (∀ (t : ℝ) (alpha : Fin d → ℕ) (k : LatticeVec d)
            (eta : EuclideanSpace ℝ (Fin d)),
            HasDerivAt (fun s => S.a s alpha k eta)
              (regProfileRhs ε W S.f0 t (S.a t) alpha k eta) t) := by
  obtain ⟨c, hfzero, hfenv, hfsm, hfint, hfduh, _hfeqn, hglue⟩ :=
    exists_globalData13_solution_fields_glued_of_barrierHi_gev_unconditional hε hd hCW hgam W hW
      hWconj D hf0conj hinconj hNin
  obtain ⟨⟨_g0, _genv, _gcont, _geqn, gheqn⟩, gA, gB, gC, ggev, gat⟩ := hglue P Gf0 Gin GD
  -- every time is covered by its own horizon index
  have hmem : ∀ t : ℝ, t ∈ Set.Icc (-(glueIndex t : ℝ)) (glueIndex t : ℝ) :=
    fun t => abs_le.mp (abs_le_glueIndex t)
  -- the graded smoothness, transported to the glued field at each time
  have hsm : ∀ (t : ℝ) (k : LatticeVec d),
      ContDiff ℝ ∞ (fun ζ : X d => glue c t k (xToEuclidean ζ)) := by
    intro t k
    simpa only [glue_apply] using hfsm (glueIndex t) t (hmem t) k
  obtain ⟨S, hSa, hSf0⟩ := regProfileSolution_of_glue P D.hf0vel hf0hom hsm gheqn
  refine ⟨S, hSf0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the datum at every order: `Limit.momentOf_glue` is definitional, so no coherence is needed
    rw [hSa]
    intro β
    rw [momentOf_glue]
    exact hfzero (glueIndex 0) β
  · -- the bi-graded envelope, likewise read at the covering horizon's member
    rw [hSa]
    intro t β
    rw [momentOf_glue]
    exact hfenv (glueIndex t) t (hmem t) β
  · rw [hSa]
    intro t k
    simpa only [momentOf_zero] using hsm t k
  · rw [hSa]; exact gA
  · rw [hSa]; exact gB
  · rw [hSa]; exact gC
  · rw [hSa]; exact ggev
  · -- the FULL velocity-moment family, at every time: `Limit.RegProfileSolution.hvel` is the
    -- TRUNCATED `On` form, and `GlobalData13.hvel` and `Limit.traceRreg_le_enerFun` both want this
    -- one. It is free from the equation `S.a = momentOf (glue c)` that this proof already binds
    -- and used to discard (P23 blueprint item G3).
    rw [hSa]
    exact fun t => isVelocityMomentFamily_momentOf (glue c) t
  · -- the RADIUS-FREE graded envelope (P23 blueprint item G1): the same estimate at every
    -- admissible `lam'`, which is what lets a caller pick one radius for a whole time window.
    rw [hSa]
    exact gat
  · -- the order-`0` equation at EVERY real time, not only at `t ≥ 0` (P23 blueprint item H1).
    -- `Limit.RegProfileSolution.heqn` records the equation only on `Set.Ici 0`, and no hypothesis
    -- of that structure constrains `S.a t` at `t < 0` at all — so joint continuity in `(t, η)` is
    -- **not** derivable from the bundle, and `Limit.continuous_solution_in_time` takes this clause
    -- as its `heqnR` hypothesis. It is free here for the same reason clause 9 is: `gheqn` is the
    -- glued field's equation at every real `t`, which this proof already binds and used to discard
    -- (it is `Limit.regProfileSolution_of_glue`'s own argument, before that theorem forgets it).
    rw [hSa, hSf0]
    exact fun t k η => gheqn t 0 k η
  · -- CONJUGATE SYMMETRY of the order-`0` field at EVERY real time (P08 correction (4′) of
    -- `MATH-R8-epsilonlimitsetup-uniform-regclass`). It is free here for exactly the reason
    -- clauses 9 and 11 are free: the horizon family's own interval integrability and Duhamel
    -- identity, `hfint`/`hfduh`, are already bound by this proof and used to be discarded. The
    -- reflected field solves the same Duhamel problem from the same datum
    -- (`Limit.regProfileRhsZero_conjRefl`), and `Limit.duhamel_unique_long` identifies the two —
    -- an ODE-uniqueness argument, with no Fourier conjugation law anywhere beneath it.
    have hq0 : (0 : ℝ) ≤ q0 := le_trans (Nat.cast_nonneg d) hd.le
    have hrhs : ∀ (n : ℕ) (s : ℝ),
        regProfileRhs ε W f0 s (momentOf (c n) s) 0 = regProfileRhsZero ε W f0 s (c n s) := by
      intro n s
      rw [regProfileRhs_zero_eq, momentOf_zero]
    have hconj := conjSymmetric_glue_of_horizonFamily
      (B := fun n : ℕ => barrierHi d hε q0 C_W gamma Nin Sf0 Sin (n : ℝ) 0)
      (c_in := f_in 0)
      hε hq0 (D.sf0_nonneg 0) hCW hgam W hW hWconj D.hf0envZero D.hf0cont hf0conj hinconj
      (fun n t ht k => continuous_of_contDiff_chart (hfsm n t ht k))
      (fun n t ht k η => by simpa only [hrhs] using hfint n t ht 0 k η)
      (fun n t ht k η => by
        have h := hfduh n t ht 0 k η
        rw [momentOf_zero] at h
        simpa only [hrhs] using h)
      (fun n t ht => by
        have h := hfenv n t ht 0
        rwa [MomentData.sum_zero_multiIndex d, momentOf_zero] at h)
    rw [hSa]
    intro t k η
    rw [momentOf_zero]
    exact hconj t k η
  · rw [hSa, hSf0]
    exact gheqn

end

end Limit

end LandauDamping
