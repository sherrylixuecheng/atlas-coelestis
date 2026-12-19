import LandauDamping.Limit.Profile.FiniteUnreg

/-!
# R9 item (b2) — `eq:unreg-profile` on a horizon, at the retained moments

`Limit.UnregProfileSolution` asserts its naming identities `hvel` at **every** real time and at
**every** multi-index, and its equation `heqn` at every `0 ≤ t` and every multi-index. The `ε`
limit supplies neither shape:

* the naming identity holds on the closed horizon `Set.Icc 0 T` and on the retained range
  `multiIndexLeDeg d ⌊P.m⌋` (`EpsilonLimitSetup.isVelocityMomentFamilyOn_limitMomentRep`);
* the equation holds on the **open** horizon `Set.Ioo 0 T` — the two endpoints are
  `MATH-P15E-pointwise-equation-endpoints` — and on the retained range
  (`EpsilonLimitEquationSetup.hasDerivAt_limitMomentRep_on`).

So the mismatch is in **two** variables, the moment index and the time, and only the first of them
was ever addressed (`Limit.FiniteMomentUnregProfileSolution`, which truncates the moment index and
leaves the time quantifiers alone). `Limit.UnregProfileSolutionOn` truncates both.

## Why a new structure and not an edit

Exactly `GATE P20-A` branch (A-i)'s reason for `Limit.RegProfileSolutionOn`
(`Limit/Existence/SolutionOn.lean`), which this module mirrors field for field: a horizon-indexed
sibling delivers the local concept *in addition to*, not instead of, the global one, so **no landed
statement is edited**. The two restriction maps below are the only relation between the concepts,
and both go global → local.

## What is *not* here, and why

No `UnregClassOn` and no `unreg_uniquenessOn`. `Limit.UnregClass`'s fields are statements about
`U.a` and `U.f0` alone — it never projects `hvel` or `heqn` — so re-indexing it onto this structure
is a signature change with no mathematical content, and it is not on the critical path: the
uniqueness theorem it feeds carries `Limit.UnregDiffLicense` and `henergy` as hypotheses, which are
pair-level and unavailable at the `ε` limit (`MATH-P15a-uniqueness-assembly` residuals (a) and (b),
item (b3) of `MATH-R9-limit-class-membership`). Recorded there rather than done here.

## Interval and regime

`hvel` on the closed horizon `[0, T]`, `heqn` on the open horizon `(0, T)`, both at
`|α| ≤ ⌊P.m⌋`; `hmeas` on `[0, T]` and at `|α| ≤ ⌊P.m⌋`; `a` and `f0` total, as in the global
concept. Every `d`, every kernel symbol `W`, every `T`. Nothing here is an inequality.

## Source

`IntakeTex/P15_epsilon_limit_and_scattering_pedantic.tex`: `eq:unreg-profile` (`:932`), restricted
in time and in the moment index. Register entry `MATH-R9-limit-class-membership` item (b2).
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ContDiff

noncomputable section

variable {d : ℕ}

/-! ## The horizon-indexed solution concept -/

/-- **`eq:unreg-profile` on `[0, T]`, at the retained moments.**

`Limit.UnregProfileSolution` with `hvel` restricted to `Set.Icc 0 T` and to
`multiIndexLeDeg d ⌊P.m⌋`, `hmeas` restricted to both, and `heqn` restricted to the **open**
`Set.Ioo 0 T` and to the same range. Introduced as a separate bundle precisely so that no landed
statement is edited; the restriction maps `Limit.UnregProfileSolution.restrictOn` and
`Limit.FiniteMomentUnregProfileSolution.restrictOn` are the only relation between the concepts, and
both go global → local.

The open interval on `heqn` is not fastidiousness: it is the exact shape the `ε` limit supplies
(`MATH-P15E-pointwise-equation-endpoints`), and `Limit.unreg_cauchy_stability`'s `henergy` slot
quantifies over the **closed** `[0, T]`, so the gap is exactly the two endpoints and it is visible
here rather than hidden in a hypothesis.

Faithfulness: weaker: a horizon- and moment-range-restricted form of the landed solution concept
`Limit.UnregProfileSolution` — `hvel` and `hmeas` on `Set.Icc 0 T`, `heqn` on the open
`Set.Ioo 0 T`, and all three at `|α| ≤ ⌊P.m⌋` instead of at every time and every multi-index —
introduced as a separate structure so that no landed statement is edited. -/
structure UnregProfileSolutionOn (P : LDParameters d) (W : LatticeVec d → ℂ) (T : ℝ) where
  /-- The velocity-moment family: `a t α` is the mixed Fourier coefficient field of `v^α f(t)`. -/
  a : ℝ → (Fin d → ℕ) → MixedCoeffField d d
  /-- The equilibrium's velocity-moment family, `f̂⁰_α`. -/
  f0 : (Fin d → ℕ) → MixedCoeffField d d
  /-- `ass:P07-f0`: `f̂⁰_α` names the velocity moments of `f̂⁰`, at every multi-index. The
  equilibrium is a *datum*, not a limit, so it is not truncated. -/
  hf0vel : IsVelocityMomentFamily f0
  /-- `f⁰` is spatially homogeneous, hence supported on the zero mode. -/
  hf0hom : ∀ (α : Fin d → ℕ) (k : LatticeVec d), k ≠ 0 →
    ∀ η : EuclideanSpace ℝ (Fin d), f0 α k η = 0
  /-- The naming predicate on the **closed** horizon, at the retained moments. -/
  hvel : ∀ t ∈ Set.Icc (0 : ℝ) T,
    IsVelocityMomentFamilyOn (multiIndexLeDeg d (Nat.floor P.m)) (a t)
  /-- Measurability of every **retained** moment, on the closed horizon.

  ⚠ Truncated in both variables, unlike `Limit.FiniteMomentUnregProfileSolution.hmeas`, and the
  reason is specific to the `ε` limit rather than cosmetic: the limiting family is
  `Filter.limUnder (𝓝[>] 0) (fun ε => â_ε(t, β, k, η))`, which off the horizon or off the retained
  range is Mathlib's junk value for a filter limit that was never proved to exist — and a junk
  value is not a measurable function of `(k, η)`. So this is one more field that cannot be
  asserted at every time and every multi-index at the limit; see
  `MATH-R9-limit-class-membership`. Nothing downstream reads it outside those binders. -/
  hmeas : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
    AEStronglyMeasurable (mixedCoeffUncurry (a t α)) (coeffMeasure d d)
  /-- **`eq:unreg-profile`**, pointwise in `(k, η)`, on the **open** horizon `(0, T)`, at every
  retained multi-index. -/
  heqn : ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
    HasDerivAt (fun s => a s α k η)
      (-(shearDot t (bareFieldCoeff W (a t 0) t) (gradVCoeff f0 α)) k η
        - unregQuad W t (a t) α k η) t

/-! ## The restriction maps -/

/-- **A global unregularized solution restricts to a horizon-indexed one, at every horizon.** -/
def UnregProfileSolution.restrictOn {P : LDParameters d} {W : LatticeVec d → ℂ}
    (U : UnregProfileSolution P W) (T : ℝ) : UnregProfileSolutionOn P W T where
  a := U.a
  f0 := U.f0
  hf0vel := U.hf0vel
  hf0hom := U.hf0hom
  hvel := fun t _ => isVelocityMomentFamilyOn_of_full _ (U.hvel t)
  hmeas := fun t _ α _ => U.hmeas t α
  heqn := fun t ht α _ k η => U.heqn t ht.1.le α k η

/-- **The moment-truncated concept restricts too**, which is what makes
`Limit.FiniteMomentUnregProfileSolution` and this structure two truncations of one object rather
than two unrelated bundles. -/
def FiniteMomentUnregProfileSolution.restrictOn {P : LDParameters d} {W : LatticeVec d → ℂ}
    (U : FiniteMomentUnregProfileSolution P W) (T : ℝ) : UnregProfileSolutionOn P W T where
  a := U.a
  f0 := U.f0
  hf0vel := U.hf0vel
  hf0hom := U.hf0hom
  hvel := fun t _ => U.hvel t
  hmeas := fun t _ α _ => U.hmeas t α
  heqn := fun t ht α hα k η => U.heqn t ht.1.le α hα k η

/-- `UnregProfileSolutionOn` is inhabited at every horizon — `Limit.unregProfileSolution_zero`
restricted. Stated so that the structure cannot be a vacuous bundle. -/
theorem nonempty_unregProfileSolutionOn (P : LDParameters d) (W : LatticeVec d → ℂ) (T : ℝ) :
    Nonempty (UnregProfileSolutionOn P W T) := by
  obtain ⟨U⟩ := unregProfileSolution_zero P W
  exact ⟨U.restrictOn T⟩

/-- **The stationary homogeneous family inhabits the horizon-indexed concept too**, at an arbitrary
zero-mode-supported velocity-moment family — so the structure does not force `a ≡ 0`, exactly as
`Limit.unregProfileSolution_of_zeroMode` denies that for the global concept. -/
theorem unregProfileSolutionOn_of_zeroMode (P : LDParameters d) (W : LatticeVec d → ℂ) (T : ℝ)
    (b f0 : (Fin d → ℕ) → MixedCoeffField d d)
    (hbvel : IsVelocityMomentFamily b)
    (hbmeas : ∀ α : Fin d → ℕ,
      AEStronglyMeasurable (mixedCoeffUncurry (b α)) (coeffMeasure d d))
    (hbhom : ∀ (α : Fin d → ℕ) (k : LatticeVec d), k ≠ 0 → ∀ η, b α k η = 0)
    (hf0vel : IsVelocityMomentFamily f0)
    (hf0hom : ∀ (α : Fin d → ℕ) (k : LatticeVec d), k ≠ 0 → ∀ η, f0 α k η = 0) :
    ∃ U : UnregProfileSolutionOn P W T, U.a = (fun _ => b) ∧ U.f0 = f0 := by
  obtain ⟨U, hUa, hUf0⟩ :=
    unregProfileSolution_of_zeroMode P W b f0 hbvel hbmeas hbhom hf0vel hf0hom
  exact ⟨U.restrictOn T, hUa, hUf0⟩

/-! ## The difference equation, on the open horizon -/

/-- **Item 22 on the horizon-indexed concept.**

`Limit.unreg_diff_hasDerivAt` for two `UnregProfileSolutionOn`s sharing an equilibrium, at an
interior horizon time and a retained multi-index. The proof is not repeated: the algebra is
`Limit.unreg_diff_hasDerivAt_of_heqn`, which reads each solution's equation at a **single**
`(t, α, k, η)` and therefore does not see the restricted binders at all.

Faithfulness: weaker: `Limit.unreg_diff_hasDerivAt` restricted to `t ∈ Set.Ioo 0 T` and to
`|α| ≤ ⌊P.m⌋`, which is the domain on which the horizon-indexed concept asserts its equation;
otherwise identical, including the pointwise-in-`(k, η)` divergence recorded there. -/
theorem unregOn_diff_hasDerivAt {P : LDParameters d} {W : LatticeVec d → ℂ} {T : ℝ}
    (U U' : UnregProfileSolutionOn P W T) (hf0 : U.f0 = U'.f0)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T)
    {α : Fin d → ℕ} (hα : α ∈ multiIndexLeDeg d (Nat.floor P.m))
    (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d))
    (r₁ : Summable (shearTerm t (bareFieldCoeff W (U.a t 0) t) (gradVCoeff U.f0 α) k η))
    (r₂ : Summable (shearTerm t (bareFieldCoeff W (U'.a t 0) t) (gradVCoeff U.f0 α) k η))
    (q₁ : Summable (shearTerm t (bareFieldCoeff W (U.a t 0) t) (dtMoment t (U.a t) α) k η))
    (q₂ : Summable (shearTerm t (bareFieldCoeff W (U'.a t 0) t) (dtMoment t (U.a t) α) k η))
    (q₃ : Summable (shearTerm t (bareFieldCoeff W (U'.a t 0) t) (dtMoment t (U'.a t) α) k η)) :
    HasDerivAt (fun s => U.a s α k η - U'.a s α k η)
      (-(shearDot t (bareFieldCoeff W (U.a t 0 - U'.a t 0) t) (gradVCoeff U.f0 α)) k η
        - shearDot t (bareFieldCoeff W (U.a t 0 - U'.a t 0) t) (dtMoment t (U.a t) α) k η
        - shearDot t (bareFieldCoeff W (U'.a t 0) t)
            (dtMoment t (U.a t - U'.a t) α) k η) t := by
  refine unreg_diff_hasDerivAt_of_heqn W U.a U'.a U.f0 α k η ?_ ?_ r₁ r₂ q₁ q₂ q₃
  · exact U.heqn t ht α hα k η
  · have hU' := U'.heqn t ht α hα k η
    rwa [← hf0] at hU'

end

end Limit

end LandauDamping
