import LandauDamping.Limit.Profile.QuadMoment

/-!
# P10 items 7 and 8 — the solution concept of `eq:reg-profile`, and its witnesses

`MATH-P10-regprofile` records that `eq:reg-profile` had **no** concrete Lean realization in this
repository: `NLeps` is the equation, but only over the `ImportedRegularizedEstimates` bundle, which
has zero inhabitants anywhere in either repo. `RegProfileSolution` is that realization, on the
coefficient carrier, and it is a **seven-field** bundle carrying the equation and standing
regularity and nothing else.

## Why `heqn` is an `∀ α`, and what that buys

Under `GATE-A(c)` the quadratic term is not a binder: `regQuadMoment` (item `M5`) is an explicit
`Finset.Iic`-double sum, so the equation is written at **every** multi-index. That is the
deliverable `prop:P15-cauchy`'s `X_low` Grönwall was waiting on — it is handed a formula rather
than a naming hypothesis.

At `α = 0` the equation is `eq:reg-profile` in mixed Fourier coefficients with **no**
conditionality at all, because `regQuadMoment_zero` is unconditional. At `α ≠ 0` the reading of
`regQuadMoment` as the `α`-th velocity moment of the quadratic term is
`iteratedCoordDerivX_regQuad`, which carries `GATE-E`'s term-by-term differentiation license
(`MATH-P10-shear-momentderiv`). The *structure* is well-formed either way: `heqn` is a field and
`regQuadMoment` a definition, so nothing in it is false — it is the interpretation that is
conditional.

## ⚠ The `α`-range is truncated — GATE **P20-B** branch (B-γ), re-approved 2026-08-22

`hvel` and `heqn` quantify over `α ∈ MultiIndex.multiIndexLeDeg d ⌊P.m⌋`, a **finite** set, not over
all multi-indices. **This is a deliberate, human-re-approved edit to a landed, audited structure**,
recorded here, on the module page's `alignment:` rows, and on `DEC-P20-moment-construction`.

*Why.* P20's construction reaches `heqn` at `α = 0` unconditionally
(`Limit.exists_regProfileRhsZeroSolution`). Reaching it at `α ≠ 0` needs `∂_η^α` to pass the Duhamel
time integral and then to be identified with the `α`-th moment form — and the P20 discriminator
(`Limit/Existence/Interchange.lean`) measured that *both* remaining routes need the same per-order
`η`-regularity hierarchy for the constructed solution, because `eq:reg-profile` is transport-type in
the velocity frequency and has **no `η`-smoothing** to gain it from. So the only real choice was
unbounded-`α` versus truncated-finite-`α`, and P16c's gate `G-2` had already measured that every
actual consumer uses only `α` inside this range.

*What is lost.* Nothing any consumer uses: the truncation forecloses a hypothetical future need for
unbounded velocity moments. `Limit.xlowNorm` already sums over exactly this `Finset`, and so does
every landed estimate that feeds the equation
(`Limit.xlowNorm_regProfileRhs_le`, `Limit.smoothing_bound_xlow`, `GlobalData13`'s moment fields).

*What is **not** truncated.* `hf0vel` stays the FULL `IsVelocityMomentFamily`:
`f⁰` is fixed data, `Limit.EquilibriumClass.hf0vel` supplies the full predicate, and the landed
`Limit.iteratedCoordDerivX_gradV` consumes the full one. Truncating it would weaken the structure
without buying anything.

## `HasDerivAt` pointwise in `(k, η)`, not a.e.

Mirroring the landed solution concept on the other carrier
(`RegularizedVP/ProfileGWP/Surfaces.lean`) and the landed `ScatteringData.hdtTrace` on this one.
The reason is `Nonlinear.IsDtCoeff`'s: the shifted arguments `η − t·ℓ` are null sets for the
`Lp`-based `srcCoeff`, so an a.e. formulation does not compose with the shear.

## What the bundle deliberately does *not* carry

No energy bound, no `X_low` finiteness, no field bound, no summability. Those belong to the
consumers (`GlobalData13`, `ScatteringData`); duplicating them here is how
`MATH-P14-improvement-plumbing` happened. `hmeas` is the one exception, carried because every
downstream `weightedCoeffSq` lemma needs it and adding it later would mean editing a landed
structure.

## Nondegeneracy — `GATE-D(b)`

`run_acceleration.md` §7: "A witness without a nondegeneracy conclusion closes nothing. The
all-zero datum satisfied the full 134-field bundle — measured, twice." So beyond
`regProfileSolution_zero` there is `regProfileSolution_of_zeroMode`: for **any** velocity-moment
family supported on the zero mode `k = 0`, the *constant-in-time* family solves the equation. It is
parametrized by an arbitrary such family, so it costs no construction, and it denies exactly the
degeneracy this design is suspected of — that `heqn` forces `a ≡ 0`. Physically it says a spatially
homogeneous perturbation does not evolve.

That same family is the inhabitation check for `GATE-E`'s license
(`regQuadComm_of_field_eq_zero`), which is why `GATE-D(b)` stops being optional.

## Interval and regime

`heqn` on `0 ≤ t`, matching `eq:reg-profile`'s own forward-time regime; everything else at every
real `t`. Every `ε`, every `d`, every kernel symbol `W`.

## Source

`IntakeTex/P15_epsilon_limit_and_scattering_pedantic.tex`: `eq:reg-profile` / `def:P15-eqn`
(`:257–279`). `IntakeTex/P10_density_volterra_reduction_pedantic.tex`: `eq:P10-eqn` (`:540`).
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ContDiff

noncomputable section

variable {d : ℕ}

/-! ## The truncated naming predicate — `GATE P20-B` branch (B-γ) -/

/-- **`GevreySymbol.IsVelocityMomentFamily` restricted to a finite set of multi-indices.**

`ass:P07-f0`'s naming predicate, asserted only for `α ∈ S`. Introduced at the **(B-γ)
re-approval** (2026-08-22): `RegProfileSolution` now quantifies its moment fields over the finite
`MultiIndex.multiIndexLeDeg d ⌊P.m⌋` rather than over all multi-indices. See the module docstring's
"⚠ The `α`-range is truncated" section for why, and `DEC-P20-moment-construction` for the decision.

The predicate carries **no** regularity hypothesis: `CoordSobolev.iteratedCoordDerivX` is total, so
the equation is meaningful (and, at `Limit.momentOf`, true) wherever the operator takes its junk
value.

Faithfulness: weaker: `ass:P07-f0`'s naming convention asserted on a finite set of multi-indices
rather than on all of them. -/
def IsVelocityMomentFamilyOn (S : Finset (Fin d → ℕ))
    (a : (Fin d → ℕ) → MixedCoeffField d d) : Prop :=
  ∀ α ∈ S, ∀ k : LatticeVec d,
    CoordSobolev.iteratedCoordDerivX α (fun ζ : X d => a 0 k (xToEuclidean ζ))
      = fun ζ : X d => Complex.I ^ (∑ i, α i) * a α k (xToEuclidean ζ)

/-- The untruncated predicate implies every truncation. This is how every landed producer of
`IsVelocityMomentFamily` (`Limit.EquilibriumClass.hf0vel`, `Limit.InitialClass.hvelin`,
`Limit.isVelocityMomentFamily_momentOf`, …) still serves the truncated fields. -/
theorem isVelocityMomentFamilyOn_of_full (S : Finset (Fin d → ℕ))
    {a : (Fin d → ℕ) → MixedCoeffField d d} (h : IsVelocityMomentFamily a) :
    IsVelocityMomentFamilyOn S a := fun α _ k => h α k

/-- The zero multi-index is in every degree range, so the `α = 0` equation is always in scope. -/
theorem zero_mem_multiIndexLeDeg (d q : ℕ) :
    (0 : Fin d → ℕ) ∈ multiIndexLeDeg d q := by
  rw [mem_multiIndexLeDeg]
  simp

/-! ## Item 7 — the solution concept -/

/-- **Item 7 — `eq:reg-profile` on the coefficient carrier: the solution concept.**

    ∂_t â_α(t, k, η)
      = −(𝓕_ε[â_0(t)] · (∇_v f̂⁰)_α)(k, η) − regQuadMoment ε W t â α (k, η) ,

pointwise in `(k, η)`, for `0 ≤ t` and **every** multi-index `α`.

Seven fields: the moment family `a`, the equilibrium family `f0`, the two naming/support facts
about `f0`, the naming fact about `a`, measurability, and the equation. `quad`/`hquadvel`/`hquad0`
of the refused `GATE-A(a)` are **gone** — `regQuadMoment` is `M5`'s explicit double sum, so no
field is a binder for an object the structure cannot name.

`P` is carried as an index for uniformity with `ScatteringData` and `GlobalData13`; no field
mentions it, because `eq:reg-profile` itself involves no parameter of `ass:P01-params`.

faithfulness: **exact**, at every multi-index, with one recorded conditionality: `regQuadMoment` is
the `α`-th velocity moment of `eq:reg-profile`'s quadratic term by `M5`
(`iteratedCoordDerivX_regQuad`), whose identification step carries the term-by-term
differentiation license of `GATE-E`. At `α = 0` the equation is `eq:reg-profile` in mixed Fourier
coefficients with no conditionality at all, because `regQuadMoment_zero` is unconditional. -/
structure RegProfileSolution (P : LDParameters d) (ε : ℝ) (W : LatticeVec d → ℂ) where
  /-- The velocity-moment family: `a t α` is the mixed Fourier coefficient field of `v^α f_ε(t)`. -/
  a : ℝ → (Fin d → ℕ) → MixedCoeffField d d
  /-- The equilibrium's velocity-moment family, `f̂⁰_α`. -/
  f0 : (Fin d → ℕ) → MixedCoeffField d d
  /-- `ass:P07-f0`: `f̂⁰_α` names the velocity moments of `f̂⁰`. -/
  hf0vel : IsVelocityMomentFamily f0
  /-- `f⁰` is spatially homogeneous, hence supported on the zero mode. This is what collapses the
  background term's shear sum to a single term (`shearDot_of_homogeneous`, finding F4). -/
  hf0hom : ∀ (α : Fin d → ℕ) (k : LatticeVec d), k ≠ 0 → ∀ η, f0 α k η = 0
  /-- `run_acceleration.md` §1.1's naming predicate, at every time, on the **truncated**
  `α`-range. See the module docstring; `GATE P20-B` branch (B-γ). -/
  hvel : ∀ t : ℝ, IsVelocityMomentFamilyOn (multiIndexLeDeg d (Nat.floor P.m)) (a t)
  /-- Measurability of every moment fibre, in the shape every `weightedCoeffSq` lemma consumes. -/
  hmeas : ∀ (t : ℝ) (α : Fin d → ℕ),
    AEStronglyMeasurable (mixedCoeffUncurry (a t α)) (coeffMeasure d d)
  /-- **`eq:reg-profile`**, pointwise in `(k, η)`, for `0 ≤ t`, at every multi-index of the
  **truncated** range `|α| ≤ ⌊m⌋`. See the module docstring; `GATE P20-B` branch (B-γ). -/
  heqn : ∀ t : ℝ, 0 ≤ t → ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
    HasDerivAt (fun s => a s α k η)
      (-(regBg ε W t (a t 0) (gradVCoeff f0 α)) k η - regQuadMoment ε W t (a t) α k η) t

/-! ## Vanishing helpers for the witnesses -/

/-- The shear product against the zero field is the zero field: every summand carries the factor
`E l j = 0`. No summability needed. -/
theorem shearDot_zero_field (t : ℝ) (g : Fin d → MixedCoeffField d d) :
    shearDot t (fun _ _ => (0 : ℂ)) g = fun _ _ => (0 : ℂ) := by
  funext k η
  simp [shearDot_apply]

/-- `sepsMoment` of a vanishing family vanishes: every summand of the `Finset.Iic` sum carries a
factor `c (α − γ) k η = 0`. -/
theorem sepsMoment_eq_zero (ε : ℝ) {c : (Fin d → ℕ) → MixedCoeffField d d}
    (hc : ∀ (β : Fin d → ℕ) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)), c β k η = 0)
    (α : Fin d → ℕ) : sepsMoment ε c α = fun _ _ => (0 : ℂ) := by
  funext k η
  rw [sepsMoment]
  refine Finset.sum_eq_zero fun γ _ => ?_
  rw [hc (α - γ) k η, mul_zero]

/-- **A spatially homogeneous profile generates no field.**

`densityTrace` is `Π_ε(k)` times an `η`-convolution of the fibre `b(k, ·)`, so at `k ≠ 0` the
hypothesis kills the integrand and the trace vanishes; at `k = 0` it is `fieldCoeff`'s own `k_j`
prefactor that vanishes (`fieldCoeff_zero`'s mechanism). Either way `Ê_ε[b] ≡ 0`.

This is the analytic content of `GATE-D(b)`'s witness and of `GATE-E`'s nonvacuity check.

Faithfulness: exact (helper). -/
theorem fieldCoeff_eq_zero_of_homogeneous (ε : ℝ) (W : LatticeVec d → ℂ)
    (b : MixedCoeffField d d) (hb : ∀ k : LatticeVec d, k ≠ 0 → ∀ η, b k η = 0) (t : ℝ) :
    fieldCoeff ε W b t = fun _ _ => (0 : ℂ) := by
  funext k j
  rw [fieldCoeff_apply]
  by_cases hk : k = 0
  · subst hk
    simp
  · have hzero : (fun ξ : EuclideanSpace ℝ (Fin d) =>
        (thetaepsHeat ε (t • latticeToEuclidean k - ξ) : ℂ) * b k ξ)
          = fun _ : EuclideanSpace ℝ (Fin d) => (0 : ℂ) := by
      funext ξ
      rw [hb k hk ξ, mul_zero]
    have hz : densityTrace ε b t k = 0 := by
      rw [densityTrace_def, Jeps_apply, hzero, integral_zero, mul_zero]
    rw [hz, mul_zero]

/-! ## Item 8 — the two witnesses (`GATE-D(b)`) -/

/-- **Item 8, `GATE-D(b)` — the stationary homogeneous family solves `eq:reg-profile`.**

For **any** velocity-moment family `b` supported on the zero mode `k = 0`, the family constant in
time solves the equation, with any zero-mode-supported equilibrium.

Two lines of mathematics and they are real: `hbhom` makes `Ê_ε[b_0] ≡ 0`
(`fieldCoeff_eq_zero_of_homogeneous`), so both `regBg` and `regQuadMoment` vanish identically and a
`t`-constant family has the right derivative, namely `0`.

**Parametrized by an arbitrary such family, so it costs no construction** — and it denies exactly
the structural degeneracy this design is suspected of, that `heqn` forces `a ≡ 0`.

Faithfulness: exact (inhabitation; no source label). -/
theorem regProfileSolution_of_zeroMode (P : LDParameters d) (ε : ℝ) (W : LatticeVec d → ℂ)
    (b f0 : (Fin d → ℕ) → MixedCoeffField d d)
    (hbvel : IsVelocityMomentFamily b)
    (hbmeas : ∀ α : Fin d → ℕ,
      AEStronglyMeasurable (mixedCoeffUncurry (b α)) (coeffMeasure d d))
    (hbhom : ∀ (α : Fin d → ℕ) (k : LatticeVec d), k ≠ 0 → ∀ η, b α k η = 0)
    (hf0vel : IsVelocityMomentFamily f0)
    (hf0hom : ∀ (α : Fin d → ℕ) (k : LatticeVec d), k ≠ 0 → ∀ η, f0 α k η = 0) :
    ∃ D : RegProfileSolution P ε W, D.a = (fun _ => b) ∧ D.f0 = f0 := by
  classical
  refine ⟨{ a := fun _ => b, f0 := f0, hf0vel := hf0vel, hf0hom := hf0hom,
            hvel := fun _ => isVelocityMomentFamilyOn_of_full _ hbvel,
            hmeas := fun _ α => hbmeas α, heqn := ?_ }, rfl, rfl⟩
  intro t _ht α _hα k η
  have hE : fieldCoeff ε W (b 0) t = fun _ _ => (0 : ℂ) :=
    fieldCoeff_eq_zero_of_homogeneous ε W (b 0) (hbhom 0) t
  have hbg : regBg ε W t (b 0) (gradVCoeff f0 α) k η = 0 := by
    rw [regBg, hE, shearDot_zero_field]
  have hquad : regQuadMoment ε W t b α k η = 0 := by
    have hc : ∀ (β : Fin d → ℕ) (m : LatticeVec d) (ξ : EuclideanSpace ℝ (Fin d)),
        shearDot t (fieldCoeff ε W (b 0) t) (dtMoment t (sepsMoment ε b) β) m ξ = 0 := by
      intro β m ξ
      rw [hE, shearDot_zero_field]
    rw [regQuadMoment, sepsMoment_eq_zero ε hc α]
  have hval : (-(regBg ε W t (b 0) (gradVCoeff f0 α)) k η
      - regQuadMoment ε W t b α k η) = 0 := by
    simp only [hbg, hquad, neg_zero, sub_zero]
  rw [hval]
  exact hasDerivAt_const t (b α k η)

/-- **Item 8 — the zero datum inhabits the bundle.** Necessary, and by itself insufficient — see
`regProfileSolution_of_zeroMode`, which is what `GATE-D(b)` adds.

Faithfulness: exact (inhabitation; no source label). -/
theorem regProfileSolution_zero (P : LDParameters d) (ε : ℝ) (W : LatticeVec d → ℂ) :
    Nonempty (RegProfileSolution P ε W) := by
  classical
  have hvel : IsVelocityMomentFamily
      (fun _ : Fin d → ℕ => (fun _ _ => (0 : ℂ) : MixedCoeffField d d)) := by
    intro α k
    simpa using iteratedCoordDerivX_zero_fun α
  have hmeas : ∀ α : Fin d → ℕ, AEStronglyMeasurable
      (mixedCoeffUncurry (fun _ _ => (0 : ℂ) : MixedCoeffField d d)) (coeffMeasure d d) :=
    fun _ => aestronglyMeasurable_const
  have hhom : ∀ (α : Fin d → ℕ) (k : LatticeVec d), k ≠ 0 → ∀ η,
      (fun _ _ => (0 : ℂ) : MixedCoeffField d d) k η = 0 := fun _ _ _ _ => rfl
  obtain ⟨D, _, _⟩ := regProfileSolution_of_zeroMode P ε W
    (fun _ => (fun _ _ => (0 : ℂ) : MixedCoeffField d d))
    (fun _ => (fun _ _ => (0 : ℂ) : MixedCoeffField d d))
    hvel hmeas (fun α => hhom α) hvel (fun α => hhom α)
  exact ⟨D⟩

end

end Limit

end LandauDamping
