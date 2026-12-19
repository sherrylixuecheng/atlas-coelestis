import LandauDamping.Limit.Existence.LocalExistence

/-!
# P20 Layer F — the local-in-time solution concept, and where the construction reaches it

Blueprint item 36, plus the bridge between what `Limit/Existence/LocalExistence.lean` constructs and
the fields of the landed solution concept.

## `RegProfileSolutionOn`, and why it is a new structure

`Limit.RegProfileSolution.heqn` quantifies over **all** `t ≥ 0`, so a merely local solution does not
inhabit it. `Limit.RegProfileSolutionOn` is the same seven-field bundle with `heqn` restricted to
`t ∈ [0, T)`. It is a **new** structure, so no landed statement is edited — GATE **P20-A** branch
(A-i), which delivers the local concept *in addition to*, not instead of, the global one. Every
global solution restricts to a local one (`Limit.RegProfileSolution.restrict`), which is where the
inhabitants come from.

## Exactly what the construction supplies, and what it does not

Take `a := Limit.momentOf c` where `c` is the field constructed by
`Limit.exists_regProfileRhsZeroSolution`. Then

| field | status |
|---|---|
| `a`, `f0` | constructed / given |
| `hf0vel`, `hf0hom` | `Limit.EquilibriumClass.hf0vel` / `.hf0hom` |
| `hvel` | **free**, `Limit.isVelocityMomentFamily_momentOf` + `isVelocityMomentFamilyOn_of_full` |
| `heqn` at `α = 0` | **proved**, `Limit.momentOf_picardLimitZero_hasDerivAt_zero` below |
| `hmeas` | **proved**, `Limit.aestronglyMeasurable_momentOf_picardLimitZero` |
| `heqn` at `α ≠ 0` | **open** — needs `∂_η^α` to pass the time integral (blueprint item 35) |

So exactly **one** field is open, and it is recorded on the register as
`DEC-P20-moment-construction`. Everything else the local solution concept asks for is here.

## Base time, and the one place it does not go

⚠ `Limit.RegProfileSolutionOn.heqn` stays on `Set.Ico (0 : ℝ) T`. The **solution concept** is
anchored at time `0` by the source (`f_ε(0) = f_{ε,in}`) and must not acquire a base time; only the
two bridge theorems below move to the window `[t0 − r, t0 + r]` of `Limit.PicardSetup`. At `t0 ≠ 0`
the bridge from the constructed field to `RegProfileSolutionOn` therefore requires
`Set.Ico 0 T' ⊆ Set.Ioo (t0 − r) (t0 + r)`, which the **caller** supplies; at `t0 = 0` it is the
landed situation. This is the only asymmetry the base-time generalization introduces here.

## Interval and regime

Every `d`, every `ε`, every `W`, every `T`; and for the two bridge theorems, every real base time
`t0` with `(r, T)` satisfying `Limit.PicardSetup`.

## Source

`IntakeTex/P15_epsilon_limit_and_scattering_pedantic.tex`: `eq:reg-profile` / `def:P15-eqn`
(`:257–279`), restricted in time.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ContDiff

noncomputable section

variable {d : ℕ}

/-! ## Item 36 — the local-in-time solution concept -/

/-- **Blueprint item 36 — `eq:reg-profile` on `[0, T)`.**

`Limit.RegProfileSolution` with `heqn` restricted to `t ∈ Set.Ico 0 T`. Introduced as a
separate bundle precisely so that no landed statement is edited; the restriction map
`Limit.RegProfileSolution.restrict` is the only relation between the two, and it goes global →
local.

Faithfulness: exact — a local-in-time restriction of the landed solution concept, introduced as a
separate structure so that no landed statement is edited. -/
structure RegProfileSolutionOn (P : LDParameters d) (ε : ℝ) (W : LatticeVec d → ℂ) (T : ℝ) where
  /-- The velocity-moment family. -/
  a : ℝ → (Fin d → ℕ) → MixedCoeffField d d
  /-- The equilibrium's velocity-moment family. -/
  f0 : (Fin d → ℕ) → MixedCoeffField d d
  /-- `ass:P07-f0` for the equilibrium. -/
  hf0vel : IsVelocityMomentFamily f0
  /-- Spatial homogeneity of the equilibrium. -/
  hf0hom : ∀ (α : Fin d → ℕ) (k : LatticeVec d), k ≠ 0 →
    ∀ η : EuclideanSpace ℝ (Fin d), f0 α k η = 0
  /-- `ass:P07-f0` for the solution, at every time, on the **truncated** `α`-range — matching
  the landed `Limit.RegProfileSolution.hvel` after the (B-γ) re-approval. -/
  hvel : ∀ t : ℝ, IsVelocityMomentFamilyOn (multiIndexLeDeg d (Nat.floor P.m)) (a t)
  /-- Measurability of every moment fibre. -/
  hmeas : ∀ (t : ℝ) (α : Fin d → ℕ),
    AEStronglyMeasurable (mixedCoeffUncurry (a t α)) (coeffMeasure d d)
  /-- **`eq:reg-profile`**, pointwise in `(k, η)`, for `0 ≤ t < T`, at every multi-index of the
  **truncated** range `|α| ≤ ⌊m⌋`. -/
  heqn : ∀ t ∈ Set.Ico (0 : ℝ) T, ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
    HasDerivAt (fun s => a s α k η)
      (-(regBg ε W t (a t 0) (gradVCoeff f0 α)) k η - regQuadMoment ε W t (a t) α k η) t

/-- **A global solution restricts to a local one, at every horizon.** The only relation between the
two concepts, and the source of `RegProfileSolutionOn`'s inhabitants. -/
def RegProfileSolution.restrict {P : LDParameters d} {ε : ℝ} {W : LatticeVec d → ℂ}
    (D : RegProfileSolution P ε W) (T : ℝ) : RegProfileSolutionOn P ε W T where
  a := D.a
  f0 := D.f0
  hf0vel := D.hf0vel
  hf0hom := D.hf0hom
  hvel := D.hvel
  hmeas := D.hmeas
  heqn := fun t ht α hα => D.heqn t ht.1 α hα

/-- `RegProfileSolutionOn` is inhabited at every horizon — `Limit.regProfileSolution_zero`
restricted. Stated so that the structure cannot be a zero-inhabitant bundle of the
`ImportedRegularizedEstimates` kind. -/
theorem nonempty_regProfileSolutionOn (P : LDParameters d) (ε : ℝ) (W : LatticeVec d → ℂ)
    (T : ℝ) : Nonempty (RegProfileSolutionOn P ε W T) := by
  obtain ⟨D⟩ := regProfileSolution_zero P ε W
  exact ⟨D.restrict T⟩

/-! ## The bridge: what the construction supplies -/

/-- **The `α = 0` slot of `heqn`'s right-hand side, at a moment family generated by one field, is
`Limit.regProfileRhsZero` of that field.**

`Limit.regProfileRhs_zero_eq` (unconditional, from the landed `regQuadMoment_zero`) plus
`Limit.momentOf_zero`. This is the identification that lets the `α = 0` construction be read as
`RegProfileSolutionOn.heqn` at `α = 0`. -/
theorem regProfileRhs_momentOf_zero (ε : ℝ) (W : LatticeVec d → ℂ)
    (f0 : (Fin d → ℕ) → MixedCoeffField d d) (t : ℝ) (c : ℝ → MixedCoeffField d d) :
    regProfileRhs ε W f0 t (momentOf c t) 0 = regProfileRhsZero ε W f0 t (c t) := by
  rw [regProfileRhs_zero_eq, momentOf_zero]

/-- **`RegProfileSolutionOn.heqn` at `α = 0`, for the constructed solution.**

The moment family `Limit.momentOf` of the constructed field satisfies the equation at `α = 0`
in exactly the landed syntactic shape

    ∂_t a_0(t, k, η) = −(𝓕_ε[a_0(t)]·(∇_v f⁰)_0)(k, η) − regQuadMoment ε W t (a t) 0 (k, η) ,

at every `t ∈ (−T, T)` — hence on `[0, T)`, which is `RegProfileSolutionOn`'s interval. Together
with `Limit.isVelocityMomentFamily_momentOf` (which gives `hvel` for free) this is everything the
`α = 0` component of the structure asks for.

Faithfulness: exact at `α = 0`; the equation at `α ≠ 0` is not claimed. -/
theorem momentOf_picardLimitZero_hasDerivAt_zero
    {ε q0 t0 r T Sin Sf0 S C_W gamma : ℝ} {W : LatticeVec d → ℂ}
    {f0 : (Fin d → ℕ) → MixedCoeffField d d} {c_in : MixedCoeffField d d}
    (P : PicardSetup d ε q0 t0 r T Sin Sf0 S C_W gamma W f0 c_in) {t : ℝ}
    (ht : t ∈ Set.Ioo (t0 - r) (t0 + r)) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s => momentOf (picardLimitZero ε W f0 t0 c_in) s 0 k η)
      (-(regBg ε W t (momentOf (picardLimitZero ε W f0 t0 c_in) t 0) (gradVCoeff f0 0)) k η
        - regQuadMoment ε W t (momentOf (picardLimitZero ε W f0 t0 c_in) t) 0 k η) t := by
  have hderiv := picardLimitZero_hasDerivAt P ht k η
  have hfun : (fun s => momentOf (picardLimitZero ε W f0 t0 c_in) s 0 k η)
      = fun s => picardLimitZero ε W f0 t0 c_in s k η := by
    funext s
    rw [momentOf_zero]
  have hval : (-(regBg ε W t (momentOf (picardLimitZero ε W f0 t0 c_in) t 0) (gradVCoeff f0 0)) k η
        - regQuadMoment ε W t (momentOf (picardLimitZero ε W f0 t0 c_in) t) 0 k η)
      = regProfileRhsZero ε W f0 t (picardLimitZero ε W f0 t0 c_in t) k η := by
    have h1 := regProfileRhs_momentOf_zero ε W f0 t (picardLimitZero ε W f0 t0 c_in)
    have h2 : regProfileRhs ε W f0 t (momentOf (picardLimitZero ε W f0 t0 c_in) t) 0 k η
        = -(regBg ε W t (momentOf (picardLimitZero ε W f0 t0 c_in) t 0) (gradVCoeff f0 0)) k η
          - regQuadMoment ε W t (momentOf (picardLimitZero ε W f0 t0 c_in) t) 0 k η :=
      regProfileRhs_apply ε W f0 t (momentOf (picardLimitZero ε W f0 t0 c_in) t) 0 k η
    rw [← h2, h1]
  rw [hfun, hval]
  exact hderiv

/-- **The `hvel` field of `RegProfileSolutionOn` at the constructed solution, free of charge.**
`Limit.isVelocityMomentFamily_momentOf` specialized, recorded here so the bridge list of the module
docstring is a typechecked claim rather than prose. -/
theorem isVelocityMomentFamily_momentOf_picardLimitZero (ε : ℝ) (W : LatticeVec d → ℂ)
    (f0 : (Fin d → ℕ) → MixedCoeffField d d) (t0 : ℝ) (c_in : MixedCoeffField d d) (t : ℝ) :
    IsVelocityMomentFamily (momentOf (picardLimitZero ε W f0 t0 c_in) t) :=
  isVelocityMomentFamily_momentOf _ t

/-- The same in the **truncated** shape the structure asks for after the (B-γ) re-approval.
Restriction is free. -/
theorem isVelocityMomentFamilyOn_momentOf_picardLimitZero (S : Finset (Fin d → ℕ)) (ε : ℝ)
    (W : LatticeVec d → ℂ) (f0 : (Fin d → ℕ) → MixedCoeffField d d) (t0 : ℝ)
    (c_in : MixedCoeffField d d) (t : ℝ) :
    IsVelocityMomentFamilyOn S (momentOf (picardLimitZero ε W f0 t0 c_in) t) :=
  isVelocityMomentFamilyOn_of_full S (isVelocityMomentFamily_momentOf _ t)

/-- **The `hmeas` field of `RegProfileSolutionOn` at the constructed solution.**

`Limit.aestronglyMeasurable_momentOf` at the class's fibrewise continuity. The two ingredients are
that `fderiv` is measurable for every function (so every iterated coordinate derivative of a
measurable fibre is measurable, `Limit.measurable_iteratedCoordDerivX`) and the landed
fibrewise-to-product bridge `CylinderFourier.aestronglyMeasurable_coeffMeasure_of_forall_slice`.

**So `hmeas` is not an obstruction after all**, at every multi-index, with no smoothness and no
`L^2` hypothesis. That leaves `heqn` at `alpha != 0` as the *single* open field of the local
solution concept at the constructed family. -/
theorem aestronglyMeasurable_momentOf_picardLimitZero
    {ε q0 t0 r T Sin Sf0 S C_W gamma : ℝ} {W : LatticeVec d → ℂ}
    {f0 : (Fin d → ℕ) → MixedCoeffField d d} {c_in : MixedCoeffField d d}
    (P : PicardSetup d ε q0 t0 r T Sin Sf0 S C_W gamma W f0 c_in) {t : ℝ}
    (ht : t ∈ Set.Icc (t0 - r) (t0 + r)) (α : Fin d → ℕ) :
    AEStronglyMeasurable
      (mixedCoeffUncurry (momentOf (picardLimitZero ε W f0 t0 c_in) t α)) (coeffMeasure d d) := by
  have hcont := (regIterZero_picardLimitZero P).hfib t ht
  exact aestronglyMeasurable_momentOf (picardLimitZero ε W f0 t0 c_in) t
    (fun k => (hcont k).measurable) α

end

end Limit

end LandauDamping
