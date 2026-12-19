import LandauDamping.Limit.Existence.EnvelopeLipschitz

/-!
# P20 Layer D — `eq:reg-profile`'s vector field, its Duhamel map, and the Picard iterates

Blueprint items 20, 21 and 24. Three definitions and their unfoldings; nothing here is an estimate.

## Why `duhamelMap` is a *new* object

`Limit.profile_duhamel` extracts the Duhamel formula **from** a solution: it says that a
`RegProfileSolution` satisfies the integral equation. `Limit.duhamelMap` is the map whose fixed
point **is** a solution — the direction the existence theory needs and the one nothing in this
repository had. `run_acceleration.md` §4.4(vi) records the gap; this closes the definitional half of
it.

## The `α = 0` component is self-contained

`Limit.regQuadMoment_zero` is unconditional (`regQuadMoment ε W t b 0 = regQuad ε W t (b 0)`) and
`regQuad ε W t c` involves `b` only through `b 0`; likewise `regBg ε W t (b 0) (gradVCoeff f0 0)`.
**So the `α = 0` component of the vector field is a closed expression in the single field `b 0`**,
which is `Limit.regProfileRhsZero` below and blueprint §0.4's measurement. At `α ≠ 0` the right-hand
side is affine in `b α` with an inhomogeneity built from `b β`, `β < α` — the hierarchy is
lower-triangular in `α`.

## Interval and regime

Every `d`, every `ε`, every `W`, **every real base time `t0`**, every real `t`. `duhamelMap`'s
integral is an `intervalIntegral`, so it takes Mathlib's junk value `0` at a frequency where the
integrand is not interval-integrable; `Limit.intervalIntegrable_regProfileRhsZero` is what makes it
the intended object.

⚠ **Base-time generalization (P20a Part A, GATE P20a-B branch (B-i)), disclosed.** The landed
`duhamelMap`, `duhamelMapZero`, `picardIter` and `picardIterZero` integrated from the fixed base
point `0`; they now carry a base-time argument `t0`, inserted immediately before the datum, and
integrate over `t0..t`. The two pinning lemmas are renamed accordingly
(`duhamelMap_zero_time` → `duhamelMap_base_time`, `duhamelMapZero_zero_time` →
`duhamelMapZero_base_time`). Every landed statement is the present one at `t0 := 0`, so this is a
conservative generalization and no fidelity verdict changes. Note that `regProfileRhs` and
`regProfileRhsZero` are the vector field *evaluated pointwise at one time* and therefore take **no**
base time (blueprint §0.2's first correction).

## Source

`IntakeTex/P15_epsilon_limit_and_scattering_pedantic.tex`: `eq:reg-profile` / `def:P15-eqn`
(`:257–279`) for `regProfileRhs`; `IntakeTex/P10_density_volterra_reduction_pedantic.tex`
`eq:P10-D-duhamel` (`:1694`) for `duhamelMap`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ContDiff

noncomputable section

variable {d : ℕ}

/-! ## Item 20 — the vector field of `eq:reg-profile` -/

/-- **Item 20 — the right-hand side of `eq:reg-profile`, named.**

    R_ε[f⁰](t, b)_α (k, η)
      = −(𝓕_ε[b_0]·(∇_v f⁰)_α)(k, η) − regQuadMoment ε W t b α (k, η) ,

i.e. exactly `Limit.RegProfileSolution.heqn`'s derivative slot, given a name so that the Duhamel map
and the closure estimates speak about the same term.

Faithfulness: exact — this *is* `heqn`'s right-hand side, term for term. -/
def regProfileRhs (ε : ℝ) (W : LatticeVec d → ℂ) (f0 : (Fin d → ℕ) → MixedCoeffField d d)
    (t : ℝ) (b : (Fin d → ℕ) → MixedCoeffField d d) : (Fin d → ℕ) → MixedCoeffField d d :=
  fun α k η => -(regBg ε W t (b 0) (gradVCoeff f0 α)) k η - regQuadMoment ε W t b α k η

theorem regProfileRhs_apply (ε : ℝ) (W : LatticeVec d → ℂ)
    (f0 : (Fin d → ℕ) → MixedCoeffField d d) (t : ℝ)
    (b : (Fin d → ℕ) → MixedCoeffField d d) (α : Fin d → ℕ) (k : LatticeVec d)
    (η : EuclideanSpace ℝ (Fin d)) :
    regProfileRhs ε W f0 t b α k η
      = -(regBg ε W t (b 0) (gradVCoeff f0 α)) k η - regQuadMoment ε W t b α k η := rfl

/-- **The `α = 0` component of the vector field, as a closed expression in one field.**

`blueprint §0.4`: `regQuadMoment_zero` is unconditional and `regQuad`/`regBg` see the family only
through its zeroth moment, so this is a self-contained scalar vector field on
`MixedCoeffField d d`. It is the equation the Picard iteration of this packet solves. -/
def regProfileRhsZero (ε : ℝ) (W : LatticeVec d → ℂ)
    (f0 : (Fin d → ℕ) → MixedCoeffField d d) (t : ℝ) (c : MixedCoeffField d d) :
    MixedCoeffField d d :=
  fun k η => -(regBg ε W t c (gradVCoeff f0 0)) k η - regQuad ε W t c k η

theorem regProfileRhsZero_apply (ε : ℝ) (W : LatticeVec d → ℂ)
    (f0 : (Fin d → ℕ) → MixedCoeffField d d) (t : ℝ) (c : MixedCoeffField d d)
    (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    regProfileRhsZero ε W f0 t c k η
      = -(regBg ε W t c (gradVCoeff f0 0)) k η - regQuad ε W t c k η := rfl

/-- **The two spellings agree at `α = 0`**, by the landed unconditional `regQuadMoment_zero`. -/
theorem regProfileRhs_zero_eq (ε : ℝ) (W : LatticeVec d → ℂ)
    (f0 : (Fin d → ℕ) → MixedCoeffField d d) (t : ℝ)
    (b : (Fin d → ℕ) → MixedCoeffField d d) :
    regProfileRhs ε W f0 t b 0 = regProfileRhsZero ε W f0 t (b 0) := by
  funext k η
  rw [regProfileRhs_apply, regProfileRhsZero_apply, regQuadMoment_zero]

/-! ## Item 21 — the Duhamel map -/

/-- **Item 21 — `eq:P10-D-duhamel`'s map from the base time `t0`**, the one whose fixed point is a
solution:

    (Φ a)(t)_α (k, η) = f̂^in_α(k, η) + ∫_{t0}^t R_ε[f⁰](s, a(s))_α (k, η) ds .

Pointwise in `(k, η)`, because `RegProfileSolution.heqn` is pointwise in `(k, η)`.

Faithfulness: exact. -/
def duhamelMap (ε : ℝ) (W : LatticeVec d → ℂ) (f0 f_in : (Fin d → ℕ) → MixedCoeffField d d)
    (t0 : ℝ) (a : ℝ → (Fin d → ℕ) → MixedCoeffField d d) :
    ℝ → (Fin d → ℕ) → MixedCoeffField d d :=
  fun t α k η => f_in α k η + ∫ s in t0..t, regProfileRhs ε W f0 s (a s) α k η

theorem duhamelMap_apply (ε : ℝ) (W : LatticeVec d → ℂ)
    (f0 f_in : (Fin d → ℕ) → MixedCoeffField d d) (t0 : ℝ)
    (a : ℝ → (Fin d → ℕ) → MixedCoeffField d d) (t : ℝ) (α : Fin d → ℕ) (k : LatticeVec d)
    (η : EuclideanSpace ℝ (Fin d)) :
    duhamelMap ε W f0 f_in t0 a t α k η
      = f_in α k η + ∫ s in t0..t, regProfileRhs ε W f0 s (a s) α k η := rfl

/-- The Duhamel map at the **base time** returns the datum: `∫_{t0}^{t0} = 0`. This is the pinning
`GlobalData13.hinit` asks of a constructed solution, at `t0 = 0`. -/
@[simp]
theorem duhamelMap_base_time (ε : ℝ) (W : LatticeVec d → ℂ)
    (f0 f_in : (Fin d → ℕ) → MixedCoeffField d d) (t0 : ℝ)
    (a : ℝ → (Fin d → ℕ) → MixedCoeffField d d) :
    duhamelMap ε W f0 f_in t0 a t0 = f_in := by
  funext α k η
  rw [duhamelMap_apply, intervalIntegral.integral_same, add_zero]

/-- **The `α = 0` Duhamel map from the base time `t0`**, on the single field the `α = 0` equation
involves. -/
def duhamelMapZero (ε : ℝ) (W : LatticeVec d → ℂ)
    (f0 : (Fin d → ℕ) → MixedCoeffField d d) (t0 : ℝ) (c_in : MixedCoeffField d d)
    (c : ℝ → MixedCoeffField d d) : ℝ → MixedCoeffField d d :=
  fun t k η => c_in k η + ∫ s in t0..t, regProfileRhsZero ε W f0 s (c s) k η

theorem duhamelMapZero_apply (ε : ℝ) (W : LatticeVec d → ℂ)
    (f0 : (Fin d → ℕ) → MixedCoeffField d d) (t0 : ℝ) (c_in : MixedCoeffField d d)
    (c : ℝ → MixedCoeffField d d) (t : ℝ) (k : LatticeVec d)
    (η : EuclideanSpace ℝ (Fin d)) :
    duhamelMapZero ε W f0 t0 c_in c t k η
      = c_in k η + ∫ s in t0..t, regProfileRhsZero ε W f0 s (c s) k η := rfl

@[simp]
theorem duhamelMapZero_base_time (ε : ℝ) (W : LatticeVec d → ℂ)
    (f0 : (Fin d → ℕ) → MixedCoeffField d d) (t0 : ℝ) (c_in : MixedCoeffField d d)
    (c : ℝ → MixedCoeffField d d) :
    duhamelMapZero ε W f0 t0 c_in c t0 = c_in := by
  funext k η
  rw [duhamelMapZero_apply, intervalIntegral.integral_same, add_zero]

/-! ## Item 24 — the Picard iterates -/

/-- **Item 24 — the Picard iterates of the Duhamel map from `t0`**, seeded at the constant-in-time
datum. -/
def picardIter (ε : ℝ) (W : LatticeVec d → ℂ) (f0 f_in : (Fin d → ℕ) → MixedCoeffField d d)
    (t0 : ℝ) : ℕ → ℝ → (Fin d → ℕ) → MixedCoeffField d d
  | 0 => fun _ => f_in
  | n + 1 => duhamelMap ε W f0 f_in t0 (picardIter ε W f0 f_in t0 n)

@[simp]
theorem picardIter_zero (ε : ℝ) (W : LatticeVec d → ℂ)
    (f0 f_in : (Fin d → ℕ) → MixedCoeffField d d) (t0 : ℝ) :
    picardIter ε W f0 f_in t0 0 = fun _ => f_in := rfl

@[simp]
theorem picardIter_succ (ε : ℝ) (W : LatticeVec d → ℂ)
    (f0 f_in : (Fin d → ℕ) → MixedCoeffField d d) (t0 : ℝ) (n : ℕ) :
    picardIter ε W f0 f_in t0 (n + 1)
      = duhamelMap ε W f0 f_in t0 (picardIter ε W f0 f_in t0 n) := rfl

/-- **The `α = 0` Picard iterates from `t0`**, on the single field.

The base time sits **before** the datum, so that `picardIterZero ε W f0 t0 c_in` is the
partially-applied family the geometric telescope of `Limit/Existence/Local.lean` quantifies over. -/
def picardIterZero (ε : ℝ) (W : LatticeVec d → ℂ)
    (f0 : (Fin d → ℕ) → MixedCoeffField d d) (t0 : ℝ) (c_in : MixedCoeffField d d) :
    ℕ → ℝ → MixedCoeffField d d
  | 0 => fun _ => c_in
  | n + 1 => duhamelMapZero ε W f0 t0 c_in (picardIterZero ε W f0 t0 c_in n)

@[simp]
theorem picardIterZero_zero (ε : ℝ) (W : LatticeVec d → ℂ)
    (f0 : (Fin d → ℕ) → MixedCoeffField d d) (t0 : ℝ) (c_in : MixedCoeffField d d) :
    picardIterZero ε W f0 t0 c_in 0 = fun _ => c_in := rfl

@[simp]
theorem picardIterZero_succ (ε : ℝ) (W : LatticeVec d → ℂ)
    (f0 : (Fin d → ℕ) → MixedCoeffField d d) (t0 : ℝ) (c_in : MixedCoeffField d d) (n : ℕ) :
    picardIterZero ε W f0 t0 c_in (n + 1)
      = duhamelMapZero ε W f0 t0 c_in (picardIterZero ε W f0 t0 c_in n) := rfl

end

end Limit

end LandauDamping
