import Mathlib
import LandauDamping.Base.FieldTrace.PullbackField.ChainRule

/-!
# Linearity of the coordinate and phase-space derivatives, and the `W^{N,∞}_{z,v}` norm axioms

`phaseSupSobolevNorm` (`Base/CoordSobolev.lean`) is an `ℝ≥0∞`-valued functional on the **raw**
type `X d → X d → F`. This module supplies the four facts that turn it into a *norm* on the
subtype of jointly smooth fields — subadditivity, homogeneity, negation-invariance and
positive-definiteness — together with the derivative-level linearity they are read off from.
`RegularizedVP/Concrete/FieldSpace.lean` bundles the result.

## Why every linearity statement here carries a smoothness hypothesis

`coordDerivX j f = fun x => fderiv ℝ f x (coordinateDirection j)` is **total**: `fderiv` returns
the junk value `0` wherever `f` is not differentiable. So

    coordDerivX j (f + g) = coordDerivX j f + coordDerivX j g

is *false* in general — take `f` non-differentiable at `x` and `g := -f`, and the left side is `0`
while the right side is `0 + 0` only by accident of that example; the honest counterexample is
`f` non-differentiable and `g` smooth, where the left side is junk `0` and the right side is
`0 + ∂_j g x ≠ 0`. Consequently the triangle inequality for `phaseSupSobolevNorm` **fails on
non-differentiable elements**, and the carrier of any normed space built from it must require
smoothness. Every statement below therefore hypothesizes `ContDiff ℝ ∞` of the *uncurried*
two-variable function, which is the form the concrete field satisfies (a finite trigonometric
polynomial, by the finite support of `FieldTrace.Pieps`).

## The one operator this file adds, and why

Every derivative in `Base/CoordSobolev.lean` is a directional Fréchet derivative along a fixed
vector. `dirDeriv u g p = fderiv ℝ g p u` names that operator on an arbitrary real normed space,
and `coordDerivX j = dirDeriv (coordinateDirection j)` **by `rfl`**. The gain is that the *same*
operator acts on the phase-space product `X d × X d`, along the two families

    phasePosDir d j = (e_j, 0)   and   phaseVelDir d j = (0, e_j),

so `iteratedPhaseDeriv α β g` — defined by nested one-variable folds with the other variable
frozen — is *equal* to a two-fold `iteratedDirDeriv` applied to `Function.uncurry g`
(`iteratedPhaseDeriv_eq_phaseDirDeriv`). That single identity is what makes the phase-space
linearity a corollary of the one-variable theory instead of a second development: the frozen-slot
derivative of a jointly smooth function is a chain rule through `y ↦ (z, y)`, and after that every
`add`/`smul`/`neg` statement is one application of "a continuous linear map commutes with
`iteratedDirDeriv`".

## What is reused rather than rebuilt

The `C^∞`-preservation and continuous-linear-map-commutation facts for the *coordinate* derivative
are **already landed** and are not re-proved here:

* `FieldTrace.coordDerivX_contDiffInf`, `coordDerivX_iterate_contDiffInf`,
  `foldr_coordDerivX_contDiffInf` (`Base/FieldTrace/FieldBound/Assembly.lean`);
* `FieldTrace.contDiff_iteratedCoordDerivX` (`Base/FieldTrace/PullbackField/ChainRule.lean`);
* `FieldTrace.iteratedCoordDerivX_clm` (`Base/FieldTrace/FieldBound/Assembly.lean`), the
  vector-to-component reduction.

The `dirDeriv`-level versions below are the *generalizations* of the first four to an arbitrary
ambient normed space; they are stated fresh because the landed ones are hard-wired to `X d` and
the phase-space application needs `X d × X d`. Where a landed lemma applies verbatim it is used
(`iteratedCoordDerivX_zero` for the `α = β = 0` projection).

There is one deliberate near-duplicate. `LandauDamping.Limit.iteratedCoordDerivX_add_fun`
(`Limit/Profile/Defs.lean`) is `iteratedDirDeriv_add` at `e := coordinateDirection`, proved by the
same `fst + snd` route. It **cannot be imported here** — `Base/` may not depend on `Limit/` — and
it is not re-stated in the `coordDerivX` spelling, so this file adds no third copy. Register entry
`PROM-P10-coordderiv-linear` records that the P10-layer copies collapse onto
`iteratedDirDeriv_add` when that promotion is taken.

## Promotion status

Domain-agnostic throughout: no `LDParameters`, no field, no lattice, no `ε`. It travels with
`Base/CoordSobolev.lean` under register entries `M-batch` / `M-4-pile`.
-/

open Geometry
open scoped BigOperators ContDiff ENNReal NNReal

namespace CoordSobolev

noncomputable section

/-! ## The directional derivative along a fixed vector -/

section Ambient

variable {E F F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F'] [NormedSpace ℝ F']

/-- The Fréchet derivative of `g : E → F` along the **fixed** vector `u`, `(∂_u g)(p) = Dg(p)·u`.

Regime: every real normed space `E`, every `u`, every `g`. **Total, not partial** — exactly like
`coordDerivX`, of which this is the ambient-space generalization: `fderiv` is the junk value `0`
where `g` is not differentiable, so differentiability is a separate hypothesis wherever it
matters. -/
def dirDeriv (u : E) (g : E → F) : E → F := fun p => fderiv ℝ g p u

theorem dirDeriv_def (u : E) (g : E → F) (p : E) : dirDeriv u g p = fderiv ℝ g p u := rfl

/-- **`coordDerivX` is `dirDeriv` along a coordinate direction**, by `rfl`. This is the identity
that lets the phase-space theory below be read off the one-variable theory. -/
theorem coordDerivX_eq_dirDeriv {d : ℕ} (j : Fin d) (f : X d → F) :
    coordDerivX j f = dirDeriv (coordinateDirection j) f := rfl

/-- `dirDeriv` preserves `C^∞`: differentiate once, then evaluate at the fixed vector `u`, itself
a continuous linear map on the space of operators. The `X d` case is
`FieldTrace.coordDerivX_contDiffInf`. -/
theorem contDiff_dirDeriv (u : E) {g : E → F} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (dirDeriv u g) := by
  have hfd : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
  have hrw : dirDeriv u g = fun p => (ContinuousLinearMap.apply ℝ F u) (fderiv ℝ g p) := by
    funext p; rfl
  rw [hrw]
  exact (ContinuousLinearMap.apply ℝ F u).contDiff.comp hfd

/-- A continuous linear map commutes with one directional derivative, on a differentiable
argument: `∂_u (Φ ∘ g) = Φ ∘ ∂_u g`. -/
theorem dirDeriv_clm (Φ : F →L[ℝ] F') (u : E) {g : E → F} (hg : Differentiable ℝ g) :
    dirDeriv u (fun p => Φ (g p)) = fun p => Φ (dirDeriv u g p) := by
  funext p
  simp only [dirDeriv]
  have h : HasFDerivAt (fun q => Φ (g q)) (Φ.comp (fderiv ℝ g p)) p :=
    Φ.hasFDerivAt.comp p (hg p).hasFDerivAt
  rw [h.fderiv, ContinuousLinearMap.comp_apply]

/-! ## The multi-index iterate along a family of directions -/

/-- `∂_e^α`: apply `dirDeriv (e j)` exactly `α j` times, folded over `List.finRange d`.

The fold order is the **same spelling choice** `iteratedCoordDerivX` makes, and the two agree by
`iteratedCoordDerivX_eq_iteratedDirDeriv`; for smooth arguments the order is immaterial
(Clairaut), but at this definitional level it is part of the definition. -/
def iteratedDirDeriv {d : ℕ} (e : Fin d → E) (α : Fin d → ℕ) (g : E → F) : E → F :=
  (List.finRange d).foldr (fun j h => (dirDeriv (e j))^[α j] h) g

theorem iteratedDirDeriv_def {d : ℕ} (e : Fin d → E) (α : Fin d → ℕ) (g : E → F) :
    iteratedDirDeriv e α g
      = (List.finRange d).foldr (fun j h => (dirDeriv (e j))^[α j] h) g := rfl

/-- **`iteratedCoordDerivX` is `iteratedDirDeriv` along the coordinate frame**, by `rfl`. -/
theorem iteratedCoordDerivX_eq_iteratedDirDeriv {d : ℕ} (α : Fin d → ℕ) (f : X d → F) :
    iteratedCoordDerivX α f = iteratedDirDeriv coordinateDirection α f := rfl

private theorem iterate_dirDeriv_contDiff (u : E) {g : E → F} (hg : ContDiff ℝ ∞ g) (n : ℕ) :
    ContDiff ℝ ∞ ((dirDeriv u)^[n] g) := by
  induction n with
  | zero => simpa using hg
  | succ n ih => rw [Function.iterate_succ_apply']; exact contDiff_dirDeriv u ih

private theorem foldr_dirDeriv_contDiff {d : ℕ} (e : Fin d → E) (α : Fin d → ℕ) {g : E → F}
    (hg : ContDiff ℝ ∞ g) (L : List (Fin d)) :
    ContDiff ℝ ∞ (L.foldr (fun j h => (dirDeriv (e j))^[α j] h) g) := by
  induction L with
  | nil => simpa using hg
  | cons j L ih => rw [List.foldr_cons]; exact iterate_dirDeriv_contDiff (e j) ih (α j)

/-- `∂_e^α` preserves `C^∞`. The `X d` case is `FieldTrace.contDiff_iteratedCoordDerivX`. -/
theorem contDiff_iteratedDirDeriv {d : ℕ} (e : Fin d → E) (α : Fin d → ℕ) {g : E → F}
    (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (iteratedDirDeriv e α g) := by
  rw [iteratedDirDeriv_def]
  exact foldr_dirDeriv_contDiff e α hg (List.finRange d)

private theorem iterate_dirDeriv_clm (Φ : F →L[ℝ] F') (u : E) {g : E → F}
    (hg : ContDiff ℝ ∞ g) (n : ℕ) :
    (dirDeriv u)^[n] (fun p => Φ (g p)) = fun p => Φ ((dirDeriv u)^[n] g p) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact dirDeriv_clm Φ u ((iterate_dirDeriv_contDiff u hg n).differentiable (by simp))

private theorem foldr_dirDeriv_clm (Φ : F →L[ℝ] F') {d : ℕ} (e : Fin d → E) (α : Fin d → ℕ)
    {g : E → F} (hg : ContDiff ℝ ∞ g) (L : List (Fin d)) :
    L.foldr (fun j h => (dirDeriv (e j))^[α j] h) (fun p => Φ (g p))
      = fun p => Φ (L.foldr (fun j h => (dirDeriv (e j))^[α j] h) g p) := by
  induction L with
  | nil => rfl
  | cons j L ih =>
    rw [List.foldr_cons, List.foldr_cons, ih]
    exact iterate_dirDeriv_clm Φ (e j) (foldr_dirDeriv_contDiff e α hg L) (α j)

/-- **The engine of every linearity statement below.** A continuous linear map commutes with
`∂_e^α` on a `C^∞` argument: `∂_e^α (Φ ∘ g) = Φ ∘ ∂_e^α g`. The `X d` case is
`FieldTrace.iteratedCoordDerivX_clm`. -/
theorem iteratedDirDeriv_clm (Φ : F →L[ℝ] F') {d : ℕ} (e : Fin d → E) (α : Fin d → ℕ)
    {g : E → F} (hg : ContDiff ℝ ∞ g) (p : E) :
    iteratedDirDeriv e α (fun q => Φ (g q)) p = Φ (iteratedDirDeriv e α g p) := by
  rw [iteratedDirDeriv_def, iteratedDirDeriv_def]
  exact congrFun (foldr_dirDeriv_clm Φ e α hg (List.finRange d)) p

/-- **`∂_e^α` is additive**, both summands `C^∞`. Route: `iteratedDirDeriv_clm` at
`fst + snd : F × F →L[ℝ] F` applied to the paired function `p ↦ (g p, h p)`; the two projections
recover the individual derivative families.

`LandauDamping.Limit.iteratedCoordDerivX_add_fun` is this statement at `e := coordinateDirection`,
one dependency layer up and hence not importable here. -/
theorem iteratedDirDeriv_add {d : ℕ} (e : Fin d → E) (α : Fin d → ℕ) {g h : E → F}
    (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) (p : E) :
    iteratedDirDeriv e α (fun q => g q + h q) p
      = iteratedDirDeriv e α g p + iteratedDirDeriv e α h p := by
  have hpair : ContDiff ℝ ∞ (fun q : E => (g q, h q)) := hg.prodMk hh
  have hfst : (iteratedDirDeriv e α (fun q : E => (g q, h q)) p).1
      = iteratedDirDeriv e α g p :=
    (iteratedDirDeriv_clm (ContinuousLinearMap.fst ℝ F F) e α hpair p).symm
  have hsnd : (iteratedDirDeriv e α (fun q : E => (g q, h q)) p).2
      = iteratedDirDeriv e α h p :=
    (iteratedDirDeriv_clm (ContinuousLinearMap.snd ℝ F F) e α hpair p).symm
  have hsum := iteratedDirDeriv_clm
    (ContinuousLinearMap.fst ℝ F F + ContinuousLinearMap.snd ℝ F F) e α hpair p
  calc iteratedDirDeriv e α (fun q : E => g q + h q) p
      = (iteratedDirDeriv e α (fun q : E => (g q, h q)) p).1
          + (iteratedDirDeriv e α (fun q : E => (g q, h q)) p).2 := hsum
    _ = iteratedDirDeriv e α g p + iteratedDirDeriv e α h p := by rw [hfst, hsnd]

/-- **`∂_e^α` commutes with negation**, on a `C^∞` argument: `iteratedDirDeriv_clm` at
`-id`. -/
theorem iteratedDirDeriv_neg {d : ℕ} (e : Fin d → E) (α : Fin d → ℕ) {g : E → F}
    (hg : ContDiff ℝ ∞ g) (p : E) :
    iteratedDirDeriv e α (fun q => -g q) p = -iteratedDirDeriv e α g p :=
  iteratedDirDeriv_clm (-ContinuousLinearMap.id ℝ F) e α hg p

/-- **`∂_e^α` kills the zero function.** Unconditional: `iteratedDirDeriv_clm` at the zero map,
whose argument `fun _ => 0` is `C^∞`. -/
theorem iteratedDirDeriv_zero {d : ℕ} (e : Fin d → E) (α : Fin d → ℕ) (p : E) :
    iteratedDirDeriv e α (fun _ : E => (0 : F)) p = 0 :=
  iteratedDirDeriv_clm (0 : F →L[ℝ] F) e α (contDiff_const (c := (0 : F))) p

end Ambient

/-! ## A complex scalar passes through `∂_e^α`

`dirDeriv` differentiates over `ℝ`, but multiplication by a complex scalar is still an
`ℝ`-continuous-linear map whenever the target is a `ℂ`-normed space, so `iteratedDirDeriv_clm` at
`c • id` gives `ℂ`-homogeneity with no extra work. The two instance hypotheses
(`NormedSpace ℂ F`, `SMulCommClass ℝ ℂ F`) both hold for the concrete target `Fin d → ℂ`. -/

section ComplexScalars

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [SMulCommClass ℝ ℂ F]

/-- **`∂_e^α` is `ℂ`-homogeneous** on a `C^∞` argument. -/
theorem iteratedDirDeriv_complex_smul {d : ℕ} (e : Fin d → E) (α : Fin d → ℕ) (c : ℂ)
    {g : E → F} (hg : ContDiff ℝ ∞ g) (p : E) :
    iteratedDirDeriv e α (fun q => c • g q) p = c • iteratedDirDeriv e α g p :=
  iteratedDirDeriv_clm (c • ContinuousLinearMap.id ℝ F) e α hg p

end ComplexScalars

/-! ## Freezing one slot of a product: the chain rule through `y ↦ (z, y)` -/

section Slice

variable {E₁ E₂ F : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Differentiating the **second-slot slice** `y ↦ G(z, y)` along `u` is differentiating `G`
along `(0, u)`: the slice map is affine with derivative `ContinuousLinearMap.inr`, so this is one
`HasFDerivAt.comp`. Needs `G` differentiable — the junk value of `fderiv` does not respect
composition. -/
theorem dirDeriv_snd_slice {G : E₁ × E₂ → F} (hG : Differentiable ℝ G) (z : E₁) (u : E₂) :
    dirDeriv u (fun y : E₂ => G (z, y)) = fun y : E₂ => dirDeriv ((0 : E₁), u) G (z, y) := by
  funext y
  simp only [dirDeriv]
  have h1 : HasFDerivAt (fun w : E₂ => ((z, w) : E₁ × E₂))
      ((0 : E₂ →L[ℝ] E₁).prod (ContinuousLinearMap.id ℝ E₂)) y :=
    (hasFDerivAt_const z y).prodMk (hasFDerivAt_id y)
  have h : HasFDerivAt (fun w : E₂ => G (z, w))
      ((fderiv ℝ G (z, y)).comp ((0 : E₂ →L[ℝ] E₁).prod (ContinuousLinearMap.id ℝ E₂))) y :=
    (hG (z, y)).hasFDerivAt.comp y h1
  rw [h.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.zero_apply, ContinuousLinearMap.id_apply]

/-- Differentiating the **first-slot slice** `x ↦ G(x, v)` along `u` is differentiating `G` along
`(u, 0)`. The mirror of `dirDeriv_snd_slice`. -/
theorem dirDeriv_fst_slice {G : E₁ × E₂ → F} (hG : Differentiable ℝ G) (v : E₂) (u : E₁) :
    dirDeriv u (fun x : E₁ => G (x, v)) = fun x : E₁ => dirDeriv (u, (0 : E₂)) G (x, v) := by
  funext x
  simp only [dirDeriv]
  have h1 : HasFDerivAt (fun w : E₁ => ((w, v) : E₁ × E₂))
      ((ContinuousLinearMap.id ℝ E₁).prod (0 : E₁ →L[ℝ] E₂)) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const v x)
  have h : HasFDerivAt (fun w : E₁ => G (w, v))
      ((fderiv ℝ G (x, v)).comp ((ContinuousLinearMap.id ℝ E₁).prod (0 : E₁ →L[ℝ] E₂))) x :=
    (hG (x, v)).hasFDerivAt.comp x h1
  rw [h.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.zero_apply, ContinuousLinearMap.id_apply]

private theorem iterate_dirDeriv_snd_slice {G : E₁ × E₂ → F} (hG : ContDiff ℝ ∞ G)
    (z : E₁) (u : E₂) (n : ℕ) :
    (dirDeriv u)^[n] (fun y : E₂ => G (z, y))
      = fun y : E₂ => (dirDeriv ((0 : E₁), u))^[n] G (z, y) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact dirDeriv_snd_slice
      ((iterate_dirDeriv_contDiff ((0 : E₁), u) hG n).differentiable (by simp)) z u

private theorem iterate_dirDeriv_fst_slice {G : E₁ × E₂ → F} (hG : ContDiff ℝ ∞ G)
    (v : E₂) (u : E₁) (n : ℕ) :
    (dirDeriv u)^[n] (fun x : E₁ => G (x, v))
      = fun x : E₁ => (dirDeriv (u, (0 : E₂)))^[n] G (x, v) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact dirDeriv_fst_slice
      ((iterate_dirDeriv_contDiff (u, (0 : E₂)) hG n).differentiable (by simp)) v u

private theorem foldr_dirDeriv_snd_slice {d : ℕ} (e : Fin d → E₂) (β : Fin d → ℕ)
    {G : E₁ × E₂ → F} (hG : ContDiff ℝ ∞ G) (z : E₁) (L : List (Fin d)) :
    L.foldr (fun j h => (dirDeriv (e j))^[β j] h) (fun y : E₂ => G (z, y))
      = fun y : E₂ =>
          L.foldr (fun j h => (dirDeriv ((0 : E₁), e j))^[β j] h) G (z, y) := by
  induction L with
  | nil => rfl
  | cons j L ih =>
    rw [List.foldr_cons, List.foldr_cons, ih]
    exact iterate_dirDeriv_snd_slice
      (foldr_dirDeriv_contDiff (fun i => ((0 : E₁), e i)) β hG L) z (e j) (β j)

private theorem foldr_dirDeriv_fst_slice {d : ℕ} (e : Fin d → E₁) (α : Fin d → ℕ)
    {G : E₁ × E₂ → F} (hG : ContDiff ℝ ∞ G) (v : E₂) (L : List (Fin d)) :
    L.foldr (fun j h => (dirDeriv (e j))^[α j] h) (fun x : E₁ => G (x, v))
      = fun x : E₁ =>
          L.foldr (fun j h => (dirDeriv (e j, (0 : E₂)))^[α j] h) G (x, v) := by
  induction L with
  | nil => rfl
  | cons j L ih =>
    rw [List.foldr_cons, List.foldr_cons, ih]
    exact iterate_dirDeriv_fst_slice
      (foldr_dirDeriv_contDiff (fun i => (e i, (0 : E₂))) α hG L) v (e j) (α j)

/-- **The multi-index second-slot slice identity**: `∂_e^β [y ↦ G(z,y)] (w) = ∂_{(0,e)}^β G (z,w)`
for jointly `C^∞` `G`. This is the fact that makes the velocity half of `iteratedPhaseDeriv` a
derivative of the *uncurried* field. -/
theorem iteratedDirDeriv_snd_slice {d : ℕ} (e : Fin d → E₂) (β : Fin d → ℕ)
    {G : E₁ × E₂ → F} (hG : ContDiff ℝ ∞ G) (z : E₁) (w : E₂) :
    iteratedDirDeriv e β (fun y : E₂ => G (z, y)) w
      = iteratedDirDeriv (fun j => ((0 : E₁), e j)) β G (z, w) := by
  rw [iteratedDirDeriv_def, iteratedDirDeriv_def]
  exact congrFun (foldr_dirDeriv_snd_slice e β hG z (List.finRange d)) w

/-- **The multi-index first-slot slice identity**, mirror of `iteratedDirDeriv_snd_slice`. -/
theorem iteratedDirDeriv_fst_slice {d : ℕ} (e : Fin d → E₁) (α : Fin d → ℕ)
    {G : E₁ × E₂ → F} (hG : ContDiff ℝ ∞ G) (v : E₂) (x : E₁) :
    iteratedDirDeriv e α (fun y : E₁ => G (y, v)) x
      = iteratedDirDeriv (fun j => (e j, (0 : E₂))) α G (x, v) := by
  rw [iteratedDirDeriv_def, iteratedDirDeriv_def]
  exact congrFun (foldr_dirDeriv_fst_slice e α hG v (List.finRange d)) x

end Slice

/-! ## The phase-space derivative as a derivative of the uncurried field -/

section Phase

variable {d : ℕ} {F F' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F']

/-- The `j`-th **position** direction, read in the phase-space product `X d × X d`. -/
def phasePosDir (d : ℕ) (j : Fin d) : X d × X d := (coordinateDirection j, 0)

/-- The `j`-th **velocity** direction, read in the phase-space product `X d × X d`. -/
def phaseVelDir (d : ℕ) (j : Fin d) : X d × X d := (0, coordinateDirection j)

/-- `∂_z^α ∂_v^β` acting on a function of the phase-space product: the velocity fold first, then
the position fold, matching `iteratedPhaseDeriv`'s order. -/
def phaseDirDeriv (α β : Fin d → ℕ) (G : X d × X d → F) : X d × X d → F :=
  iteratedDirDeriv (phasePosDir d) α (iteratedDirDeriv (phaseVelDir d) β G)

theorem phaseDirDeriv_def (α β : Fin d → ℕ) (G : X d × X d → F) :
    phaseDirDeriv α β G
      = iteratedDirDeriv (phasePosDir d) α (iteratedDirDeriv (phaseVelDir d) β G) := rfl

/-- `phaseDirDeriv` preserves `C^∞`, being a composite of two `iteratedDirDeriv`s. -/
theorem contDiff_phaseDirDeriv (α β : Fin d → ℕ) {G : X d × X d → F} (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (phaseDirDeriv α β G) :=
  contDiff_iteratedDirDeriv _ α (contDiff_iteratedDirDeriv _ β hG)

/-- A continuous linear map commutes with `phaseDirDeriv` on a `C^∞` argument: two applications of
`iteratedDirDeriv_clm`. -/
theorem phaseDirDeriv_clm (Φ : F →L[ℝ] F') (α β : Fin d → ℕ) {G : X d × X d → F}
    (hG : ContDiff ℝ ∞ G) (p : X d × X d) :
    phaseDirDeriv α β (fun q => Φ (G q)) p = Φ (phaseDirDeriv α β G p) := by
  rw [phaseDirDeriv_def, phaseDirDeriv_def]
  have hinner : iteratedDirDeriv (phaseVelDir d) β (fun q => Φ (G q))
      = fun q => Φ (iteratedDirDeriv (phaseVelDir d) β G q) :=
    funext (iteratedDirDeriv_clm Φ (phaseVelDir d) β hG)
  rw [hinner]
  exact iteratedDirDeriv_clm Φ (phasePosDir d) α (contDiff_iteratedDirDeriv _ β hG) p

/-- **`iteratedPhaseDeriv` is a `phaseDirDeriv` of the uncurried field.** The one identity this
module is organized around: the nested one-variable folds with the other slot frozen coincide, on
a jointly `C^∞` field, with the two-fold directional derivative on `X d × X d`. -/
theorem iteratedPhaseDeriv_eq_phaseDirDeriv (α β : Fin d → ℕ) {g : X d → X d → F}
    (hg : ContDiff ℝ ∞ (Function.uncurry g)) (z v : X d) :
    iteratedPhaseDeriv α β g z v = phaseDirDeriv α β (Function.uncurry g) (z, v) := by
  have hinner : (fun z' : X d => iteratedCoordDerivX β (g z') v)
      = fun z' : X d => iteratedDirDeriv (phaseVelDir d) β (Function.uncurry g) (z', v) := by
    funext z'
    exact iteratedDirDeriv_snd_slice coordinateDirection β hg z' v
  rw [iteratedPhaseDeriv_def, hinner]
  exact iteratedDirDeriv_fst_slice coordinateDirection α
    (contDiff_iteratedDirDeriv (phaseVelDir d) β hg) v z

/-- **`∂_z^α∂_v^β` is additive** on jointly `C^∞` fields. -/
theorem phaseDirDeriv_add (α β : Fin d → ℕ) {G H : X d × X d → F}
    (hG : ContDiff ℝ ∞ G) (hH : ContDiff ℝ ∞ H) (p : X d × X d) :
    phaseDirDeriv α β (fun q => G q + H q) p = phaseDirDeriv α β G p + phaseDirDeriv α β H p := by
  have hpair : ContDiff ℝ ∞ (fun q : X d × X d => (G q, H q)) := hG.prodMk hH
  have hfst : (phaseDirDeriv α β (fun q : X d × X d => (G q, H q)) p).1
      = phaseDirDeriv α β G p :=
    (phaseDirDeriv_clm (ContinuousLinearMap.fst ℝ F F) α β hpair p).symm
  have hsnd : (phaseDirDeriv α β (fun q : X d × X d => (G q, H q)) p).2
      = phaseDirDeriv α β H p :=
    (phaseDirDeriv_clm (ContinuousLinearMap.snd ℝ F F) α β hpair p).symm
  have hsum := phaseDirDeriv_clm
    (ContinuousLinearMap.fst ℝ F F + ContinuousLinearMap.snd ℝ F F) α β hpair p
  calc phaseDirDeriv α β (fun q : X d × X d => G q + H q) p
      = (phaseDirDeriv α β (fun q : X d × X d => (G q, H q)) p).1
          + (phaseDirDeriv α β (fun q : X d × X d => (G q, H q)) p).2 := hsum
    _ = phaseDirDeriv α β G p + phaseDirDeriv α β H p := by rw [hfst, hsnd]

/-- **`∂_z^α∂_v^β` commutes with negation** on a jointly `C^∞` field. -/
theorem phaseDirDeriv_neg (α β : Fin d → ℕ) {G : X d × X d → F} (hG : ContDiff ℝ ∞ G)
    (p : X d × X d) : phaseDirDeriv α β (fun q => -G q) p = -phaseDirDeriv α β G p :=
  phaseDirDeriv_clm (-ContinuousLinearMap.id ℝ F) α β hG p

/-- **`∂_z^α∂_v^β` kills the zero field.** Unconditional. -/
theorem phaseDirDeriv_zero (α β : Fin d → ℕ) (p : X d × X d) :
    phaseDirDeriv α β (fun _ : X d × X d => (0 : F)) p = 0 :=
  phaseDirDeriv_clm (0 : F →L[ℝ] F) α β (contDiff_const (c := (0 : F))) p

/-- `∂_z^0∂_v^0 g = g`: two applications of `iteratedCoordDerivX_zero`. Unconditional — no
derivative is taken. -/
theorem iteratedPhaseDeriv_zero_zero (g : X d → X d → F) (z v : X d) :
    iteratedPhaseDeriv (fun _ => 0) (fun _ => 0) g z v = g z v := by
  have h1 := iteratedCoordDerivX_zero
    (fun z' : X d => iteratedCoordDerivX (fun _ => 0) (g z') v)
  have h2 := iteratedCoordDerivX_zero (g z)
  calc iteratedPhaseDeriv (fun _ => 0) (fun _ => 0) g z v
      = iteratedCoordDerivX (fun _ => (0 : ℕ)) (g z) v := congrFun h1 z
    _ = g z v := congrFun h2 v

/-- **`∂_z^α∂_v^β` is additive on jointly smooth fields.** The uncurried sum is the sum of the
uncurried summands, so this is `phaseDirDeriv_add` transported through
`iteratedPhaseDeriv_eq_phaseDirDeriv`. -/
theorem iteratedPhaseDeriv_add (α β : Fin d → ℕ) {g h : X d → X d → F}
    (hg : ContDiff ℝ ∞ (Function.uncurry g)) (hh : ContDiff ℝ ∞ (Function.uncurry h))
    (z v : X d) :
    iteratedPhaseDeriv α β (g + h) z v
      = iteratedPhaseDeriv α β g z v + iteratedPhaseDeriv α β h z v := by
  have huc : Function.uncurry (g + h)
      = fun p : X d × X d => Function.uncurry g p + Function.uncurry h p := rfl
  have hsum : ContDiff ℝ ∞ (Function.uncurry (g + h)) := by rw [huc]; exact hg.add hh
  rw [iteratedPhaseDeriv_eq_phaseDirDeriv α β hsum z v,
    iteratedPhaseDeriv_eq_phaseDirDeriv α β hg z v,
    iteratedPhaseDeriv_eq_phaseDirDeriv α β hh z v, huc]
  exact phaseDirDeriv_add α β hg hh (z, v)

/-- **`∂_z^α∂_v^β` commutes with negation on a jointly smooth field.** -/
theorem iteratedPhaseDeriv_neg (α β : Fin d → ℕ) {g : X d → X d → F}
    (hg : ContDiff ℝ ∞ (Function.uncurry g)) (z v : X d) :
    iteratedPhaseDeriv α β (-g) z v = -iteratedPhaseDeriv α β g z v := by
  have huc : Function.uncurry (-g) = fun p : X d × X d => -Function.uncurry g p := rfl
  have hneg : ContDiff ℝ ∞ (Function.uncurry (-g)) := by rw [huc]; exact hg.neg
  rw [iteratedPhaseDeriv_eq_phaseDirDeriv α β hneg z v,
    iteratedPhaseDeriv_eq_phaseDirDeriv α β hg z v, huc]
  exact phaseDirDeriv_neg α β hg (z, v)

/-- **`∂_z^α∂_v^β` kills the zero field.** Unconditional. -/
theorem iteratedPhaseDeriv_zero_fun (α β : Fin d → ℕ) :
    iteratedPhaseDeriv α β (0 : X d → X d → F) = 0 := by
  funext z v
  have huc : Function.uncurry (0 : X d → X d → F) = fun _ : X d × X d => (0 : F) := rfl
  have hz : ContDiff ℝ ∞ (Function.uncurry (0 : X d → X d → F)) := by
    rw [huc]; exact contDiff_const
  rw [iteratedPhaseDeriv_eq_phaseDirDeriv α β hz z v, huc, phaseDirDeriv_zero]
  rfl

end Phase

/-! ## `ℂ`-homogeneity of the phase-space derivative -/

section PhaseComplex

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [SMulCommClass ℝ ℂ F]

/-- **`∂_z^α∂_v^β` is `ℂ`-homogeneous** on a jointly `C^∞` field: `phaseDirDeriv_clm` at
`c • id`. -/
theorem phaseDirDeriv_complex_smul (α β : Fin d → ℕ) (c : ℂ) {G : X d × X d → F}
    (hG : ContDiff ℝ ∞ G) (p : X d × X d) :
    phaseDirDeriv α β (fun q => c • G q) p = c • phaseDirDeriv α β G p :=
  phaseDirDeriv_clm (c • ContinuousLinearMap.id ℝ F) α β hG p

/-- **`∂_z^α∂_v^β` is `ℂ`-homogeneous on a jointly smooth field.** -/
theorem iteratedPhaseDeriv_complex_smul (α β : Fin d → ℕ) (c : ℂ) {g : X d → X d → F}
    (hg : ContDiff ℝ ∞ (Function.uncurry g)) (z v : X d) :
    iteratedPhaseDeriv α β (c • g) z v = c • iteratedPhaseDeriv α β g z v := by
  have huc : Function.uncurry (c • g)
      = fun p : X d × X d => c • Function.uncurry g p := rfl
  have hsm : ContDiff ℝ ∞ (Function.uncurry (c • g)) := by rw [huc]; exact hg.const_smul c
  rw [iteratedPhaseDeriv_eq_phaseDirDeriv α β hsm z v,
    iteratedPhaseDeriv_eq_phaseDirDeriv α β hg z v, huc]
  exact phaseDirDeriv_complex_smul α β c hg (z, v)

end PhaseComplex

/-! ## The `W^{N,∞}_{z,v}` norm axioms

Four statements, in `ℝ≥0∞`. Three of them need joint smoothness (see the module header); the
positive-definiteness projection `apply_le_phaseSupSobolevNorm` needs none, because it takes no
derivative. -/

section Norm

variable {d N : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **The value of the field itself is bounded by its `W^{N,∞}_{z,v}` norm.** This is
`le_phaseSupSobolevNorm` at `α = β = 0`, and it needs **no** smoothness — it is what makes the
norm positive-definite, and the only projection `RegularizedVP.PhaseSupW.norm_apply_le` uses. -/
theorem apply_le_phaseSupSobolevNorm (g : X d → X d → F) (z v : X d) :
    (‖g z v‖₊ : ℝ≥0∞) ≤ phaseSupSobolevNorm N g := by
  have hdeg : (∑ _i : Fin d, (0 : ℕ)) + (∑ _i : Fin d, (0 : ℕ)) ≤ N := by simp
  have h := le_phaseSupSobolevNorm (N := N) g hdeg z v
  rwa [iteratedPhaseDeriv_zero_zero g z v] at h

/-- **The zero field has zero `W^{N,∞}_{z,v}` norm.** Unconditional. -/
theorem phaseSupSobolevNorm_zero : phaseSupSobolevNorm N (0 : X d → X d → F) = 0 := by
  refine le_antisymm ?_ zero_le
  rw [phaseSupSobolevNorm_def]
  refine iSup_le fun α => iSup_le fun β => iSup_le fun _ => iSup_le fun z => iSup_le fun v => ?_
  rw [iteratedPhaseDeriv_zero_fun α β]
  simp

/-- **Positive-definiteness of `W^{N,∞}_{z,v}`.** No smoothness needed in either direction:
the forward implication reads the `α = β = 0` term of the supremum, the reverse is
`phaseSupSobolevNorm_zero`. -/
theorem phaseSupSobolevNorm_eq_zero_iff (g : X d → X d → F) :
    phaseSupSobolevNorm N g = 0 ↔ g = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h]; exact phaseSupSobolevNorm_zero⟩
  funext z v
  have hle := apply_le_phaseSupSobolevNorm (N := N) g z v
  rw [h, nonpos_iff_eq_zero, ENNReal.coe_eq_zero, nnnorm_eq_zero] at hle
  simpa using hle

/-- **The triangle inequality for `W^{N,∞}_{z,v}`, on jointly smooth fields.** Both smoothness
hypotheses are essential: without them `iteratedPhaseDeriv` is not additive and the inequality is
false (module header). -/
theorem phaseSupSobolevNorm_add_le {g h : X d → X d → F}
    (hg : ContDiff ℝ ∞ (Function.uncurry g)) (hh : ContDiff ℝ ∞ (Function.uncurry h)) :
    phaseSupSobolevNorm N (g + h) ≤ phaseSupSobolevNorm N g + phaseSupSobolevNorm N h := by
  rw [phaseSupSobolevNorm_def]
  refine iSup_le fun α => iSup_le fun β => iSup_le fun hαβ =>
    iSup_le fun z => iSup_le fun v => ?_
  rw [iteratedPhaseDeriv_add α β hg hh z v]
  calc ((‖iteratedPhaseDeriv α β g z v + iteratedPhaseDeriv α β h z v‖₊ : ℝ≥0∞))
      ≤ ((‖iteratedPhaseDeriv α β g z v‖₊ : ℝ≥0∞) + (‖iteratedPhaseDeriv α β h z v‖₊ : ℝ≥0∞)) := by
        rw [← ENNReal.coe_add]
        exact ENNReal.coe_le_coe.mpr (nnnorm_add_le _ _)
    _ ≤ phaseSupSobolevNorm N g + phaseSupSobolevNorm N h :=
        add_le_add (le_phaseSupSobolevNorm g hαβ z v) (le_phaseSupSobolevNorm h hαβ z v)

/-- **`W^{N,∞}_{z,v}` is negation-invariant**, on a jointly smooth field. -/
theorem phaseSupSobolevNorm_neg {g : X d → X d → F}
    (hg : ContDiff ℝ ∞ (Function.uncurry g)) :
    phaseSupSobolevNorm N (-g) = phaseSupSobolevNorm N g := by
  have hpt : ∀ (α β : Fin d → ℕ) (z v : X d),
      ((‖iteratedPhaseDeriv α β (-g) z v‖₊ : ℝ≥0∞))
        = ((‖iteratedPhaseDeriv α β g z v‖₊ : ℝ≥0∞)) := by
    intro α β z v
    rw [iteratedPhaseDeriv_neg α β hg z v, nnnorm_neg]
  rw [phaseSupSobolevNorm_def, phaseSupSobolevNorm_def]
  simp only [hpt]

end Norm

section NormComplex

variable {d N : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [SMulCommClass ℝ ℂ F]

/-- **`W^{N,∞}_{z,v}` is absolutely homogeneous over `ℂ`**, on a jointly smooth field — an
*equality*, which is what the `NormedSpace ℂ` instance of `RegularizedVP.PhaseSupW` needs.

The `ℝ≥0∞` bookkeeping is `ENNReal.mul_iSup`, which needs no side condition: multiplication
distributes over an arbitrary supremum in `ℝ≥0∞`, empty index and `⊤` factor included. -/
theorem phaseSupSobolevNorm_complex_smul (c : ℂ) {g : X d → X d → F}
    (hg : ContDiff ℝ ∞ (Function.uncurry g)) :
    phaseSupSobolevNorm N (c • g) = (‖c‖₊ : ℝ≥0∞) * phaseSupSobolevNorm N g := by
  have hpt : ∀ (α β : Fin d → ℕ) (z v : X d),
      ((‖iteratedPhaseDeriv α β (c • g) z v‖₊ : ℝ≥0∞))
        = (‖c‖₊ : ℝ≥0∞) * ((‖iteratedPhaseDeriv α β g z v‖₊ : ℝ≥0∞)) := by
    intro α β z v
    rw [iteratedPhaseDeriv_complex_smul α β c hg z v, nnnorm_smul, ENNReal.coe_mul]
  rw [phaseSupSobolevNorm_def, phaseSupSobolevNorm_def]
  simp only [hpt, ENNReal.mul_iSup]

end NormComplex

end

end CoordSobolev
