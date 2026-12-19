import Mathlib
import AnalysisBase.Geometry.Euclidean
import LandauDamping.Base.MultiIndex

/-!
# Coordinate derivatives and Sobolev/sup norms on `X d` -- quarantined D1 promotion candidate

The **D11** norm layer of the P00A field-trace packet, together with the coordinate
calculus every one of those norms is built from, and the **D10** free-transport shifted
derivative that shares its convention:

    coordDerivX → iteratedCoordDerivX → iteratedPhaseDeriv
                       ↓                       ↓
      etaSobolevNorm, supSobolevNorm      phaseSupSobolevNorm
                       ↓
      shiftedVelocityDeriv → shiftedDivergence

Definitions and their cheap structural facts only -- one `∂^0 = id` computation and the two
`≤ iSup` projections. No estimates: the sup-norm comparison `phaseSupSobolevNorm ≤
max(1,T^N) • supSobolevNorm` (`L7`) and the finiteness of either norm are downstream.

## Why this is here and not in `AnalysisBase`

Decision **D1** sends content that bucket C needs but `AnalysisBase` has not rebuilt into
`LandauDamping/Base/**` rather than blocking on a cross-repository round trip.

**This one *is* a promotion candidate**, and unlike `Base/FieldTrace/Defs.lean` it passes
the test outright: every declaration here mentions only `X d`, `coordinateDirection`,
`multiIndexLeDeg` and Mathlib. There is no `LDParameters`, no echo, no Vlasov-Poisson, no
`ε`-regularizer, no lattice -- this is coordinate calculus on `Fin d → ℝ` and three norms
built from it, and it would read the same in any PDE development. The Phase-4 staging plan
§5 lists "`Defs`'s coordinate-derivative and Sobolev-norm scaffolding" as a promotion
candidate; this module is that scaffolding, separated out so the claim is checkable rather
than aspirational.

**Promotion is batched, by decision at the Stage-5 gate.** It moves to `AnalysisBase`
together with `LandauDamping/Base/MultiIndex.lean` and
`LandauDamping/Base/CountableMinkowskiL2.lean` in one cross-repository round trip, not
three. Until then it lives here; nothing about it is specific to this repo, so promote it
as-is.

## Two deviations from the Stage-5 blueprint, both deliberate

The blueprint named this module `LandauDamping/Base/FieldTrace/Derivatives.lean` in
namespace `FieldTrace`. Both were changed on writing, for the same reason:

* **Path.** Filing a module that mentions no field-trace object *under* `Base/FieldTrace/`
  would contradict the promotion verdict the split exists to express. It sits at
  `Base/CoordSobolev.lean`, beside `Base/MultiIndex.lean`, which got this call in Stage 4.
* **Namespace `CoordSobolev`, not `FieldTrace`.** Keeping domain-agnostic coordinate
  calculus behind a field-trace name is exactly what hides reusable content -- the call
  `multiIndexLeDeg` got in Stage 4 and the countable-`L²` Minkowski toolkit got in Stage 3
  slice 2. Downstream `FieldTrace` modules pay one `open CoordSobolev` line each.

## Migration notes

* **The coordinate direction is `Geometry.coordinateDirection`, not an inline
  `Pi.single j 1`.** Same term -- `coordinateDirection j` is *defined* as `Pi.single j 1`,
  so every `_def` lemma below still holds by `rfl` and states the source's spelling
  verbatim. Re-pointing buys `norm_coordinateDirection` (`‖e j‖ = 1` for the sup norm of
  `X d`, an *equality*), which the downstream chain-rule bounds want.
* **`X d` is `AnalysisBase.Geometry.X d`**, which is the source's `PDEGeometry.X d` on the
  nose: `Fin d → ℝ` with the **sup (Pi) norm**, not the Euclidean norm. No re-typing was
  needed here, unlike the velocity-frequency slot of `Base/FieldTrace/Defs.lean`. The
  `X d` / `EuclideanSpace` seam that the Stage-5 blueprint flags as the block's main risk
  is downstream of this module, in `FiberSobolev`; nothing here touches it.
* **`multiIndexLeDeg` is `MultiIndex.multiIndexLeDeg`** from Stage 4, not re-declared.
* **`shiftedVelocityDeriv` is defined through `coordDerivX`** rather than with two inline
  `fderiv`s as in the source. Definitionally equal, so `shiftedVelocityDeriv_def` states
  the source's `fderiv` form and is still `rfl`; the gain is that every derivative in this
  module goes through one convention, which is the property a reader has to check.

## Checked, and *not* base coverage

`AnalysisBase.HarmonicAnalysis.Cylinder.SourceNormalized.EtaDeriv` has an `etaSobolevSq`,
and the name invites the conclusion that `etaSobolevNormSq` is already covered. **It is a
different object.** The base's is `∑_{N ≤ m} ∑_{|j| = N} ∑'_k ∫ |∂_η^j a(k,η)|²` -- summed
over the *lattice*, indexed by derivative *words* `Fin N → Fin n`, and taking Schwartz-valued
coefficient families; ours is a single-fiber, multi-index-indexed norm of one
`g : X d → ℂ`. Recorded because this is the third near-miss of Phase 4 (after `etaFreqSq`
and `weightedMixedCoeffSquare`), and the discipline that catches them is to open the
candidate rather than match its name.

## Provenance

Migrated from `PDE/HarmonicAnalysis/FieldTrace/Defs.lean` (lines 273-303 for D10, 346-390
and 406-478 for D11) at TestProject tag `phase4-reference` (`d806e17`); the file is
byte-identical to `phase4-volterra-split` (`adf5841`), which Stage 4 cited for the same
module. All 23 declarations carried over under their own names, in source order except that
D10 follows D11 here so that `coordDerivX` precedes its use; statements verbatim modulo the
`coordinateDirection` re-pointing. `multiIndexLeDeg` and `mem_multiIndexLeDeg` (source lines
393-404) went to `Base/MultiIndex.lean` in Stage 4 and are not repeated.
-/

open MeasureTheory
open Geometry
open MultiIndex
open scoped BigOperators ENNReal NNReal

namespace CoordSobolev

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ## The coordinate derivative and its multi-index iterates -/

/-- Partial derivative of `f : X d → F` along the `j`-th coordinate direction,
`∂_{x_j} f = D f · e_j` with `e_j = coordinateDirection j = Pi.single j 1`.

Regime: every `d`, `j` and `f`. **Total, not partial**: `fderiv` is junk (`0`) where `f` is
not differentiable, so this is a definition and differentiability is a separate hypothesis
wherever it matters. -/
noncomputable def coordDerivX {d : ℕ} (j : Fin d) (f : X d → F) : X d → F :=
  fun x => fderiv ℝ f x (coordinateDirection j)

/-- Unfolding lemma, stating the source's spelling `Pi.single j 1` of the coordinate
direction; it is `coordinateDirection j` by definition. -/
theorem coordDerivX_def {d : ℕ} (j : Fin d) (f : X d → F) (x : X d) :
    coordDerivX j f x = fderiv ℝ f x (Pi.single j (1 : ℝ)) :=
  rfl

/-- The multi-index coordinate derivative `∂_x^α f`: apply `coordDerivX j` exactly `α j`
times, folded over `List.finRange d`.

Regime: every `α` and `f`. The fold order is a **fixed spelling choice** -- for smooth `f`
the result is independent of it (Clairaut, proved downstream in `PullbackField`), but at
this definitional level the order is part of the definition and every lemma below respects
it. -/
noncomputable def iteratedCoordDerivX {d : ℕ} (α : Fin d → ℕ) (f : X d → F) : X d → F :=
  (List.finRange d).foldr (fun j g => (coordDerivX j)^[α j] g) f

theorem iteratedCoordDerivX_def {d : ℕ} (α : Fin d → ℕ) (f : X d → F) :
    iteratedCoordDerivX α f
      = (List.finRange d).foldr (fun j g => (coordDerivX j)^[α j] g) f :=
  rfl

/-- `∂_x^0 f = f`: the zero multi-index leaves `f` unchanged, each fold step being a
zero-fold iterate. Unconditional -- no differentiability needed, since no derivative is
taken. -/
theorem iteratedCoordDerivX_zero {d : ℕ} (f : X d → F) :
    iteratedCoordDerivX (fun _ => 0) f = f := by
  unfold iteratedCoordDerivX
  induction (List.finRange d) with
  | nil => rfl
  | cons j l ih =>
    simp only [List.foldr_cons, Function.iterate_zero_apply]
    exact ih

/-- The mixed phase-space derivative `∂_z^α ∂_v^β g` of a field `g(z,v)`: differentiate `β`
times in the velocity slot, then `α` times in the position slot.

Regime: every `α`, `β` and `g`. The **order matters definitionally** (velocity first, then
position), matching the source; that the two commute for smooth `g` is downstream. -/
noncomputable def iteratedPhaseDeriv {d : ℕ} (α β : Fin d → ℕ)
    (g : X d → X d → F) : X d → X d → F :=
  fun z v => iteratedCoordDerivX α (fun z' => iteratedCoordDerivX β (g z') v) z

theorem iteratedPhaseDeriv_def {d : ℕ} (α β : Fin d → ℕ)
    (g : X d → X d → F) (z v : X d) :
    iteratedPhaseDeriv α β g z v
      = iteratedCoordDerivX α (fun z' => iteratedCoordDerivX β (g z') v) z :=
  rfl

/-! ## D11 / `W^{q,2}_η` -- the per-fiber `L²` Sobolev norm

Realized in the **physical (derivative) form** `(∑_{|α|≤q} ∫ ‖∂^α g‖²)^{1/2}`, not the
Fourier-weight form `‖(1+|ξ|²)^{q/2} ĝ‖_{L²}`. For integer `q` these are the standard
equivalent norms of `H^q(ℝ^d)` and the equivalence constant is absorbed into the packet's
opaque `C_{ε,q}`; the Fourier-weight bound the S3 sup-embedding needs is re-derived from
this physical norm via Plancherel-for-derivatives, downstream in `FiberSobolev`. A recorded
representation choice, not a hidden assumption.

`ℂ`-valued rather than `F`-valued, following the source: the `√` needs an ordered
codomain-independent real, and no consumer wants generality here. -/

/-- **D11 / `W^{q,2}_η`**: the order-`q` `L²` Sobolev norm-squared,
`∑_{|α|≤q} ∫_η ‖∂_η^α g(η)‖²`.

Regime: every `q` and `g`. **Junk-tolerant**: the integrals are Bochner, so a non-`L²` `g`
gives `0` summands rather than `∞`; this is a definition and integrability is asserted
nowhere here. -/
noncomputable def etaSobolevNormSq {d : ℕ} (q : ℕ) (g : X d → ℂ) : ℝ :=
  ∑ α ∈ multiIndexLeDeg d q, ∫ η : X d, ‖iteratedCoordDerivX α g η‖ ^ 2

theorem etaSobolevNormSq_def {d : ℕ} (q : ℕ) (g : X d → ℂ) :
    etaSobolevNormSq q g
      = ∑ α ∈ multiIndexLeDeg d q, ∫ η : X d, ‖iteratedCoordDerivX α g η‖ ^ 2 :=
  rfl

/-- Nonnegativity, which holds for the junk value too: each integrand is a square, and a
Bochner integral of a nonnegative function is nonnegative whether or not it is
integrable. -/
theorem etaSobolevNormSq_nonneg {d : ℕ} (q : ℕ) (g : X d → ℂ) :
    0 ≤ etaSobolevNormSq q g := by
  refine Finset.sum_nonneg fun α _ => ?_
  exact integral_nonneg fun η => by positivity

/-- **D11 / `W^{q,2}_η`**: the order-`q` `L²` Sobolev norm. -/
noncomputable def etaSobolevNorm {d : ℕ} (q : ℕ) (g : X d → ℂ) : ℝ :=
  Real.sqrt (etaSobolevNormSq q g)

theorem etaSobolevNorm_def {d : ℕ} (q : ℕ) (g : X d → ℂ) :
    etaSobolevNorm q g = Real.sqrt (etaSobolevNormSq q g) :=
  rfl

theorem etaSobolevNorm_nonneg {d : ℕ} (q : ℕ) (g : X d → ℂ) :
    0 ≤ etaSobolevNorm q g :=
  Real.sqrt_nonneg _

/-! ## D11 / `W^{N,∞}_x` and `W^{N,∞}_{z,v}` -- the two sup-Sobolev norms

**The `ℝ≥0∞` codomain is the design point (`Q-LA-6`), not a convenience.** Both are `iSup`s
over the *whole* unbounded coordinate space, so they are **always defined** and finiteness
is the proposition `· < ⊤` rather than a hypothesis baked into the definition. For a
periodic field the supremum over `ℝ^d` coincides with the supremum over the torus `𝕋^d`,
and the pullback's supremum over unbounded `(z,v)` reduces to it by
`∂_z^α∂_v^β 𝓕 = t^{|β|}(∂_x^{α+β}E)(z+t•v)` -- so "sup over unbounded `v` reduces to sup
over `𝕋^d`" is a *provable* monotonicity-plus-periodicity statement downstream, with **no
compact `v`-support assumed anywhere**. -/

/-- **D11 / `W^{N,∞}_x`**: the sup-Sobolev norm `max_{|β|≤N} sup_x ‖∂_x^β f(x)‖` of an
`F`-valued field on `X d`, as an `ℝ≥0∞`-valued supremum over the whole coordinate space.

Regime: every `N` and `f`, total by construction. -/
noncomputable def supSobolevNorm {d : ℕ} (N : ℕ) (f : X d → F) : ℝ≥0∞ :=
  ⨆ (β : Fin d → ℕ) (_ : ∑ i, β i ≤ N) (x : X d),
    (‖iteratedCoordDerivX β f x‖₊ : ℝ≥0∞)

theorem supSobolevNorm_def {d : ℕ} (N : ℕ) (f : X d → F) :
    supSobolevNorm N f
      = ⨆ (β : Fin d → ℕ) (_ : ∑ i, β i ≤ N) (x : X d),
          (‖iteratedCoordDerivX β f x‖₊ : ℝ≥0∞) :=
  rfl

/-- The projection out of the `iSup`: each derivative value `‖∂_x^β f(x)‖` with `|β| ≤ N` is
bounded by the `W^{N,∞}_x` norm. **This is the only fact consumers need** -- they never
unfold the nested `iSup`. -/
theorem le_supSobolevNorm {d : ℕ} {N : ℕ} (f : X d → F) {β : Fin d → ℕ}
    (hβ : ∑ i, β i ≤ N) (x : X d) :
    (‖iteratedCoordDerivX β f x‖₊ : ℝ≥0∞) ≤ supSobolevNorm N f := by
  rw [supSobolevNorm_def]
  exact le_iSup_of_le β (le_iSup_of_le hβ
    (le_iSup (fun x => (‖iteratedCoordDerivX β f x‖₊ : ℝ≥0∞)) x))

/-- **D11 / `W^{N,∞}_{z,v}`**: the phase-space sup-Sobolev norm
`max_{|α|+|β|≤N} sup_{(z,v)} ‖∂_z^α∂_v^β g(z,v)‖`, an `ℝ≥0∞`-valued supremum over the whole
`(z,v)`-space.

Regime: every `N` and `g`, total by construction. Note the constraint couples the two
multi-indices through `|α| + |β| ≤ N`, so this is *not* the product of two
`supSobolevNorm`s. -/
noncomputable def phaseSupSobolevNorm {d : ℕ} (N : ℕ) (g : X d → X d → F) : ℝ≥0∞ :=
  ⨆ (α : Fin d → ℕ) (β : Fin d → ℕ) (_ : (∑ i, α i) + (∑ i, β i) ≤ N)
    (z : X d) (v : X d),
    (‖iteratedPhaseDeriv α β g z v‖₊ : ℝ≥0∞)

theorem phaseSupSobolevNorm_def {d : ℕ} (N : ℕ) (g : X d → X d → F) :
    phaseSupSobolevNorm N g
      = ⨆ (α : Fin d → ℕ) (β : Fin d → ℕ) (_ : (∑ i, α i) + (∑ i, β i) ≤ N)
          (z : X d) (v : X d),
          (‖iteratedPhaseDeriv α β g z v‖₊ : ℝ≥0∞) :=
  rfl

/-- The projection out of the `iSup`: each mixed-derivative value `‖∂_z^α∂_v^β g(z,v)‖` with
`|α|+|β| ≤ N` is bounded by the `W^{N,∞}_{z,v}` norm. The only fact consumers need. -/
theorem le_phaseSupSobolevNorm {d : ℕ} {N : ℕ} (g : X d → X d → F) {α β : Fin d → ℕ}
    (hαβ : (∑ i, α i) + (∑ i, β i) ≤ N) (z v : X d) :
    (‖iteratedPhaseDeriv α β g z v‖₊ : ℝ≥0∞) ≤ phaseSupSobolevNorm N g := by
  rw [phaseSupSobolevNorm_def]
  exact le_iSup_of_le α
    (le_iSup_of_le β (le_iSup_of_le hαβ (le_iSup_of_le z
      (le_iSup (fun v => (‖iteratedPhaseDeriv α β g z v‖₊ : ℝ≥0∞)) v))))

/-! ## D10 -- the free-transport shifted velocity derivative `𝒣_t = ∇_v - t∇_z`

The operator that annihilates free-transport pullbacks: if `G(z,v) = E(z + t•v)` then
`𝒣_t · G = 0`, which is `shiftedDiv_pullbackField_eq_zero` downstream. Built from
`coordDerivX`, so it uses the same `Pi.single` convention as everything above -- the source
writes the two `fderiv`s out inline, and `shiftedVelocityDeriv_def` records that spelling.

Placed after D11 rather than before it (the source's order) so that `coordDerivX` precedes
its use. -/

/-- **D10**: the `j`-th component of the shifted velocity derivative `𝒣_t = ∇_v - t∇_z` of a
scalar field `g(z,v)`: `(𝒣_t g)ⱼ(z,v) = ∂_{v_j}g(z,v) - t ∂_{z_j}g(z,v)`.

Regime: every `t`, `g`, `(z,v)` and `j`. Junk-tolerant in the same way as `coordDerivX` --
nondifferentiable `g` gives `0` derivatives, not an error. -/
noncomputable def shiftedVelocityDeriv {d : ℕ} (t : ℝ)
    (g : X d → X d → ℂ) (z v : X d) (j : Fin d) : ℂ :=
  coordDerivX j (fun w : X d => g z w) v - (t : ℂ) * coordDerivX j (fun y : X d => g y v) z

/-- Unfolding lemma in the source's spelling, with both coordinate derivatives written as
`fderiv · (Pi.single j 1)`. Holds by `rfl`: this *is* the definition, read through
`coordDerivX`. -/
theorem shiftedVelocityDeriv_def {d : ℕ} (t : ℝ)
    (g : X d → X d → ℂ) (z v : X d) (j : Fin d) :
    shiftedVelocityDeriv t g z v j
      = fderiv ℝ (fun w : X d => g z w) v (Pi.single j (1 : ℝ))
          - (t : ℂ) * fderiv ℝ (fun y : X d => g y v) z (Pi.single j (1 : ℝ)) :=
  rfl

/-- **D10** (induced): the shifted divergence `𝒣_t · G = ∑_j (𝒣_t Gⱼ)ⱼ` of a `ℂ^d`-valued
field `G(z,v)`. **This is the surface the `L8` divergence-free deliverable is stated on.** -/
noncomputable def shiftedDivergence {d : ℕ} (t : ℝ)
    (G : X d → X d → (Fin d → ℂ)) (z v : X d) : ℂ :=
  ∑ j : Fin d, shiftedVelocityDeriv t (fun z' v' => G z' v' j) z v j

theorem shiftedDivergence_def {d : ℕ} (t : ℝ)
    (G : X d → X d → (Fin d → ℂ)) (z v : X d) :
    shiftedDivergence t G z v
      = ∑ j : Fin d, shiftedVelocityDeriv t (fun z' v' => G z' v' j) z v j :=
  rfl

/-! ## Finite smoothness orders

The coordinate-derivative calculus of this repository is stated twice: once at `ContDiff ℝ ∞`,
which is what a mollified (`ε > 0`) profile satisfies, and once at a **finite** order `n : ℕ`,
which is all that the `ε`-limit of a truncated moment hierarchy can ever satisfy
(`MATH-R9-limit-class-membership`). Every finite-order statement below and downstream compares
its orders in `ℕ`, never in `WithTop ℕ∞`, so that a call site discharges the side condition by
`omega`; this single lemma is the bridge. -/

/-- Monotonicity of `ContDiff` in a natural-number smoothness order, with the comparison stated
in `ℕ`. Regime: every real normed space, every `f`, every `m ≤ n`. -/
theorem contDiff_of_natLe {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {m n : ℕ}
    (hf : ContDiff ℝ (n : WithTop ℕ∞) f) (h : m ≤ n) :
    ContDiff ℝ (m : WithTop ℕ∞) f :=
  hf.of_le (by exact_mod_cast h)

/-- A `C^∞` function is `C^n` for every natural `n`. The bridge every regularized (`ε > 0`)
producer of a finite-order regularity bundle crosses. -/
theorem contDiff_nat_of_infty {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (n : ℕ) :
    ContDiff ℝ (n : WithTop ℕ∞) f :=
  hf.of_le (by exact_mod_cast le_top)

end CoordSobolev
