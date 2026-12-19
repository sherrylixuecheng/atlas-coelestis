import Mathlib
import AnalysisBase.Analysis.MultilinearBasisBound
import LandauDamping.Base.CoordSobolev.WordDeriv

/-!
# The reverse bridge: `iteratedFDeriv` bounded by coordinate derivatives

`CoordSobolev.norm_iteratedCoordDerivX_le_norm_iteratedFDeriv` runs one way — a bound on
`iteratedFDeriv` gives a bound on every `iteratedCoordDerivX`, with constant `1`, because basis
words are unit vectors. Its docstring records that the reverse "is false without a dimensional
constant".

**This module supplies the reverse direction *with* that constant.** A multilinear map on
`EuclideanSpace ℝ (Fin d)` is determined by its values on basis tuples, and expanding the arguments
in the basis costs a factor `d` per slot:

    ‖iteratedFDeriv ℝ n F x‖ ≤ dⁿ · max over words of ‖iteratedCoordDerivX β (F ∘ toEuclid)‖.

## Why the dimensional constant is harmless where this is used

The constant grows with the order, so this is useless for any estimate that must be uniform in `n`.
It is exactly right for the one thing it is built for: **concluding `ContDiff ℝ ∞`.** Mathlib's
route to smoothness of an infinite sum, `contDiff_tsum`, asks for a summable majorant
`v : ℕ → ι → ℝ` of `‖iteratedFDeriv 𝕜 k (f i) x‖` **at each fixed order `k` separately**, and
summability is in `i`, not in `k`. So a factor `dᵏ` — constant in `i` — costs nothing at all there.

That is the whole reason this file exists, and it is why the "false without a dimensional constant"
remark is not an obstruction to the use in view.

## Interval and regime

Every `d`, every finite order `n`, every `ContDiff ℝ ∞` function into any real normed space. No
interval; this is a pointwise algebraic bound.

## Promotion

The three theorems below are general-purpose: they mention no Landau-damping *physics* object.
They live beside the forward direction in `Base/CoordSobolev/` rather than in `AnalysisBase`
**only** because `CoordSobolev.iteratedCoordDerivX` and `Geometry.X` are defined here, and moving
a lemma without its subject is worse than co-locating it.

The multilinear basis-bound step they both build on, genuinely free of even that dependence, has
been promoted (2026-08-28, register entry `PROM-P20-frechet-from-coord`, now closed) to
`AnalysisBase/Analysis/MultilinearBasisBound.lean` as
`MultilinearBasisBound.norm_le_of_norm_apply_single_le` — a rename out of this repo's
`CoordSobolev` namespace, since nothing there depends on `CoordSobolev` and the destination
repository organizes `AnalysisBase/Analysis/` by a namespace per file. Statement and proof are
otherwise unchanged.
-/

open Geometry
open CoordSobolev
open FieldTrace
open MultilinearBasisBound
open scoped BigOperators ContDiff

namespace CoordSobolev

/-! ## The multilinear step

`MultilinearBasisBound.norm_le_of_norm_apply_single_le` — a multilinear map on
`EuclideanSpace ℝ (Fin d)` is controlled by its values on basis tuples, at the cost of one factor
`d` per argument slot. Promoted to `AnalysisBase/Analysis/MultilinearBasisBound.lean`; see the
module docstring's "Promotion" section. -/

/-! ## The bridge -/

/-- **The reverse norm bridge.** A bound `M` on every coordinate multi-derivative of order `n`
gives the bound `dⁿ · M` on the iterated Fréchet derivative of that order.

The hypothesis quantifies over multi-indices `β` of total order `n`, which is the form a per-order
envelope hierarchy produces. The proof turns a word into its multiplicity vector and applies
`CoordSobolev.iteratedFDeriv_euclid_eq_iteratedCoordDerivX`; that a word of length `n` has
multiplicities summing to `n` is `Finset.card_eq_sum_card_fiberwise` on the fibres of the word.

Faithfulness: exact — no source label; this is infrastructure. -/
theorem norm_iteratedFDeriv_le_of_iteratedCoordDerivX_le {d n : ℕ} {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] (F : EuclideanSpace ℝ (Fin d) → G)
    (hF : ContDiff ℝ ∞ F) (x : X d) {M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ β : Fin d → ℕ, (∑ j, β j) = n →
      ‖iteratedCoordDerivX β (F ∘ (toEuclid d).toContinuousLinearMap) x‖ ≤ M) :
    ‖iteratedFDeriv ℝ n F (toEuclid d x)‖ ≤ (d : ℝ) ^ n * M := by
  classical
  refine norm_le_of_norm_apply_single_le _ hM ?_
  intro jw
  -- the word's multiplicity vector
  set β : Fin d → ℕ := fun k => (Finset.univ.filter fun i => jw i = k).card with hβdef
  have hmul : ∀ k, (Finset.univ.filter fun i => jw i = k).card = β k := fun _ => rfl
  have hsum : (∑ j, β j) = n := by
    have h := Finset.card_eq_sum_card_fiberwise
      (f := jw) (s := (Finset.univ : Finset (Fin n))) (t := (Finset.univ : Finset (Fin d)))
      (fun i _ => Finset.mem_univ (jw i))
    have hcard : (Finset.univ : Finset (Fin n)).card = n := by
      rw [Finset.card_univ, Fintype.card_fin]
    rw [hcard] at h
    exact h.symm
  -- transport the value on the basis tuple
  have heq := iteratedFDeriv_euclid_eq_iteratedCoordDerivX F hF jw β hmul x
  rw [heq]
  exact hbd β hsum

/-! ## What the bridge is for: smoothness of a sum -/

/-- **`ContDiff ℝ ∞` of an infinite sum, from coordinate-derivative majorants.**

This is the theorem the module exists to make available, and the reason the dimensional constant of
`CoordSobolev.norm_iteratedFDeriv_le_of_iteratedCoordDerivX_le` is harmless: Mathlib's
`contDiff_tsum` wants a majorant that is summable **in the summation index at each fixed
differentiation order**, so multiplying order `k`'s majorant by `dᵏ` — a constant in the summation
index — preserves summability exactly.

A Picard iteration is a telescoping sum, so this converts a per-order geometric bound on the
increments into `C^∞` of the limit. That is the step that "`ContDiff` does not pass to a pointwise
limit" blocks, and it is why the route runs through the *series* rather than the *sequence*: Mathlib
has no "uniform limit of smooth functions is smooth" theorem, and its
`Analysis/Calculus/UniformLimitsDeriv.lean` concludes nothing stronger than `HasFDerivAt`.

Faithfulness: exact — no source label; this is infrastructure. -/
theorem contDiff_tsum_of_iteratedCoordDerivX_le {d : ℕ} {ι : Type*} {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {F : ι → EuclideanSpace ℝ (Fin d) → G} (hF : ∀ i, ContDiff ℝ ∞ (F i))
    {u : ℕ → ι → ℝ} (hu : ∀ k : ℕ, Summable (u k)) (hunn : ∀ (k : ℕ) (i : ι), 0 ≤ u k i)
    (hbd : ∀ (k : ℕ) (i : ι) (β : Fin d → ℕ), (∑ j, β j) = k → ∀ x : X d,
      ‖iteratedCoordDerivX β (F i ∘ (toEuclid d).toContinuousLinearMap) x‖ ≤ u k i) :
    ContDiff ℝ ∞ (fun y => ∑' i, F i y) := by
  refine contDiff_tsum (v := fun k i => (d : ℝ) ^ k * u k i) hF
    (fun k _ => (hu k).mul_left _) ?_
  intro k i y _
  have hy : (toEuclid d) ((toEuclid d).symm y) = y := (toEuclid d).apply_symm_apply y
  have h := norm_iteratedFDeriv_le_of_iteratedCoordDerivX_le (n := k) (F i) (hF i)
    ((toEuclid d).symm y) (hunn k i) (fun β hβ => hbd k i β hβ ((toEuclid d).symm y))
  rwa [hy] at h

/-- **The coordinate multi-derivative of an infinite sum is the sum of the coordinate
multi-derivatives**, under exactly the hypotheses of
`CoordSobolev.contDiff_tsum_of_iteratedCoordDerivX_le`.

The evaluation companion of that theorem: it concludes `C^∞` of the sum, this identifies every
`∂_x^β` of the sum. Both are needed by a telescoping construction — the first to know the limit is
smooth, the second to *bound* its derivatives by the limit of the increments' bounds.

Three steps and no analysis of its own. `CoordSobolev.exists_word_of_multiplicities` realizes `β` by
a word of length `∑ j, β j`; Mathlib's `iteratedFDeriv_tsum_apply` moves the iterated Fréchet
derivative through the sum at that order, with the dimensional majorant `dᵏ·u k` the reverse bridge
supplies (harmless for the same reason as in the theorem above: summability is in the summation
index at each *fixed* order); and evaluation at the word's basis tuple is a continuous **linear**
map on multilinear maps (`ContinuousMultilinearMap.apply`), so it passes the `tsum` by
`ContinuousLinearMap.map_tsum`. The bridge
`CoordSobolev.iteratedFDeriv_euclid_eq_iteratedCoordDerivX` then rewrites both sides.

Faithfulness: exact — no source label; this is infrastructure. -/
theorem iteratedCoordDerivX_tsum_of_iteratedCoordDerivX_le {d : ℕ} {ι : Type*} {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {F : ι → EuclideanSpace ℝ (Fin d) → G} (hF : ∀ i, ContDiff ℝ ∞ (F i))
    {u : ℕ → ι → ℝ} (hu : ∀ k : ℕ, Summable (u k)) (hunn : ∀ (k : ℕ) (i : ι), 0 ≤ u k i)
    (hbd : ∀ (k : ℕ) (i : ι) (β : Fin d → ℕ), (∑ j, β j) = k → ∀ x : X d,
      ‖iteratedCoordDerivX β (F i ∘ (toEuclid d).toContinuousLinearMap) x‖ ≤ u k i)
    (β : Fin d → ℕ) (x : X d) :
    iteratedCoordDerivX β
        ((fun y => ∑' i, F i y) ∘ (toEuclid d).toContinuousLinearMap) x
      = ∑' i, iteratedCoordDerivX β (F i ∘ (toEuclid d).toContinuousLinearMap) x := by
  classical
  obtain ⟨jw, hjw⟩ := exists_word_of_multiplicities β
  -- the Fréchet majorant the reverse bridge supplies, at every order
  have hFD : ∀ (k : ℕ) (i : ι) (y : EuclideanSpace ℝ (Fin d)),
      ‖iteratedFDeriv ℝ k (F i) y‖ ≤ (d : ℝ) ^ k * u k i := by
    intro k i y
    have hy : (toEuclid d) ((toEuclid d).symm y) = y := (toEuclid d).apply_symm_apply y
    have h := norm_iteratedFDeriv_le_of_iteratedCoordDerivX_le (n := k) (F i) (hF i)
      ((toEuclid d).symm y) (hunn k i) (fun γ hγ => hbd k i γ hγ ((toEuclid d).symm y))
    rwa [hy] at h
  have hsumF : ContDiff ℝ ∞ (fun y => ∑' i, F i y) :=
    contDiff_tsum_of_iteratedCoordDerivX_le hF hu hunn hbd
  -- the iterated Fréchet derivative passes the sum, at the word's order
  have hstep := iteratedFDeriv_tsum_apply (𝕜 := ℝ) (f := F)
    (v := fun k i => (d : ℝ) ^ k * u k i) (N := (⊤ : ℕ∞)) (fun i => hF i)
    (fun k _ => (hu k).mul_left _) (fun k i y _ => hFD k i y)
    (k := ∑ j, β j) le_top ((toEuclid d) x)
  -- evaluation at the word's basis tuple is a continuous linear map, so it passes the sum too
  have hsummable : Summable fun i => iteratedFDeriv ℝ (∑ j, β j) (F i) ((toEuclid d) x) :=
    Summable.of_norm_bounded ((hu (∑ j, β j)).mul_left _)
      (fun i => hFD (∑ j, β j) i ((toEuclid d) x))
  have hev := (ContinuousMultilinearMap.apply ℝ
      (fun _ : Fin (∑ j, β j) => EuclideanSpace ℝ (Fin d)) G
      (fun k => EuclideanSpace.single (jw k) (1 : ℝ))).map_tsum hsummable
  -- both sides, through the bridge
  have hlhs := iteratedFDeriv_euclid_eq_iteratedCoordDerivX
    (fun y => ∑' i, F i y) hsumF jw β hjw x
  have hrhs : ∀ i : ι,
      iteratedFDeriv ℝ (∑ j, β j) (F i) ((toEuclid d) x)
          (fun k => EuclideanSpace.single (jw k) (1 : ℝ))
        = iteratedCoordDerivX β (F i ∘ (toEuclid d).toContinuousLinearMap) x := fun i =>
    iteratedFDeriv_euclid_eq_iteratedCoordDerivX (F i) (hF i) jw β hjw x
  calc iteratedCoordDerivX β
          ((fun y => ∑' i, F i y) ∘ (toEuclid d).toContinuousLinearMap) x
      = iteratedFDeriv ℝ (∑ j, β j) (fun y => ∑' i, F i y) ((toEuclid d) x)
          (fun k => EuclideanSpace.single (jw k) (1 : ℝ)) := hlhs.symm
    _ = (∑' i, iteratedFDeriv ℝ (∑ j, β j) (F i) ((toEuclid d) x))
          (fun k => EuclideanSpace.single (jw k) (1 : ℝ)) := by rw [hstep]
    _ = ∑' i, iteratedFDeriv ℝ (∑ j, β j) (F i) ((toEuclid d) x)
          (fun k => EuclideanSpace.single (jw k) (1 : ℝ)) := hev
    _ = ∑' i, iteratedCoordDerivX β (F i ∘ (toEuclid d).toContinuousLinearMap) x :=
        tsum_congr hrhs

end CoordSobolev
