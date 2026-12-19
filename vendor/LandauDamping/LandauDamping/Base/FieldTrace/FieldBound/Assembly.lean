import Mathlib
import LandauDamping.Base.FieldTrace.FieldBound.Termwise

/-!
# The field `W^{N,∞}_x` bound, linearity, and the `H^N_x` density norm

P00A `M010.f` / `M013` / `M006` / `M007`.

The stage deliverable. Four milestones, in dependency order:

* **`M010.f`** -- `field_WNinf_bound`, **`prop:P00A-field-WNinf-x`**: for every order `N` there is a
  constant `C > 0`, uniform in `t ∈ [0,T]` and in the data, with
  `‖E_ε[h](t,·)‖_{W^{N,∞}_x} ≤ C‖h‖_{L²}`. Plus the smoothness export `field_contDiff`.
* **`M013`** -- linearity of the density trace, the field coefficient and the field in the data.
* **`M006`** -- the periodic `H^N_x` Sobolev norm of the density trace, as an object.
* **`M007`** -- its quantitative bound `‖ρ̂_ε[a](t,·)‖_{H^N_x} ≤ C√S‖h‖_{L²}`.

## How `M010.f` closes

Three reductions, and none of them is an estimate:

1. **Vector to components.** `iteratedCoordDerivX_clm` says a continuous linear map commutes with
   the iterated coordinate derivative on a `C^∞` function. At `Φ = ContinuousLinearMap.proj j` this
   turns `∂_x^β E` into its `j`-th scalar component, which is what slice 8's `Termwise` can compute.
2. **Series to majorant.** The termwise identity `M010.e.ii`, then `norm_tsum_le_tsum_norm`, then
   the per-mode bound `M010.c` under the sum, then `M010.d`'s summability.
3. **Aggregation.** The `k`-sum `H m = ∑'_k Φ(k)·(2π)^{-d/2}·|k|^m` is independent of the data, so
   `‖h‖_{L²}` factors out; `max_{|β| ≤ N}` becomes `∑_{m ≤ N} H m` by monotonicity, and the `Pi`
   sup-norm (`pi_norm_le_iff_of_nonneg`) lifts components back to the vector field.

The constant is `Cdim d · C_W · C_{L3} · ∑_{m ≤ N} H m + 1`; the `+1` is there only to make it
strictly positive without a case split, since `H` may vanish in degenerate dimensions.

**The uniformity is the point.** `C` is bound outside `a` and `t` and depends only on
`d, ε, q, γ_W, C_W, T, N`; it is emphatically **not** uniform in `ε`, as the packet's opening
paragraph insists ("No estimate in this packet is intended to be uniform as ε ↓ 0").

## Which label goes where -- a blueprint correction

The Stage-5 blueprint's label table assigns **three** labels to `field_WNinf_bound`:
`prop:P00A-field-WNinf-x`, `eq:P00A-field-WNinf-x` and `eq:P00A-main-field-bound`. Opening the
third (P00A line 19) shows it is a different statement:

    sup_{0≤t≤T} ‖𝓕_ε[f](t)‖_{W^{N,∞}_{z,v}} ≤ C‖f‖_{L²},     𝓕_ε[f](t,z,v) = E_ε[f](t,z+tv),

i.e. the **phase-space** bound on the *pullback*, character for character the same display as
`eq:P00A-main-pullback-field` (line 214). It belongs to slice 9's `pullbackField_WNinf_bound`, not
here. Likewise `eq:P00A-field-difference` (line 230) is the pullback **estimate**
`sup_t ‖𝓕[h₁] - 𝓕[h₂]‖_{W^{N,∞}_{z,v}} ≤ C‖h₁-h₂‖`, whose norm half is slice 9's
`pullbackField_lipschitz_diff`; `M013` below supplies only its linearity half, and its row is
recorded `partial` for exactly that reason.

So this module carries **two** labels, not four. Third label-table correction in Stage 5, and the
third found the same way: by opening the label rather than reading the citation.

## `M006`/`M007` are `lemma_006` scaffolding, not P00A

The `H^N_x` density Sobolev norm has **no P00A label** -- the packet's 24 labels are all accounted
for elsewhere. It is here because the source puts it here: it is the object `L6`/`lemma_006` needs,
and the source's docstring cites `lem:P04-J-trace`, a *different* packet. No `alignment:` row is
emitted for a foreign packet's label; the row will be created when P04 is migrated, against
`densityTrace_HN_bound`.

`M007`'s side condition is `d + 2N < 2q`, strictly stronger than `M010`'s `d < 2q`, because the
weight `(1+|k|²)^N` has to be absorbed as well: the net polynomial exponent `2N - 2q ≤ 0` makes the
polynomial factor `≤ 1` at *every* `k` including the origin, so unlike `M010.d` there is no
punctured-lattice split at all.

## Migration notes

* **`|k|² = latticeNorm k ^ 2`**, in place of `latticeFreqSq k`, and `|k| = latticeNorm k` in place
  of `Real.sqrt (latticeFreqSq k)`. In `M007` this **deletes the source's `hrsq` step**: the source
  needs `r ^ 2 = latticeFreqSq k` to move between the magnitude and its square, and here the square
  is what the weight is written with.
* **`hγW : 0 ≤ γW` is unused** by `field_WNinf_bound` and retained as `_hγW`. The packet does state
  `γ_W ≥ 0` when it introduces the kernel-decay assumption, so the hypothesis is faithful; `L4`
  simply happens to hold for every real exponent, so the Lean proof never consults it. Sixth unused
  source hypothesis in Phase 4, and the signature is kept verbatim because slice 9 passes it
  through.
* **`positivity` is avoided near `latticeNorm k ^ m`** for odd `m` (see `Termwise`). It is still
  used where the exponent is literally `2`, which it handles.

## Provenance

`PDE/HarmonicAnalysis/FieldTrace/FieldBound.lean` lines 1008-1498 (`M010.f`, `M013`, `M006`,
`M007`) at TestProject tag `phase4-reference` (`d806e17`).
-/

open MeasureTheory
open CylinderFourier
open PeriodicBox
open Geometry
open CoordSobolev
open PeriodicSynthesis
open scoped BigOperators ContDiff ENNReal NNReal

namespace FieldTrace

noncomputable section

/-! ## `M010.f` -- a continuous linear map through the iterated coordinate derivative -/

section CLM

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- `coordDerivX` preserves `C^∞`: differentiate once, then evaluate the derivative at
`Pi.single j 1`, itself a continuous linear map.

**Public since slice 9**, whose `PullbackField/ChainRule` module is built out of these three
`C^∞`-preservation facts (the source's `contDiff_coordDerivX_gen`,
`contDiff_iterate_coordDerivX_gen`, `contDiff_foldr_iterate`); it was `private` when the module
landed. -/
theorem coordDerivX_contDiffInf {d : ℕ} (j : Fin d) {g : X d → F}
    (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (coordDerivX j g) := by
  have hfd : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
  have hrw : coordDerivX j g
      = fun x => (ContinuousLinearMap.apply ℝ F (Pi.single j (1 : ℝ))) (fderiv ℝ g x) := by
    funext x; rw [coordDerivX_def, ContinuousLinearMap.apply_apply]
  rw [hrw]
  exact (ContinuousLinearMap.apply ℝ F (Pi.single j (1 : ℝ))).contDiff.comp hfd

/-- Iterating one axis preserves `C^∞`. Public since slice 9 (see above). -/
theorem coordDerivX_iterate_contDiffInf {d : ℕ} (j : Fin d) {g : X d → F}
    (hg : ContDiff ℝ ∞ g) (n : ℕ) : ContDiff ℝ ∞ ((coordDerivX j)^[n] g) := by
  induction n with
  | zero => simpa using hg
  | succ n ih => rw [Function.iterate_succ_apply']; exact coordDerivX_contDiffInf j ih

/-- The multi-index fold preserves `C^∞`. Public since slice 9 (see above). -/
theorem foldr_coordDerivX_contDiffInf {d : ℕ} (β : Fin d → ℕ) {g : X d → F}
    (hg : ContDiff ℝ ∞ g) (L : List (Fin d)) :
    ContDiff ℝ ∞ (L.foldr (fun j h => (coordDerivX j)^[β j] h) g) := by
  induction L with
  | nil => simpa using hg
  | cons j L ih => rw [List.foldr_cons]; exact coordDerivX_iterate_contDiffInf j ih (β j)

/-! ### The same three facts at a finite smoothness order

`FieldTrace.S3RegX` asks only for finitely many derivatives (see its docstring and register entry
`MATH-R9-limit-class-membership`), so the three `C^∞`-preservation facts above are restated here
with an explicit budget: **one coordinate derivative costs exactly one order**. The side
conditions are `ℕ`-comparisons, dischargeable by `omega`. -/

/-- **One coordinate derivative costs one order.** `C^N` with `n + 1 ≤ N` gives `∂_j ∈ C^n`.

Regime: every `d`, `j`, and `g`; the `C^∞` case is `coordDerivX_contDiffInf`. -/
theorem coordDerivX_contDiff_of_le {d : ℕ} (j : Fin d) {N n : ℕ} {g : X d → F}
    (hg : ContDiff ℝ (N : WithTop ℕ∞) g) (hN : n + 1 ≤ N) :
    ContDiff ℝ (n : WithTop ℕ∞) (coordDerivX j g) := by
  have hfd : ContDiff ℝ (n : WithTop ℕ∞) (fderiv ℝ g) := by
    refine hg.fderiv_right ?_
    have hcast : ((n : WithTop ℕ∞) + 1) = ((n + 1 : ℕ) : WithTop ℕ∞) := by push_cast; ring
    rw [hcast]
    exact_mod_cast hN
  have hrw : coordDerivX j g
      = fun x => (ContinuousLinearMap.apply ℝ F (Pi.single j (1 : ℝ))) (fderiv ℝ g x) := by
    funext x; rw [coordDerivX_def, ContinuousLinearMap.apply_apply]
  rw [hrw]
  exact (ContinuousLinearMap.apply ℝ F (Pi.single j (1 : ℝ))).contDiff.comp hfd

/-- **An `m`-fold single-axis iterate costs `m` orders.** Regime: every `d`, `j`, `m`, `g`. -/
theorem coordDerivX_iterate_contDiff_of_le {d : ℕ} (j : Fin d) (m : ℕ) {N n : ℕ} {g : X d → F}
    (hg : ContDiff ℝ (N : WithTop ℕ∞) g) (hN : m + n ≤ N) :
    ContDiff ℝ (n : WithTop ℕ∞) ((coordDerivX j)^[m] g) := by
  induction m generalizing N g with
  | zero => simpa using contDiff_of_natLe hg (by omega)
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    exact ih (N := N - 1) (coordDerivX_contDiff_of_le j hg (by omega)) (by omega)

/-- **A fold costs the total degree it carries over the list.** Regime: every `d`, `β`, list `L`,
and `g`; for `L = List.finRange d` the cost is `∑ i, β i`
(`FieldTrace.contDiff_iteratedCoordDerivX_of_le`). -/
theorem foldr_coordDerivX_contDiff_of_le {d : ℕ} (β : Fin d → ℕ) (L : List (Fin d)) {N n : ℕ}
    {g : X d → F} (hg : ContDiff ℝ (N : WithTop ℕ∞) g) (hN : (L.map β).sum + n ≤ N) :
    ContDiff ℝ (n : WithTop ℕ∞) (L.foldr (fun j h => (coordDerivX j)^[β j] h) g) := by
  induction L generalizing n with
  | nil => exact contDiff_of_natLe hg (by simpa using hN)
  | cons j L ih =>
    rw [List.foldr_cons]
    refine coordDerivX_iterate_contDiff_of_le j (β j) (N := β j + n) (ih ?_) le_rfl
    simp only [List.map_cons, List.sum_cons] at hN
    omega

/-- A continuous linear map commutes with one coordinate derivative. -/
private theorem coordDerivX_clm_comm {d : ℕ} (Φ : F →L[ℝ] G) {g : X d → F}
    (hg : Differentiable ℝ g) (j : Fin d) :
    coordDerivX j (fun x => Φ (g x)) = fun x => Φ (coordDerivX j g x) := by
  funext x
  simp only [coordDerivX_def]
  have h : HasFDerivAt (fun y => Φ (g y)) (Φ.comp (fderiv ℝ g x)) x :=
    Φ.hasFDerivAt.comp x (hg x).hasFDerivAt
  rw [h.fderiv, ContinuousLinearMap.comp_apply]

/-- A continuous linear map commutes with the iterated single-axis coordinate derivative. -/
private theorem coordDerivX_iterate_clm_comm {d : ℕ} (Φ : F →L[ℝ] G) {g : X d → F}
    (hg : ContDiff ℝ ∞ g) (j : Fin d) (n : ℕ) :
    (coordDerivX j)^[n] (fun x => Φ (g x)) = fun x => Φ ((coordDerivX j)^[n] g x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact coordDerivX_clm_comm Φ
      ((coordDerivX_iterate_contDiffInf j hg n).differentiable (by simp)) j

/-- A continuous linear map commutes with the multi-index fold. -/
private theorem foldr_coordDerivX_clm_comm {d : ℕ} (Φ : F →L[ℝ] G) (β : Fin d → ℕ) {g : X d → F}
    (hg : ContDiff ℝ ∞ g) (L : List (Fin d)) :
    L.foldr (fun j h => (coordDerivX j)^[β j] h) (fun x => Φ (g x))
      = fun x => Φ (L.foldr (fun j h => (coordDerivX j)^[β j] h) g x) := by
  induction L with
  | nil => rfl
  | cons j L ih =>
    rw [List.foldr_cons, List.foldr_cons, ih]
    exact coordDerivX_iterate_clm_comm Φ (foldr_coordDerivX_contDiffInf β hg L) j (β j)

/-- **`M010.f` infrastructure.** A continuous linear map commutes with the iterated coordinate
derivative on a `C^∞` function: `∂_x^β (Φ ∘ g) = Φ ∘ ∂_x^β g`.

At `Φ = ContinuousLinearMap.proj j` this is the vector-to-component reduction the field bound runs
on, and it is the reason `field_contDiff` has to be proved *before* the bound rather than as a
corollary of it. -/
theorem iteratedCoordDerivX_clm {d : ℕ} (Φ : F →L[ℝ] G) {g : X d → F}
    (hg : ContDiff ℝ ∞ g) (β : Fin d → ℕ) (x : X d) :
    iteratedCoordDerivX β (fun x => Φ (g x)) x = Φ (iteratedCoordDerivX β g x) := by
  rw [iteratedCoordDerivX_def, iteratedCoordDerivX_def]
  exact congrFun (foldr_coordDerivX_clm_comm Φ β hg (List.finRange d)) x

/-- The finite-order form of `coordDerivX_iterate_clm_comm`. -/
private theorem coordDerivX_iterate_clm_comm_of_le {d : ℕ} (Φ : F →L[ℝ] G) {N n : ℕ}
    {g : X d → F} (hg : ContDiff ℝ (N : WithTop ℕ∞) g) (j : Fin d) (hN : n ≤ N) :
    (coordDerivX j)^[n] (fun x => Φ (g x)) = fun x => Φ ((coordDerivX j)^[n] g x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
    exact coordDerivX_clm_comm Φ
      ((coordDerivX_iterate_contDiff_of_le j n (n := 1) hg (by omega)).differentiable
        (by norm_num)) j

/-- The finite-order form of `foldr_coordDerivX_clm_comm`. -/
private theorem foldr_coordDerivX_clm_comm_of_le {d : ℕ} (Φ : F →L[ℝ] G) (β : Fin d → ℕ) {N : ℕ}
    {g : X d → F} (hg : ContDiff ℝ (N : WithTop ℕ∞) g) (L : List (Fin d))
    (hN : (L.map β).sum ≤ N) :
    L.foldr (fun j h => (coordDerivX j)^[β j] h) (fun x => Φ (g x))
      = fun x => Φ (L.foldr (fun j h => (coordDerivX j)^[β j] h) g x) := by
  induction L with
  | nil => rfl
  | cons j L ih =>
    simp only [List.map_cons, List.sum_cons] at hN
    rw [List.foldr_cons, List.foldr_cons, ih (by omega)]
    exact coordDerivX_iterate_clm_comm_of_le Φ
      (foldr_coordDerivX_contDiff_of_le β L (n := β j) hg (by omega)) j le_rfl

/-- **A continuous linear map commutes with `∂_x^β` at a finite order**: `∂_x^β (Φ ∘ g) = Φ ∘ ∂_x^β g`
for `g` of class `C^N` with `|β| ≤ N`.

No Clairaut is used -- only the chain rule at each intermediate -- so the budget is exactly the
`|β|` derivatives the identity mentions. -/
theorem iteratedCoordDerivX_clm_of_le {d : ℕ} (Φ : F →L[ℝ] G) {N : ℕ} {g : X d → F}
    (hg : ContDiff ℝ (N : WithTop ℕ∞) g) (β : Fin d → ℕ) (hN : (∑ i, β i) ≤ N) (x : X d) :
    iteratedCoordDerivX β (fun x => Φ (g x)) x = Φ (iteratedCoordDerivX β g x) := by
  rw [iteratedCoordDerivX_def, iteratedCoordDerivX_def]
  exact congrFun
    (foldr_coordDerivX_clm_comm_of_le Φ β hg (List.finRange d) (by rwa [← Fin.sum_univ_def])) x

end CLM

/-! ## `M010.f` -- the deliverable -/

variable {d : ℕ}

/-- **`M010.f` export.** The vector field `x ↦ E_ε[h](t,x)` is `C^N` on `X d` for every `N : ℕ∞`:
`contDiff_pi` over the componentwise smoothness of `M010.e.i`. Feeds the phase-space regularity of
`L7`/`L8`. -/
theorem field_contDiff {ε : ℝ} (W : LatticeVec d → ℂ) {C_W γW : ℝ}
    (q : ℕ) (hε : 0 < ε) (hq : d < 2 * q) (T : ℝ) (hC_W : 0 < C_W)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + γW)))
    (a : MixedCoeffField d d) (hmeas : ∀ k : LatticeVec d, AEStronglyMeasurable (a k) volume)
    (ha : MixedCoeffL2 a) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) (N : ℕ∞) :
    ContDiff ℝ N (fun x : X d => field ε W a t x) :=
  contDiff_pi.mpr (fun j =>
    field_component_contDiff W q hε hq T hC_W hW a hmeas ha t ht j N)

/-- **`M010.f` / `L5`. `prop:P00A-field-WNinf-x`, `eq:P00A-field-WNinf-x`.** The field
`W^{N,∞}_x` bound: for every order `N` there is a constant `C > 0` with

    ‖E_ε[h](t,·)‖_{W^{N,∞}_x} ≤ C · ‖h‖_{L²}

for every data field `a` (fibre-measurable, mixed-`L²`) and every `t ∈ [0,T]`. The packet's
`sup_{0 ≤ t ≤ T}` is the `∀ t ∈ [0,T]` with `C` bound outside it; `C` is **not** uniform in `ε`.

Finiteness `‖·‖_{W^{N,∞}_x} < ⊤` is the immediate corollary through `ENNReal.ofReal_lt_top`. -/
theorem field_WNinf_bound {ε : ℝ} (W : LatticeVec d → ℂ) {C_W γW : ℝ}
    (hε : 0 < ε) (hC_W : 0 < C_W) (_hγW : 0 ≤ γW)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + γW)))
    (q : ℕ) (hq : d < 2 * q) (T : ℝ) (N : ℕ) :
    ∃ C > 0, ∀ (a : MixedCoeffField d d)
      (_hmeas : ∀ k : LatticeVec d, AEStronglyMeasurable (a k) volume)
      (_ha : MixedCoeffL2 a) (t : ℝ) (_ht : t ∈ Set.Icc (0 : ℝ) T),
      supSobolevNorm N (field ε W a t) ≤ ENNReal.ofReal (C * mixedL2Norm a) := by
  obtain ⟨C_L3, hC_L3, c, hc, hbound⟩ := coeffFieldMode_bound W q hε hq T hC_W hW
  -- the data-independent aggregate `H m = ∑'_k Φ(k)·(2π)^{-d/2}·|k|^m`
  set H : ℕ → ℝ := fun m => ∑' k : LatticeVec d,
    coeffMajorant ε c γW q k * fourierModeNormalization d * latticeNorm k ^ m with hHdef
  have hHnonneg : ∀ m, 0 ≤ H m := by
    intro m
    refine tsum_nonneg (fun k => ?_)
    exact mul_nonneg (mul_nonneg (coeffMajorant_nonneg ε c γW q k)
      (fourierModeNormalization_nonneg d)) (pow_nonneg (latticeNorm_nonneg k) m)
  set Csum : ℝ := ∑ m ∈ Finset.range (N + 1), H m with hCsumdef
  have hCsum_nonneg : 0 ≤ Csum := Finset.sum_nonneg (fun m _ => hHnonneg m)
  have hCprod_nonneg : 0 ≤ Cdim d * C_W * C_L3 :=
    mul_nonneg (mul_nonneg (Cdim_nonneg d) hC_W.le) hC_L3.le
  set Cfin : ℝ := Cdim d * C_W * C_L3 * Csum + 1 with hCfindef
  have hCfin_pos : (0 : ℝ) < Cfin := by
    have := mul_nonneg hCprod_nonneg hCsum_nonneg
    rw [hCfindef]; linarith
  refine ⟨Cfin, hCfin_pos, ?_⟩
  intro a hmeas ha t ht
  -- smoothness, so that the coordinate projection may be commuted through the derivative
  have hcd : ContDiff ℝ ∞ (field ε W a t) :=
    contDiff_pi.mpr (fun j =>
      field_component_contDiff W q hε hq T hC_W hW a hmeas ha t ht j (⊤ : ℕ∞))
  have hcomp : ∀ (β : Fin d → ℕ) (x : X d) (j : Fin d),
      iteratedCoordDerivX β (field ε W a t) x j
        = iteratedCoordDerivX β (fun x : X d => field ε W a t x j) x := by
    intro β x j
    have h := iteratedCoordDerivX_clm (ContinuousLinearMap.proj j) hcd β x
    simp only [ContinuousLinearMap.proj_apply] at h
    exact h.symm
  -- the scalar bound, uniform in `x` and `j` and over all `|β| ≤ N`
  have hscalar : ∀ (β : Fin d → ℕ), (∑ i, β i ≤ N) → ∀ (x : X d) (j : Fin d),
      ‖iteratedCoordDerivX β (fun x : X d => field ε W a t x j) x‖ ≤ Cfin * mixedL2Norm a := by
    intro β hβ x j
    rw [iteratedCoordDerivX_field_eq_tsum W q hε hq T hC_W hW a hmeas ha t ht j β x]
    have hterm : ∀ k : LatticeVec d,
        ‖fieldCoeff ε W a t k j • iteratedCoordDerivX β (fun x : X d => fourierMode k x) x‖
          ≤ (Cdim d * C_W * C_L3) * fieldCoordMajorant ε c γW q a (∑ i, β i) k := by
      intro k
      rw [norm_smul]
      by_cases hk : k = 0
      · subst hk
        rw [show fieldCoeff ε W a t (0 : LatticeVec d) j = 0 from by rw [fieldCoeff_zero]; rfl,
          norm_zero, zero_mul]
        refine mul_nonneg hCprod_nonneg ?_
        simp only [fieldCoordMajorant]
        exact mul_nonneg (mul_nonneg (mul_nonneg
          (coeffMajorant_nonneg ε c γW q (0 : LatticeVec d)) (mixedL2Norm_nonneg a))
          (fourierModeNormalization_nonneg d)) (pow_nonneg (latticeNorm_nonneg _) _)
      · have hb := hbound a hmeas ha t ht k hk j
        have hfm := norm_iteratedCoordDerivX_fourierMode_le β k x
        calc ‖fieldCoeff ε W a t k j‖
                * ‖iteratedCoordDerivX β (fun x : X d => fourierMode k x) x‖
            ≤ (Cdim d * C_W * C_L3 * coeffMajorant ε c γW q k * mixedL2Norm a)
                * (fourierModeNormalization d * latticeNorm k ^ (∑ i, β i)) :=
              mul_le_mul hb hfm (norm_nonneg _)
                (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Cdim_nonneg d) hC_W.le)
                  hC_L3.le) (coeffMajorant_nonneg ε c γW q k)) (mixedL2Norm_nonneg a))
          _ = (Cdim d * C_W * C_L3) * fieldCoordMajorant ε c γW q a (∑ i, β i) k := by
              simp only [fieldCoordMajorant]; ring
    have hmaj_summ : Summable (fun k => (Cdim d * C_W * C_L3)
        * fieldCoordMajorant ε c γW q a (∑ i, β i) k) :=
      (summable_fieldCoordMajorant (γW := γW) q hε hc a (∑ i, β i)).mul_left _
    have hnorm_summ : Summable (fun k =>
        ‖fieldCoeff ε W a t k j • iteratedCoordDerivX β (fun x : X d => fourierMode k x) x‖) :=
      Summable.of_nonneg_of_le (fun k => norm_nonneg _) hterm hmaj_summ
    -- the majorant's sum factors as `‖h‖ · H (|β|)`
    have htsum_eq : ∑' k : LatticeVec d, fieldCoordMajorant ε c γW q a (∑ i, β i) k
        = mixedL2Norm a * H (∑ i, β i) := by
      simp only [hHdef]
      rw [← tsum_mul_left]
      refine tsum_congr (fun k => ?_)
      simp only [fieldCoordMajorant]; ring
    have hHle : H (∑ i, β i) ≤ Csum := by
      rw [hCsumdef]
      exact Finset.single_le_sum (f := H) (fun i _ => hHnonneg i)
        (Finset.mem_range.mpr (by omega))
    calc ‖∑' k, fieldCoeff ε W a t k j
            • iteratedCoordDerivX β (fun x : X d => fourierMode k x) x‖
        ≤ ∑' k, ‖fieldCoeff ε W a t k j
            • iteratedCoordDerivX β (fun x : X d => fourierMode k x) x‖ :=
          norm_tsum_le_tsum_norm hnorm_summ
      _ ≤ ∑' k, (Cdim d * C_W * C_L3) * fieldCoordMajorant ε c γW q a (∑ i, β i) k :=
          Summable.tsum_le_tsum hterm hnorm_summ hmaj_summ
      _ = (Cdim d * C_W * C_L3) * ∑' k, fieldCoordMajorant ε c γW q a (∑ i, β i) k :=
          tsum_mul_left
      _ = (Cdim d * C_W * C_L3) * (mixedL2Norm a * H (∑ i, β i)) := by rw [htsum_eq]
      _ = (Cdim d * C_W * C_L3 * H (∑ i, β i)) * mixedL2Norm a := by ring
      _ ≤ Cfin * mixedL2Norm a := by
          refine mul_le_mul_of_nonneg_right ?_ (mixedL2Norm_nonneg a)
          rw [hCfindef]
          have h1 : Cdim d * C_W * C_L3 * H (∑ i, β i) ≤ Cdim d * C_W * C_L3 * Csum :=
            mul_le_mul_of_nonneg_left hHle hCprod_nonneg
          linarith
  -- lift components to the vector field through the `Pi` sup-norm, then close the `iSup`
  have hvec : ∀ (β : Fin d → ℕ), (∑ i, β i ≤ N) → ∀ (x : X d),
      ‖iteratedCoordDerivX β (field ε W a t) x‖ ≤ Cfin * mixedL2Norm a := by
    intro β hβ x
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg hCfin_pos.le (mixedL2Norm_nonneg a))]
    intro j
    rw [hcomp β x j]
    exact hscalar β hβ x j
  rw [supSobolevNorm_def]
  refine iSup_le (fun β => iSup_le (fun hβ => iSup_le (fun x => ?_)))
  rw [← enorm_eq_nnnorm, ← ofReal_norm_eq_enorm]
  exact ENNReal.ofReal_le_ofReal (hvec β hβ x)

/-! ## `M013` -- linearity in the data -/

/-- **`M013`.** The regularized density trace is subtractive in the data: `Jeps` linearity
evaluated at the single fibre point `η = k t`. -/
theorem densityTrace_sub {ε : ℝ} (hε : 0 < ε) {a₁ a₂ : MixedCoeffField d d}
    (hm₁ : ∀ k : LatticeVec d, AEStronglyMeasurable (a₁ k) volume) (ha₁ : MixedCoeffL2 a₁)
    (hm₂ : ∀ k : LatticeVec d, AEStronglyMeasurable (a₂ k) volume) (ha₂ : MixedCoeffL2 a₂)
    (t : ℝ) (k : LatticeVec d) :
    densityTrace ε (a₁ - a₂) t k = densityTrace ε a₁ t k - densityTrace ε a₂ t k := by
  rw [densityTrace_def, densityTrace_def, densityTrace_def]
  exact Jeps_sub hε hm₁ ha₁ hm₂ ha₂ k (t • latticeToEuclidean k)

/-- **`M013`.** The field Fourier coefficient is subtractive in the data: the `-i kⱼ Ŵ(k)` prefactor
is data-independent, so `densityTrace_sub` passes straight through. -/
theorem fieldCoeff_sub {ε : ℝ} (hε : 0 < ε) (W : LatticeVec d → ℂ)
    {a₁ a₂ : MixedCoeffField d d}
    (hm₁ : ∀ k : LatticeVec d, AEStronglyMeasurable (a₁ k) volume) (ha₁ : MixedCoeffL2 a₁)
    (hm₂ : ∀ k : LatticeVec d, AEStronglyMeasurable (a₂ k) volume) (ha₂ : MixedCoeffL2 a₂)
    (t : ℝ) (k : LatticeVec d) :
    fieldCoeff ε W (a₁ - a₂) t k = fieldCoeff ε W a₁ t k - fieldCoeff ε W a₂ t k := by
  funext j
  rw [Pi.sub_apply, fieldCoeff_apply, fieldCoeff_apply, fieldCoeff_apply,
      densityTrace_sub hε hm₁ ha₁ hm₂ ha₂ t k]
  ring

/-- **`M013`, the field `map_sub`.** The field is subtractive in the data.

The only content beyond `fieldCoeff_sub` is that the Fourier series may be *split*, which needs
both series to converge separately -- supplied by `field_coeff_coordSummable` at weight `m = 0`.
This is the linearity half of **`eq:P00A-field-difference`**; the labelled display's norm half is
slice 9's `pullbackField_lipschitz_diff`. -/
theorem field_sub {ε : ℝ} (W : LatticeVec d → ℂ) {C_W γW : ℝ}
    (q : ℕ) (hε : 0 < ε) (hq : d < 2 * q) (T : ℝ) (hC_W : 0 < C_W)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + γW)))
    {a₁ a₂ : MixedCoeffField d d}
    (hm₁ : ∀ k : LatticeVec d, AEStronglyMeasurable (a₁ k) volume) (ha₁ : MixedCoeffL2 a₁)
    (hm₂ : ∀ k : LatticeVec d, AEStronglyMeasurable (a₂ k) volume) (ha₂ : MixedCoeffL2 a₂)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) (x : X d) :
    field ε W (a₁ - a₂) t x = field ε W a₁ t x - field ε W a₂ t x := by
  funext j
  have hsum : ∀ (a : MixedCoeffField d d),
      (∀ k : LatticeVec d, AEStronglyMeasurable (a k) volume) → MixedCoeffL2 a →
      Summable (fun k : LatticeVec d => fieldCoeff ε W a t k j * fourierMode k x) := by
    intro a hm ha
    have h0 := field_coeff_coordSummable W q hε hq T hC_W hW a hm ha t ht j 0
    simp only [pow_zero, mul_one] at h0
    refine Summable.of_norm_bounded (h0.mul_right (fourierModeNormalization d)) (fun k => ?_)
    have hnk : ‖fieldCoeff ε W a t k j * fourierMode k x‖
        = ‖fieldCoeff ε W a t k j‖ * fourierModeNormalization d := by
      rw [norm_mul, norm_fourierMode]
    exact hnk.le
  simp only [field_apply, Pi.sub_apply]
  rw [← (hsum a₁ hm₁ ha₁).tsum_sub (hsum a₂ hm₂ ha₂)]
  refine tsum_congr (fun k => ?_)
  rw [fieldCoeff_sub hε W hm₁ ha₁ hm₂ ha₂ t k, Pi.sub_apply, sub_mul]

/-! ## `M006` -- the periodic `H^N_x` density Sobolev norm -/

/-- **`M006`, the `lemma_006` object.** The periodic `H^N_x` Sobolev norm squared of the regularized
density trace: the weighted `ℓ²` sum

    ‖ρ̂_ε[a](t,·)‖²_{H^N_x} = ∑_{k ∈ ℤ^d} (1+|k|²)^N · ‖ρ̂_ε[a](t,k)‖².

A `tsum`, hence total, with junk value `0` off summability; summability comes either abstractly from
`summable_densityHNorm_summand_of_le` or quantitatively from `M007`. The weight is
`latticeBracket k ^ (2N)` written out. -/
noncomputable def densityHNormSq (ε : ℝ) (a : MixedCoeffField d d) (t : ℝ) (N : ℕ) : ℝ :=
  ∑' k : LatticeVec d, (1 + latticeNorm k ^ 2) ^ N * ‖densityTrace ε a t k‖ ^ 2

/-- Each `H^N_x` summand is nonnegative: a nonnegative weight times a squared norm. -/
theorem densityHNorm_summand_nonneg (ε : ℝ) (a : MixedCoeffField d d) (t : ℝ) (N : ℕ)
    (k : LatticeVec d) :
    0 ≤ (1 + latticeNorm k ^ 2) ^ N * ‖densityTrace ε a t k‖ ^ 2 :=
  mul_nonneg (pow_nonneg (by positivity) N) (sq_nonneg _)

/-- **`M006` API.** The `H^N_x` norm squared is nonnegative, termwise under the `tsum`. -/
theorem densityHNormSq_nonneg (ε : ℝ) (a : MixedCoeffField d d) (t : ℝ) (N : ℕ) :
    0 ≤ densityHNormSq ε a t N :=
  tsum_nonneg (fun k => densityHNorm_summand_nonneg ε a t N k)

/-- **`M006` API, finiteness.** The `H^N_x` summand is summable as soon as it is dominated by a
summable majorant. The abstract handle; `M007` supplies the concrete Gaussian one. -/
theorem summable_densityHNorm_summand_of_le {ε : ℝ} {a : MixedCoeffField d d} {t : ℝ}
    {N : ℕ} {g : LatticeVec d → ℝ} (hg : Summable g)
    (hle : ∀ k : LatticeVec d,
      (1 + latticeNorm k ^ 2) ^ N * ‖densityTrace ε a t k‖ ^ 2 ≤ g k) :
    Summable (fun k : LatticeVec d =>
      (1 + latticeNorm k ^ 2) ^ N * ‖densityTrace ε a t k‖ ^ 2) :=
  Summable.of_nonneg_of_le (fun k => densityHNorm_summand_nonneg ε a t N k) hle hg

/-! ## `M007` -- the `H^N_x` density bound -/

/-- **`M007` / `lemma_006`.** `H^N_x` control of the regularized density trace: for every `q` with
`d + 2N < 2q` there are constants `C > 0` (the `L3` trace constant) and `S > 0` (the lattice sum,
realized through its pure-Gaussian majorant) with

    ‖ρ̂_ε[a](t,·)‖_{H^N_x} = √(densityHNormSq ε a t N) ≤ C · √S · ‖h‖_{L²}

for every data field `a` and every `t ∈ [0,T]`, uniformly in `t`.

Squaring the pointwise `L3` bound gives `(1+|k|²)^N (1+|k|)^{-2q} e^{-2cε²|k|²}`, and
`2N - 2q ≤ 0` makes the polynomial factor `≤ 1` at every `k` -- **including the origin**, which is
why no punctured-lattice split appears here. `C` is inherited from `densityTrace_bound` and is not
uniform in `ε`. -/
theorem densityTrace_HN_bound {ε : ℝ} (N q : ℕ) (hε : 0 < ε)
    (hq : d + 2 * N < 2 * q) (T : ℝ) :
    ∃ C > 0, ∃ S > 0, ∀ (a : MixedCoeffField d d)
      (_hmeas : ∀ k : LatticeVec d, AEStronglyMeasurable (a k) volume) (_ha : MixedCoeffL2 a)
      (t : ℝ) (_ht : t ∈ Set.Icc (0 : ℝ) T),
      Real.sqrt (densityHNormSq ε a t N) ≤ C * Real.sqrt S * mixedL2Norm a := by
  have hdq : d < 2 * q := by omega
  have hNq : N ≤ q := by omega
  obtain ⟨C, hC, c, hc, hbound⟩ := densityTrace_bound q hε hdq T
  have hc2 : 0 < 2 * c * ε ^ 2 :=
    mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hc) (pow_pos hε 2)
  refine ⟨C, hC, ∑' k : LatticeVec d,
    Real.exp (-(2 * c * ε ^ 2) * latticeNorm k ^ 2), ?_, ?_⟩
  · -- `S > 0`: nonnegative summable series with a strictly positive term at the origin
    exact (summable_exp_neg_mul_latticeNormSq hc2).tsum_pos (fun k => (Real.exp_pos _).le) 0
      (Real.exp_pos _)
  · intro a hmeas ha t ht
    have hmL0 : 0 ≤ mixedL2Norm a := mixedL2Norm_nonneg a
    have hle : ∀ k : LatticeVec d,
        (1 + latticeNorm k ^ 2) ^ N * ‖densityTrace ε a t k‖ ^ 2
          ≤ C ^ 2 * mixedL2Norm a ^ 2 * Real.exp (-(2 * c * ε ^ 2) * latticeNorm k ^ 2) := by
      intro k
      have hr0 : 0 ≤ latticeNorm k := latticeNorm_nonneg k
      have h1r : (0 : ℝ) < 1 + latticeNorm k := by linarith
      have hB := hbound a hmeas ha t ht k
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hB 2
      have hEsq : (Real.exp (-(c * ε ^ 2) * latticeNorm k ^ 2)) ^ 2
          = Real.exp (-(2 * c * ε ^ 2) * latticeNorm k ^ 2) := by
        have hexp : (-(2 * c * ε ^ 2) * latticeNorm k ^ 2)
            = (-(c * ε ^ 2) * latticeNorm k ^ 2) + (-(c * ε ^ 2) * latticeNorm k ^ 2) := by ring
        rw [hexp, Real.exp_add, ← pow_two]
      have hX : (1 + latticeNorm k) ^ (-(q : ℝ)) = ((1 + latticeNorm k) ^ q)⁻¹ := by
        rw [Real.rpow_neg h1r.le, Real.rpow_natCast]
      -- the polynomial factor is `≤ 1`: net exponent `2N - 2q ≤ 0` against a base `≥ 1`
      have hkey : (1 + latticeNorm k ^ 2) ^ N
          * ((1 + latticeNorm k) ^ (-(q : ℝ))) ^ 2 ≤ 1 := by
        rw [hX, inv_pow, ← pow_mul, ← div_eq_mul_inv, div_le_one (pow_pos h1r (q * 2))]
        calc (1 + latticeNorm k ^ 2) ^ N
            ≤ ((1 + latticeNorm k) ^ 2) ^ N := by
              apply pow_le_pow_left₀ (by positivity)
              nlinarith [hr0]
          _ = (1 + latticeNorm k) ^ (2 * N) := by rw [← pow_mul]
          _ ≤ (1 + latticeNorm k) ^ (q * 2) := pow_le_pow_right₀ (by linarith) (by omega)
      calc (1 + latticeNorm k ^ 2) ^ N * ‖densityTrace ε a t k‖ ^ 2
          ≤ (1 + latticeNorm k ^ 2) ^ N
              * (C * (1 + latticeNorm k) ^ (-(q : ℝ))
                  * Real.exp (-(c * ε ^ 2) * latticeNorm k ^ 2) * mixedL2Norm a) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq (pow_nonneg (by positivity) N)
        _ = ((1 + latticeNorm k ^ 2) ^ N * ((1 + latticeNorm k) ^ (-(q : ℝ))) ^ 2)
              * (C ^ 2 * mixedL2Norm a ^ 2
                  * (Real.exp (-(c * ε ^ 2) * latticeNorm k ^ 2)) ^ 2) := by ring
        _ ≤ 1 * (C ^ 2 * mixedL2Norm a ^ 2
                  * (Real.exp (-(c * ε ^ 2) * latticeNorm k ^ 2)) ^ 2) :=
            mul_le_mul_of_nonneg_right hkey (by positivity)
        _ = C ^ 2 * mixedL2Norm a ^ 2 * Real.exp (-(2 * c * ε ^ 2) * latticeNorm k ^ 2) := by
            rw [one_mul, hEsq]
    have hSg : Summable (fun k : LatticeVec d =>
        C ^ 2 * mixedL2Norm a ^ 2 * Real.exp (-(2 * c * ε ^ 2) * latticeNorm k ^ 2)) :=
      (summable_exp_neg_mul_latticeNormSq hc2).mul_left (C ^ 2 * mixedL2Norm a ^ 2)
    have hsummand : Summable (fun k : LatticeVec d =>
        (1 + latticeNorm k ^ 2) ^ N * ‖densityTrace ε a t k‖ ^ 2) :=
      summable_densityHNorm_summand_of_le hSg hle
    have hmain : densityHNormSq ε a t N
        ≤ C ^ 2 * mixedL2Norm a ^ 2
            * ∑' k : LatticeVec d, Real.exp (-(2 * c * ε ^ 2) * latticeNorm k ^ 2) := by
      have hEq : densityHNormSq ε a t N
          = ∑' k : LatticeVec d, (1 + latticeNorm k ^ 2) ^ N * ‖densityTrace ε a t k‖ ^ 2 := rfl
      rw [hEq]
      calc ∑' k : LatticeVec d, (1 + latticeNorm k ^ 2) ^ N * ‖densityTrace ε a t k‖ ^ 2
          ≤ ∑' k : LatticeVec d,
              C ^ 2 * mixedL2Norm a ^ 2
                * Real.exp (-(2 * c * ε ^ 2) * latticeNorm k ^ 2) :=
            Summable.tsum_le_tsum hle hsummand hSg
        _ = C ^ 2 * mixedL2Norm a ^ 2
              * ∑' k : LatticeVec d, Real.exp (-(2 * c * ε ^ 2) * latticeNorm k ^ 2) :=
            tsum_mul_left
    set S := ∑' k : LatticeVec d, Real.exp (-(2 * c * ε ^ 2) * latticeNorm k ^ 2) with hSdef
    have hSpos : 0 < S := by
      rw [hSdef]
      exact (summable_exp_neg_mul_latticeNormSq hc2).tsum_pos (fun k => (Real.exp_pos _).le) 0
        (Real.exp_pos _)
    have hCmL0 : 0 ≤ C * Real.sqrt S * mixedL2Norm a :=
      mul_nonneg (mul_nonneg hC.le (Real.sqrt_nonneg _)) hmL0
    calc Real.sqrt (densityHNormSq ε a t N)
        ≤ Real.sqrt (C ^ 2 * mixedL2Norm a ^ 2 * S) := Real.sqrt_le_sqrt hmain
      _ = Real.sqrt ((C * Real.sqrt S * mixedL2Norm a) ^ 2) := by
          congr 1
          rw [mul_pow, mul_pow, Real.sq_sqrt hSpos.le]; ring
      _ = C * Real.sqrt S * mixedL2Norm a := Real.sqrt_sq hCmL0

end

end FieldTrace
