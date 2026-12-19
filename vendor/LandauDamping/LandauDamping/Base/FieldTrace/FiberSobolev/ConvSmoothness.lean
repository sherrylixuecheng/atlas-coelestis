import Mathlib
import LandauDamping.Base.FieldTrace.FiberSobolev.KernelBounds

/-!
# Convolution smoothness and the derivative-on-kernel identity -- P00A `M008.d`, chunks B and P3

The `M008.d` deliverables: `J_eps a k = theta-hat_eps * S_eps a k` is `C^infinity`, and **every
iterated coordinate derivative of the convolution falls on the kernel**,

    d^alpha (theta-hat_eps * S)  =  (d^alpha theta-hat_eps) * S.

That identity is what makes the rest of `M008` possible: it converts a derivative of an object
about which nothing is known (`J_eps`, which involves the data `a`) into a derivative of an
object about which everything is known (the Gaussian kernel), leaving the data untouched under
the integral sign.

## Chunk B (`P2`): smoothness without compact support

`contDiff_convKernel` is general infrastructure, not specific to this packet: for a
`KernelBounded` kernel `H` and integrable `S`, the convolution is `C^infinity` and
`fderiv (H * S) = (fderiv H) * S`.

The proof is differentiation under the integral
(`hasFDerivAt_integral_of_dominated_of_fderiv_le`) with **dominator `M * ||S||`**, where `M` is
the uniform kernel-derivative bound from chunk A. This is precisely where `KernelBounded`
substitutes for compact support: the usual argument dominates by a compactly supported bump,
and here there is none, so a *uniform* bound at each order plays that role instead.

`contDiff_convKernel_aux` then runs a `C^n` induction whose statement is **generalised over the
codomain**, because differentiating once replaces the codomain `G` by `X N ->L[R] G`; without
that generalisation the induction hypothesis does not apply to the derivative.

## `P3`: reconciling the Frechet derivative with the packet's coordinate fold

Chunk B gives a *Frechet* derivative identity; the packet states everything with
`iteratedCoordDerivX`, a fold of directional derivatives. Bridging them takes two families of
lemmas, each a four-step induction (one coordinate, an iterate, a `foldr`, the multi-index):

* **`KernelBounded` is closed under coordinate derivatives** (`coordDerivBdd`,
  `iterateCoordDerivBdd`, `foldrCoordDerivBdd`) -- needed because the induction differentiates
  the *kernel* and must stay inside the hypothesis class;
* **coordinate derivatives commute with the convolution** (`coordDerivX_convKernel` up to
  `iteratedCoordDerivX_convKernel`).

Plus **translation invariance of the multi-derivative** (`iteratedCoordDerivX_comp_sub`): the
kernel appears as `theta-hat_eps (eta - xi)`, so a derivative in `eta` of the shifted kernel is
the shifted derivative. Four more inductions, same shape.

## The `Jeps` bridge -- **retired by the P11 slice-3 repair**

⚠ The three `Jeps` statements described in this section were **deleted** in P11 slice 3; the
paragraph is kept as the record of what they said and why the pullback shape was chosen. See the
section marker near the end of this file for the disposal note. Everything else in this module is
untouched: it is stated for an abstract `KernelBounded` kernel and an `L¹` weight and is
independent of the repair.

**`Jeps` is a convolution on `EuclideanSpace` in this repo, while `convKernel` lives on `X N`**,
so the two are related by the re-norming rather than by `rfl` as in the source.
`Jeps_comp_xToEuclidean_eq_convKernel` is that bridge: change variables in the integral along
the measure-preserving `xToEuclidean`, then use that the re-norming is *additive*
(`xToEuclidean (eta - xi) = xToEuclidean eta - xToEuclidean xi`) to turn the shifted argument
into a shift on `X N`.

Consequently the two deliverables are stated for the **pulled-back fibre**
`Jeps ε a k ∘ xToEuclidean`. That is the form slices 5-6 want anyway, because `S3RegX` is the
predicate the sup-embedding bridge (`S3RegE_of_S3RegX`) consumes -- see `GaussianKernelBounds`
for the full statement of that decision.

## Provenance

Migrated from `PDE/HarmonicAnalysis/FieldTrace/FiberSobolev.lean` lines 2334-2634 (milestone
`M008.d`, chunks B and P3, plus the final deliverables) at TestProject tag `phase4-reference`
(`d806e17`). Chunks B and P3 are verbatim -- they were already on `X N` and are stated for an
abstract `KernelBounded` kernel. The three `Jeps` statements are restated for the pullback.
-/

open MeasureTheory
open Geometry
open PeriodicBox
open CoordSobolev
open Filter Topology
open scoped BigOperators ENNReal NNReal ContDiff

namespace FieldTrace

noncomputable section

/-! ## Chunk B — non-compact-support convolution smoothness (P2) -/

variable {N : ℕ}
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G]
  [SMulCommClass ℝ ℂ G] [CompleteSpace G]

/-- The kernel convolution `η ↦ ∫ ξ, S ξ • H(η - ξ)` (general `ℂ`-scalar codomain `G`). -/
noncomputable def convKernel (H : X N → G) (S : X N → ℂ) : X N → G :=
  fun η => ∫ ξ : X N, S ξ • H (η - ξ)

theorem convKernel_apply (H : X N → G) (S : X N → ℂ) (η : X N) :
    convKernel H S η = ∫ ξ : X N, S ξ • H (η - ξ) := rfl

/-- `H` itself is globally bounded. -/
theorem KernelBounded.bddSelf {H : X N → G} (hH : KernelBounded H) :
    ∃ M : ℝ, ∀ x : X N, ‖H x‖ ≤ M := by
  obtain ⟨M, hM⟩ := hH.bdd 0
  exact ⟨M, fun x => by rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ)]; exact hM x⟩

/-- `fderiv H` is globally bounded. -/
theorem KernelBounded.bddFDeriv {H : X N → G} (hH : KernelBounded H) :
    ∃ M : ℝ, ∀ x : X N, ‖fderiv ℝ H x‖ ≤ M := by
  obtain ⟨M, hM⟩ := hH.bdd 1
  exact ⟨M, fun x => by rw [← norm_iteratedFDeriv_one (𝕜 := ℝ)]; exact hM x⟩

/-- `KernelBounded` is closed under `fderiv`. -/
theorem KernelBounded.fderivBdd {H : X N → G} (hH : KernelBounded H) :
    KernelBounded (fderiv ℝ H) := by
  refine ⟨hH.contDiff.fderiv_right (by simp), fun m => ?_⟩
  obtain ⟨M, hM⟩ := hH.bdd (m + 1)
  exact ⟨M, fun x => by rw [norm_iteratedFDeriv_fderiv (𝕜 := ℝ)]; exact hM x⟩

/-- **Core of P2.**  Differentiation under the integral with the derivative falling on the kernel:
`η ↦ ∫ ξ, S ξ • H(η - ξ)` has Fréchet derivative `∫ ξ, S ξ • fderiv H (η₀ - ξ)`. -/
theorem hasFDerivAt_convKernel {H : X N → G} (hH : KernelBounded H) {S : X N → ℂ}
    (hS : Integrable S) (η₀ : X N) :
    HasFDerivAt (convKernel H S) (∫ ξ : X N, S ξ • fderiv ℝ H (η₀ - ξ)) η₀ := by
  obtain ⟨M0, hM0⟩ := hH.bddSelf
  obtain ⟨M1, hM1⟩ := hH.bddFDeriv
  have hcontH : Continuous H := hH.contDiff.continuous
  have hcontFH : Continuous (fderiv ℝ H) := hH.contDiff.continuous_fderiv (by simp)
  have haesmF : ∀ η : X N, AEStronglyMeasurable (fun ξ : X N => S ξ • H (η - ξ)) volume := by
    intro η
    exact hS.aestronglyMeasurable.smul
      ((hcontH.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
  have haesmF' : AEStronglyMeasurable (fun ξ : X N => S ξ • fderiv ℝ H (η₀ - ξ)) volume :=
    hS.aestronglyMeasurable.smul
      ((hcontFH.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
  have hFint : Integrable (fun ξ : X N => S ξ • H (η₀ - ξ)) volume := by
    refine Integrable.mono' (hS.norm.const_mul M0) (haesmF η₀) ?_
    filter_upwards with ξ
    rw [norm_smul]
    calc ‖S ξ‖ * ‖H (η₀ - ξ)‖ ≤ ‖S ξ‖ * M0 := mul_le_mul_of_nonneg_left (hM0 _) (norm_nonneg _)
      _ = M0 * ‖S ξ‖ := by ring
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ)
    (F := fun (η : X N) (ξ : X N) => S ξ • H (η - ξ))
    (F' := fun (η : X N) (ξ : X N) => S ξ • fderiv ℝ H (η - ξ))
    (bound := fun ξ => M1 * ‖S ξ‖) (s := Set.univ) (univ_mem)
    (Filter.Eventually.of_forall haesmF) hFint haesmF' ?_ (hS.norm.const_mul M1) ?_
  · filter_upwards with ξ
    intro η _
    rw [norm_smul]
    calc ‖S ξ‖ * ‖fderiv ℝ H (η - ξ)‖ ≤ ‖S ξ‖ * M1 :=
          mul_le_mul_of_nonneg_left (hM1 _) (norm_nonneg _)
      _ = M1 * ‖S ξ‖ := by ring
  · filter_upwards with ξ
    intro η _
    have hsub : HasFDerivAt (fun z : X N => z - ξ) (ContinuousLinearMap.id ℝ (X N)) η :=
      (hasFDerivAt_id η).sub_const ξ
    have h2 : HasFDerivAt H (fderiv ℝ H (η - ξ)) (η - ξ) :=
      ((hH.contDiff.differentiable (by simp)) (η - ξ)).hasFDerivAt
    have h1 : HasFDerivAt (fun z : X N => H (z - ξ)) (fderiv ℝ H (η - ξ)) η := by
      have := h2.comp η hsub
      simpa using! this
    exact h1.const_smul (S ξ)

/-- `convKernel H S` is differentiable. -/
theorem differentiable_convKernel {H : X N → G} (hH : KernelBounded H) {S : X N → ℂ}
    (hS : Integrable S) : Differentiable ℝ (convKernel H S) :=
  fun η => (hasFDerivAt_convKernel hH hS η).differentiableAt

/-- The Fréchet derivative falls on the kernel:
`fderiv (convKernel H S) = convKernel (fderiv H) S`. -/
theorem fderiv_convKernel {H : X N → G} (hH : KernelBounded H) {S : X N → ℂ}
    (hS : Integrable S) : fderiv ℝ (convKernel H S) = convKernel (fderiv ℝ H) S := by
  funext η
  rw [(hasFDerivAt_convKernel hH hS η).fderiv]
  rfl

/-- Auxiliary `C^n` induction (over an arbitrary `ℂ`-scalar codomain, so the order can be lowered
onto `fderiv H`). -/
theorem contDiff_convKernel_aux {S : X N → ℂ} (hS : Integrable S) :
    ∀ (n : ℕ) {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G]
      [SMulCommClass ℝ ℂ G] [CompleteSpace G] (H : X N → G), KernelBounded H →
      ContDiff ℝ (n : WithTop ℕ∞) (convKernel H S) := by
  intro n
  induction n with
  | zero =>
    intro G _ _ _ _ _ H hH
    rw [Nat.cast_zero, contDiff_zero]
    exact (differentiable_convKernel hH hS).continuous
  | succ n ih =>
    intro G _ _ _ _ _ H hH
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨differentiable_convKernel hH hS, fun hω => absurd hω (by simp), ?_⟩
    rw [fderiv_convKernel hH hS]
    exact ih (fderiv ℝ H) hH.fderivBdd

/-- **P2.**  Non-compact-support convolution smoothness: for a `KernelBounded` kernel `H` and an
integrable `S`, `convKernel H S` is `C^∞`. -/
theorem contDiff_convKernel {H : X N → G} (hH : KernelBounded H) {S : X N → ℂ}
    (hS : Integrable S) : ContDiff ℝ ∞ (convKernel H S) :=
  contDiff_infty.mpr (fun n => contDiff_convKernel_aux hS n H hH)

/-- The kernel convolution integrand is integrable (Gaussian-bounded kernel × `L¹` weight). -/
theorem integrable_smul_kernel {H : X N → G} (hH : KernelBounded H) {S : X N → ℂ}
    (hS : Integrable S) (η : X N) :
    Integrable (fun ξ : X N => S ξ • H (η - ξ)) volume := by
  obtain ⟨M0, hM0⟩ := hH.bddSelf
  refine Integrable.mono' (hS.norm.const_mul M0)
    (hS.aestronglyMeasurable.smul
      ((hH.contDiff.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)) ?_
  filter_upwards with ξ
  rw [norm_smul]
  calc ‖S ξ‖ * ‖H (η - ξ)‖ ≤ ‖S ξ‖ * M0 := mul_le_mul_of_nonneg_left (hM0 _) (norm_nonneg _)
    _ = M0 * ‖S ξ‖ := by ring

/-- `KernelBounded` is closed under post-composition with a continuous linear map. -/
theorem KernelBounded.clm_comp {G' : Type*} [NormedAddCommGroup G'] [NormedSpace ℝ G']
    (L : G →L[ℝ] G') {H : X N → G} (hH : KernelBounded H) :
    KernelBounded (fun x => L (H x)) := by
  refine ⟨L.contDiff.comp hH.contDiff, fun m => ?_⟩
  obtain ⟨M, hM⟩ := hH.bdd m
  refine ⟨‖L‖ * M, fun x => ?_⟩
  calc ‖iteratedFDeriv ℝ m (fun x => L (H x)) x‖
      = ‖iteratedFDeriv ℝ m (L ∘ H) x‖ := rfl
    _ ≤ ‖L‖ * ‖iteratedFDeriv ℝ m H x‖ :=
        L.norm_iteratedFDeriv_comp_left hH.contDiff.contDiffAt (mod_cast le_top)
    _ ≤ ‖L‖ * M := mul_le_mul_of_nonneg_left (hM x) (norm_nonneg _)

/-! ### Coordinate-derivative smoothness on `X N` (ℂ-valued) -/

theorem contDiff_coordDerivX (j : Fin N) {H : X N → ℂ} (hH : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ (coordDerivX j H) := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ H) := hH.fderiv_right (by simp)
  have hrw : coordDerivX j H
      = (ContinuousLinearMap.apply ℝ ℂ (Pi.single j (1 : ℝ))) ∘ (fderiv ℝ H) := rfl
  rw [hrw]
  exact (ContinuousLinearMap.apply ℝ ℂ (Pi.single j (1 : ℝ))).contDiff.comp h1

theorem contDiff_iterate_coordDerivX (j : Fin N) (m : ℕ) {H : X N → ℂ} (hH : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ ((coordDerivX j)^[m] H) := by
  induction m with
  | zero => simpa using hH
  | succ m ih => rw [Function.iterate_succ_apply']; exact contDiff_coordDerivX j ih

theorem contDiff_foldDerivX (l : List (Fin N)) (β : Fin N → ℕ) {H : X N → ℂ}
    (hH : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ (l.foldr (fun j g => (coordDerivX j)^[β j] g) H) := by
  induction l with
  | nil => simpa using hH
  | cons a t ih => rw [List.foldr_cons]; exact contDiff_iterate_coordDerivX a (β a) ih

/-! ### `KernelBounded` closure under coordinate derivatives -/

theorem KernelBounded.coordDerivBdd {H : X N → ℂ} (hH : KernelBounded H) (j : Fin N) :
    KernelBounded (coordDerivX j H) :=
  hH.fderivBdd.clm_comp (ContinuousLinearMap.apply ℝ ℂ (Pi.single j (1 : ℝ)))

theorem KernelBounded.iterateCoordDerivBdd {H : X N → ℂ} (hH : KernelBounded H) (j : Fin N)
    (m : ℕ) : KernelBounded ((coordDerivX j)^[m] H) := by
  induction m with
  | zero => simpa using hH
  | succ m ih => rw [Function.iterate_succ_apply']; exact ih.coordDerivBdd j

theorem KernelBounded.foldrCoordDerivBdd (l : List (Fin N)) (α : Fin N → ℕ) {H : X N → ℂ}
    (hH : KernelBounded H) :
    KernelBounded (l.foldr (fun j g => (coordDerivX j)^[α j] g) H) := by
  induction l with
  | nil => simpa using hH
  | cons a t ih => rw [List.foldr_cons]; exact ih.iterateCoordDerivBdd a (α a)

/-! ### P3 — coordinate derivatives fall on the kernel -/

theorem coordDerivX_convKernel {H : X N → ℂ} (hH : KernelBounded H) {S : X N → ℂ}
    (hS : Integrable S) (j : Fin N) :
    coordDerivX j (convKernel H S) = convKernel (coordDerivX j H) S := by
  funext η
  have hint : Integrable (fun ξ : X N => S ξ • fderiv ℝ H (η - ξ)) volume :=
    integrable_smul_kernel hH.fderivBdd hS η
  rw [coordDerivX_def, fderiv_convKernel hH hS, convKernel_apply,
      ContinuousLinearMap.integral_apply hint, convKernel_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun ξ => ?_))
  simp only [ContinuousLinearMap.smul_apply, coordDerivX_def]

theorem iterate_coordDerivX_convKernel {H : X N → ℂ} (hH : KernelBounded H) {S : X N → ℂ}
    (hS : Integrable S) (j : Fin N) (m : ℕ) :
    (coordDerivX j)^[m] (convKernel H S) = convKernel ((coordDerivX j)^[m] H) S := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih,
        coordDerivX_convKernel (hH.iterateCoordDerivBdd j m) hS j, Function.iterate_succ_apply']

theorem foldr_coordDerivX_convKernel (l : List (Fin N)) (α : Fin N → ℕ) {H : X N → ℂ}
    (hH : KernelBounded H) {S : X N → ℂ} (hS : Integrable S) :
    l.foldr (fun j g => (coordDerivX j)^[α j] g) (convKernel H S)
      = convKernel (l.foldr (fun j g => (coordDerivX j)^[α j] g) H) S := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.foldr_cons, ih,
        iterate_coordDerivX_convKernel (hH.foldrCoordDerivBdd t α) hS a (α a), List.foldr_cons]

theorem iteratedCoordDerivX_convKernel (α : Fin N → ℕ) {H : X N → ℂ} (hH : KernelBounded H)
    {S : X N → ℂ} (hS : Integrable S) :
    iteratedCoordDerivX α (convKernel H S) = convKernel (iteratedCoordDerivX α H) S := by
  rw [iteratedCoordDerivX, iteratedCoordDerivX]
  exact foldr_coordDerivX_convKernel (List.finRange N) α hH hS

/-! ### Translation invariance of the coordinate multi-derivative -/

theorem coordDerivX_comp_sub (j : Fin N) {H : X N → ℂ} (hH : Differentiable ℝ H) (ξ : X N) :
    coordDerivX j (fun η' => H (η' - ξ)) = fun η => coordDerivX j H (η - ξ) := by
  funext η
  have hsub : HasFDerivAt (fun z : X N => z - ξ) (ContinuousLinearMap.id ℝ (X N)) η :=
    (hasFDerivAt_id η).sub_const ξ
  have h2 : HasFDerivAt H (fderiv ℝ H (η - ξ)) (η - ξ) := (hH (η - ξ)).hasFDerivAt
  have hcomp : HasFDerivAt (fun z : X N => H (z - ξ)) (fderiv ℝ H (η - ξ)) η := by
    have := h2.comp η hsub; simpa using! this
  rw [coordDerivX_def, hcomp.fderiv]
  rfl

theorem iterate_coordDerivX_comp_sub (j : Fin N) (m : ℕ) {H : X N → ℂ} (hH : ContDiff ℝ ∞ H)
    (ξ : X N) :
    (coordDerivX j)^[m] (fun η' => H (η' - ξ)) = fun η => (coordDerivX j)^[m] H (η - ξ) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih,
        coordDerivX_comp_sub j ((contDiff_iterate_coordDerivX j m hH).differentiable (by simp)) ξ,
        Function.iterate_succ_apply']

theorem foldr_coordDerivX_comp_sub (l : List (Fin N)) (α : Fin N → ℕ) {H : X N → ℂ}
    (hH : ContDiff ℝ ∞ H) (ξ : X N) :
    l.foldr (fun j g => (coordDerivX j)^[α j] g) (fun η' => H (η' - ξ))
      = fun η => (l.foldr (fun j g => (coordDerivX j)^[α j] g) H) (η - ξ) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.foldr_cons, ih,
        iterate_coordDerivX_comp_sub a (α a) (contDiff_foldDerivX t α hH) ξ, List.foldr_cons]

theorem iteratedCoordDerivX_comp_sub (α : Fin N → ℕ) {H : X N → ℂ} (hH : ContDiff ℝ ∞ H)
    (ξ : X N) :
    iteratedCoordDerivX α (fun η' => H (η' - ξ)) = fun η => iteratedCoordDerivX α H (η - ξ) := by
  rw [iteratedCoordDerivX, iteratedCoordDerivX]
  exact foldr_coordDerivX_comp_sub (List.finRange N) α hH ξ


/-! ## `M008.d` -- the three `Jeps` deliverables, **retired by the P11 slice-3 repair**

`Jeps_comp_xToEuclidean_eq_convKernel`, `contDiff_Jeps` and `iteratedCoordDerivX_Jeps` stood here
until P11 slice 3. All three were consumed by `convKernel`'s hypothesis `Integrable S` -- supplied
by `Seps_integrable`, i.e. by the *Gaussian × L²* shape of the pre-repair inner factor. The
repaired `Jeps` convolves against the bare coefficient `a k`, for which `MixedCoeffL2` gives only
`L²`, so `contDiff_convKernel` no longer applies: `KernelBounded`'s dominator is `M · ‖S‖`, which
is integrable exactly when `S ∈ L¹`.

`Seps_integrable`'s own docstring names the obstruction -- *"at `ε = 0` the fibre is `a k`, which
is `L²` but need not be `L¹`"* -- and the repair is that degeneration.

The three statements are **not false**; restoring them would need a Gaussian-domination kernel
class and a parallel `L²`-data convolution calculus (~400-600 lines), and the whole `∂^α J_ε`
sub-chain they feed has **no consumer** once `densityTrace_bound` is proved directly from
`FieldTrace.norm_Jeps_le`. Priced and declined at the P11 slice-3 gate; see `FiberBounds.lean`'s
disposal note and `HeatConv.lean`.

**Everything above this line is untouched and stays general**: `convKernel`, `KernelBounded` and
the P2/P3 calculus are stated for an abstract kernel and an `L¹` weight, and are correct as such.
-/


end

end FieldTrace
