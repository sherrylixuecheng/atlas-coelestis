import Mathlib
import LandauDamping.Base.CoordSobolev.FrechetFromCoord
import LandauDamping.Base.CoordSobolev.Linearity

/-!
# Keystone 2, part 1 - smoothness of a parametric interval integral

Mathlib concludes `HasFDerivAt` for a parametric integral
(`Analysis/Calculus/ParametricIntegral.lean`, `ParametricIntervalIntegral.lean`) and **nothing
above it**: there is no `contDiff_integral` anywhere in Mathlib, and none in either repository
(searched 2026-08-23). This module supplies

    ContDiff ℝ ∞ (fun x => ∫ s in t0..t, F s x)

from all-order uniform derivative bounds on the integrand. It is the second of the two keystones the
moment hierarchy needs; the first (`CoordSobolev.contDiff_tsum_of_iteratedCoordDerivX_le`,
`FrechetFromCoord.lean`) handles the *limit* of a Picard iteration, and this one handles its
*summands*, which are differences of Duhamel integrals.

`Base/CoordSobolev/ParamIntegralCoord.lean` is the companion: the same statement with hypotheses in
coordinate-derivative form, plus `∂_x^β` under the integral sign. The split is by size only.

## The two declarations

1. `hasFDerivAt_intervalIntegral_of_uniform_deriv_bound'` - the interchange, at general spaces.
2. `contDiff_intervalIntegral_of_iteratedFDeriv_bound` - the induction on the order. This is the
   theorem the module exists for.

Nothing here mentions the shape of the integrand: the hypotheses are a `ContDiff ℝ ∞` integrand,
continuity in the *time* of each derivative at a frozen point, and a bound on each derivative
uniform in the time and the point. A **constant-in-time** dominator is admissible at each order
because the interval of integration is finite - the same reason
`Limit.hasFDerivAt_intervalIntegral_of_uniform_deriv_bound` can use one.

## One disclosed helper adjustment

Neither declaration carries a source `label:`, so this is an infrastructure decision and no fidelity
verdict is involved. Recorded because a later reader will compare against the blueprint's item text.

* **Item 2 is stated at a single universe** (`{E G : Type u}`) rather than at two independent
  universes. The induction step applies the statement at `G' := E →L[ℝ] G`, which lives in
  `Type (max u v)`; with two independent universes the induction is not expressible. Every call site
  is `Type 0`, so the restriction is invisible.

## Interval and regime

Every base point `t0` and every endpoint `t` (no sign condition, no ordering), every real normed
parameter space, every real normed target (complete, for the Bochner integral to exist). **No
Landau-damping object appears anywhere in this module.**

## Promotion

Register entry `PROM-P20b-param-integral`: both declarations are general-purpose and belong in
`AnalysisBase`.

⚠ Item 1 **overlaps `PROM-P20b-analysis-atoms`**: it is the `(E, G)`-generalization of the landed
`Limit.hasFDerivAt_intervalIntegral_of_uniform_deriv_bound` (`Limit/Existence/Interchange.lean`),
which that batch already carries. The two are the *same* promotion and must move together; do not
file item 1 separately. The landed `Limit.` version is left untouched.

## Source

No source label. This is infrastructure: `IntakeTex/P00_regularized_profile_vp_gwp_pedantic.tex`'s
`eq:reg-profile` is what consumes it, through `Limit/Existence/HiPicard.lean`, but no statement here
transcribes a source statement.
-/

open Geometry
open CoordSobolev
open FieldTrace
open MeasureTheory
open scoped BigOperators ContDiff

namespace CoordSobolev

noncomputable section

universe u

/-! ## Item 1 — the interchange, at general spaces -/

/-- **The parametric-integral interchange, at general spaces.**

If the integrand is differentiable in the parameter at every time of the interval, with a derivative
bounded **uniformly in the time and the parameter**, then the integral is differentiable and

    ∂_x ∫_{t0}^t F(s, x) ds = ∫_{t0}^t ∂_x F(s, x) ds .

This is the landed `Limit.hasFDerivAt_intervalIntegral_of_uniform_deriv_bound` with `ℂ` replaced by
`G` and `EuclideanSpace ℝ (Fin d)` by `E`; both Mathlib inputs
(`hasFDerivAt_integral_of_dominated_loc_of_lip_interval`,
`Convex.lipschitzOnWith_of_nnnorm_hasFDerivWithin_le`) are already general in the spaces and in the
base point, so the generalization costs nothing. **A constant dominator is admissible because the
time interval is finite.**

The generalization is needed because item 2 applies this at `G := E →L[ℝ] G'`, iterated.

Faithfulness: exact (an analysis fact; no source label). -/
theorem hasFDerivAt_intervalIntegral_of_uniform_deriv_bound' {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] {t0 t B : ℝ} {F : ℝ → E → G} {F' : ℝ → E → (E →L[ℝ] G)} (x₀ : E)
    (hmeas : ∀ x : E, AEStronglyMeasurable (fun s => F s x) (volume.restrict (Set.uIoc t0 t)))
    (hint : IntervalIntegrable (fun s => F s x₀) volume t0 t)
    (hmeas' : AEStronglyMeasurable (fun s => F' s x₀) (volume.restrict (Set.uIoc t0 t)))
    (hderiv : ∀ s ∈ Set.uIoc t0 t, ∀ x : E, HasFDerivAt (F s) (F' s x) x)
    (hbound : ∀ s ∈ Set.uIoc t0 t, ∀ x : E, ‖F' s x‖ ≤ B) :
    HasFDerivAt (fun x => ∫ s in t0..t, F s x) (∫ s in t0..t, F' s x₀) x₀ := by
  have hmset : MeasurableSet (Set.uIoc t0 t) := measurableSet_uIoc
  have hlip : ∀ᵐ s ∂(volume.restrict (Set.uIoc t0 t)),
      LipschitzOnWith (Real.nnabs B) (fun x => F s x) Set.univ := by
    filter_upwards [ae_restrict_mem hmset] with s hs
    refine (convex_univ (𝕜 := ℝ) (E := E))
      |>.lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
      (f := fun x => F s x) (f' := fun x => F' s x) ?_ ?_
    · intro x _
      exact (hderiv s hs x).hasFDerivWithinAt
    · intro x _
      rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_nnabs]
      exact le_trans (hbound s hs x) (le_abs_self B)
  have hdiff : ∀ᵐ s ∂(volume.restrict (Set.uIoc t0 t)),
      HasFDerivAt (fun x => F s x) (F' s x₀) x₀ := by
    filter_upwards [ae_restrict_mem hmset] with s hs
    exact hderiv s hs x₀
  have hmain := hasFDerivAt_integral_of_dominated_loc_of_lip_interval
    (F := fun x s => F s x) (F' := fun s => F' s x₀) (bound := fun _ : ℝ => B)
    (s := Set.univ) (x₀ := x₀) (a := t0) (b := t)
    Filter.univ_mem (Filter.Eventually.of_forall hmeas) hint hmeas' hlip
    intervalIntegrable_const hdiff
  exact hmain.2

/-! ## Item 2 — the induction on the order -/

/-- The order-`0` extraction: continuity in the time of the integrand itself, read off the
order-`0` slot of item 2's continuity package through `iteratedFDeriv_zero_eq_comp`. -/
private theorem continuousOn_of_iteratedFDeriv_zero {E G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] {t0 t : ℝ} {F : ℝ → E → G}
    (hcont : ∀ (m : ℕ) (x : E),
      ContinuousOn (fun s => iteratedFDeriv ℝ m (F s) x) (Set.uIcc t0 t)) (x : E) :
    ContinuousOn (fun s => F s x) (Set.uIcc t0 t) := by
  have h := hcont 0 x
  have heq : (fun s => F s x)
      = fun s => (continuousMultilinearCurryFin0 ℝ E G) (iteratedFDeriv ℝ 0 (F s) x) := by
    funext s
    rw [iteratedFDeriv_zero_eq_comp]
    simp
  rw [heq]
  exact (continuousMultilinearCurryFin0 ℝ E G).continuous.comp_continuousOn h

/-- The continuity package transported to `fderiv`, one order up: the order-`(m+1)` slot of the
package is the order-`m` slot of `fderiv`'s package, across the linear isometry of
`iteratedFDeriv_succ_eq_comp_right`. -/
private theorem continuousOn_iteratedFDeriv_fderiv {E G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] {t0 t : ℝ} {F : ℝ → E → G}
    (hcont : ∀ (m : ℕ) (x : E),
      ContinuousOn (fun s => iteratedFDeriv ℝ m (F s) x) (Set.uIcc t0 t)) (m : ℕ) (x : E) :
    ContinuousOn (fun s => iteratedFDeriv ℝ m (fderiv ℝ (F s)) x) (Set.uIcc t0 t) := by
  have h := hcont (m + 1) x
  have heq : (fun s => iteratedFDeriv ℝ m (fderiv ℝ (F s)) x)
      = fun s => (continuousMultilinearCurryRightEquiv' ℝ m E G)
          (iteratedFDeriv ℝ (m + 1) (F s) x) := by
    funext s
    rw [iteratedFDeriv_succ_eq_comp_right]
    simp
  rw [heq]
  exact (continuousMultilinearCurryRightEquiv' ℝ m E G).continuous.comp_continuousOn h

/-- The order-`1` extraction: continuity in the time of `fderiv`, the order-`0` extraction applied
to `fderiv`'s own package. -/
private theorem continuousOn_fderiv_of_iteratedFDeriv_one {E G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] {t0 t : ℝ} {F : ℝ → E → G}
    (hcont : ∀ (m : ℕ) (x : E),
      ContinuousOn (fun s => iteratedFDeriv ℝ m (F s) x) (Set.uIcc t0 t)) (x : E) :
    ContinuousOn (fun s => fderiv ℝ (F s) x) (Set.uIcc t0 t) :=
  continuousOn_of_iteratedFDeriv_zero (continuousOn_iteratedFDeriv_fderiv hcont) x

/-- Item 1 fed by item 2's hypothesis package: the derivative of the integral is the integral of
the derivative, at every point. Used at both ends of the induction. -/
private theorem hasFDerivAt_intervalIntegral_of_package {E G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] {t0 t : ℝ}
    {F : ℝ → E → G} {B : ℕ → ℝ}
    (hsm : ∀ s ∈ Set.uIcc t0 t, ContDiff ℝ ∞ (F s))
    (hcont : ∀ (m : ℕ) (x : E),
      ContinuousOn (fun s => iteratedFDeriv ℝ m (F s) x) (Set.uIcc t0 t))
    (hbd : ∀ (m : ℕ), ∀ s ∈ Set.uIcc t0 t, ∀ x : E, ‖iteratedFDeriv ℝ m (F s) x‖ ≤ B m)
    (x₀ : E) :
    HasFDerivAt (fun x => ∫ s in t0..t, F s x) (∫ s in t0..t, fderiv ℝ (F s) x₀) x₀ := by
  refine hasFDerivAt_intervalIntegral_of_uniform_deriv_bound' (B := B 1)
    (F' := fun s x => fderiv ℝ (F s) x) x₀ (fun x => ?_) ?_ ?_ (fun s hs x => ?_)
    (fun s hs x => ?_)
  · exact (((continuousOn_of_iteratedFDeriv_zero hcont x).mono
      Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
  · exact (continuousOn_of_iteratedFDeriv_zero hcont x₀).intervalIntegrable
  · exact (((continuousOn_fderiv_of_iteratedFDeriv_one hcont x₀).mono
      Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
  · exact (((hsm s (Set.uIoc_subset_uIcc hs)).differentiable (by simp)) x).hasFDerivAt
  · have hnorm : ‖fderiv ℝ (F s) x‖ = ‖iteratedFDeriv ℝ 1 (F s) x‖ := by
      calc ‖fderiv ℝ (F s) x‖
          = ‖iteratedFDeriv ℝ 0 (fderiv ℝ (F s)) x‖ :=
            (norm_iteratedFDeriv_zero (f := fderiv ℝ (F s)) (x := x)).symm
        _ = ‖iteratedFDeriv ℝ 1 (F s) x‖ := norm_iteratedFDeriv_fderiv
    rw [hnorm]
    exact hbd 1 s (Set.uIoc_subset_uIcc hs) x

/-- The finite-order induction behind item 2, with the statement quantified over the target so that
the step may apply it at `E →L[ℝ] G`. -/
private theorem contDiff_nat_intervalIntegral {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {t0 t : ℝ} :
    ∀ (n : ℕ) (G : Type u) [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
      (F : ℝ → E → G) (B : ℕ → ℝ),
      (∀ s ∈ Set.uIcc t0 t, ContDiff ℝ ∞ (F s)) →
      (∀ (m : ℕ) (x : E), ContinuousOn (fun s => iteratedFDeriv ℝ m (F s) x) (Set.uIcc t0 t)) →
      (∀ (m : ℕ), ∀ s ∈ Set.uIcc t0 t, ∀ x : E, ‖iteratedFDeriv ℝ m (F s) x‖ ≤ B m) →
      ContDiff ℝ (n : WithTop ℕ∞) (fun x => ∫ s in t0..t, F s x) := by
  intro n
  induction n with
  | zero =>
      intro G _ _ _ F B hsm hcont hbd
      have hdiff : Differentiable ℝ (fun x => ∫ s in t0..t, F s x) := fun x₀ =>
        (hasFDerivAt_intervalIntegral_of_package hsm hcont hbd x₀).differentiableAt
      have h0 : ContDiff ℝ 0 (fun x => ∫ s in t0..t, F s x) :=
        contDiff_zero.mpr hdiff.continuous
      simpa using h0
  | succ n ih =>
      intro G _ _ _ F B hsm hcont hbd
      have hsm₁ : ∀ s ∈ Set.uIcc t0 t, ContDiff ℝ ∞ (fderiv ℝ (F s)) :=
        fun s hs => (hsm s hs).fderiv_right (by simp)
      have hbd₁ : ∀ (m : ℕ), ∀ s ∈ Set.uIcc t0 t, ∀ x : E,
          ‖iteratedFDeriv ℝ m (fderiv ℝ (F s)) x‖ ≤ (fun m => B (m + 1)) m := by
        intro m s hs x
        rw [norm_iteratedFDeriv_fderiv]
        exact hbd (m + 1) s hs x
      have hder : ContDiff ℝ (n : WithTop ℕ∞) (fun x => ∫ s in t0..t, fderiv ℝ (F s) x) :=
        ih (E →L[ℝ] G) (fun s => fderiv ℝ (F s)) (fun m => B (m + 1)) hsm₁
          (continuousOn_iteratedFDeriv_fderiv hcont) hbd₁
      have hstep : ContDiff ℝ ((n : WithTop ℕ∞) + 1) (fun x => ∫ s in t0..t, F s x) :=
        contDiff_succ_iff_hasFDerivAt.mpr
          ⟨fun x => ∫ s in t0..t, fderiv ℝ (F s) x, hder,
            fun x => hasFDerivAt_intervalIntegral_of_package hsm hcont hbd x⟩
      have hcast : ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 := by push_cast; ring
      rw [hcast]
      exact hstep

/-- **Keystone 2.** `ContDiff ℝ ∞` of a parametric interval integral, from all-order bounds on the
integrand's derivatives that are uniform in the time and the parameter.

`contDiff_infty` reduces this to every finite order, and the finite orders are an induction on the
order: at `n + 1`, `contDiff_succ_iff_hasFDerivAt` needs the derivative — which is item 1's integral
of `fderiv ℝ (F s)` — to be `ContDiff ℝ n`, and that is the inductive hypothesis at the target
`E →L[ℝ] G` with the bounds re-indexed by `norm_iteratedFDeriv_fderiv`.

**Mathlib has no `contDiff_integral`**: `Analysis/Calculus/ParametricIntegral.lean` and
`ParametricIntervalIntegral.lean` stop at `HasFDerivAt`. Searched, 2026-08-23.

⚠ Stated at a **single universe** — see the module docstring's helper-adjustment note.

Faithfulness: exact (an analysis fact; no source label). -/
theorem contDiff_intervalIntegral_of_iteratedFDeriv_bound {E G : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] {t0 t : ℝ}
    {F : ℝ → E → G} {B : ℕ → ℝ}
    (hsm : ∀ s ∈ Set.uIcc t0 t, ContDiff ℝ ∞ (F s))
    (hcont : ∀ (n : ℕ) (x : E),
      ContinuousOn (fun s => iteratedFDeriv ℝ n (F s) x) (Set.uIcc t0 t))
    (hbd : ∀ (n : ℕ), ∀ s ∈ Set.uIcc t0 t, ∀ x : E, ‖iteratedFDeriv ℝ n (F s) x‖ ≤ B n) :
    ContDiff ℝ ∞ (fun x => ∫ s in t0..t, F s x) :=
  contDiff_infty.mpr fun n => contDiff_nat_intervalIntegral n G F B hsm hcont hbd

end

end CoordSobolev
