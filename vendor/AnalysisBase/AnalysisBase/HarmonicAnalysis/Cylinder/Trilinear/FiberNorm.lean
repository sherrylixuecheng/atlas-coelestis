import AnalysisBase.HarmonicAnalysis.Cylinder.Internal.EuclideanVelocity
import AnalysisBase.HarmonicAnalysis.Cylinder.Plancherel.Slice

/-!
# Fiber and mixed `L²` norms of a bare coefficient family (P05b, milestone M001)

Wave C, the top of the cylinder-Fourier dependency graph: the fiber layer of the P05
**trilinear shift-convolution estimate**
(`TestProject/PDE/HarmonicAnalysis/TrilinearEstimate.lean`, milestone **M001** plus the per-mode
Hölder atom **M002.a**).

The datum of the estimate is a *bare function*
`F : (Fin d → ℤ) → EuclideanSpace ℝ (Fin n) → ℂ`, `F k η` being the velocity-frequency fiber of
the `k`-th lattice mode.  No summability and no square-integrability is assumed of it, which is
exactly why the estimate cannot be stated on `CoeffL2 d n` directly.  Two real-valued scalar
surfaces carry the whole analysis:

* `fiberL2 F k` — the `L²_η` norm of the `k`-th fiber;
* `mixedL2 F = √(∑' k, fiberL2 F k ^ 2)` — the mixed `ℓ²_k L²_η` norm.

## Relationship to `Cylinder/MixedL2.lean` — a near-name, not the same object

⚠️ `mixedL2` here is **not** `Cylinder/MixedL2.lean`.  That module defines the two *spaces*
`CylinderL2 d n` and `CoeffL2 d n` (and the measure `coeffMeasure d n`); it defines no function
called `mixedL2`, so there is no clash.  The two are nevertheless the same mathematics on the
overlap, and this file proves it:

* `fiberL2_eq_norm_coeffSlice` — for `a : CoeffL2 d n`, `fiberL2 (a ·, ·) k = ‖coeffSlice d n k a‖`;
* `mixedL2_eq_norm` — and `mixedL2 (a ·, ·) = ‖a‖`.

So `fiberL2`/`mixedL2` are precisely the **bare-function shadow** of the `CoeffL2` slice norm and
the `CoeffL2` norm.  They exist as separate names only because the trilinear estimate is stated
for raw functions, where no `Lp` element is available; the repo gains **no third real-valued `L²`
encoding**, and the two lemmas above are the machine-checkable certificate of that claim.

## Divergence from the source (Phase 3, slice 6, fork P3.6-F1-A/A2)

The source defines `fiberL2 F k := √(∫ η, ‖F k η‖ ^ 2)`, a Bochner integral.  Here it is the
Mathlib `L²` seminorm `(eLpNorm (F k) 2 volume).toReal`, which is what makes the two bridge lemmas
above provable at all.  The two definitions agree on **every a.e.-strongly-measurable fiber** —
including the non-`L²` case, where both are `0` — and `fiberL2_eq_sqrt_integral` is that
reconciliation certificate.  The single consequence is that `fiberL2_sq` carries an
`AEStronglyMeasurable` hypothesis the source's version does not have.  `mixedL2_sq` and
`fiberL2_sub_right` remain unconditional, and every theorem from `integral_norm_fiber_trilinear_le`
onwards already assumes `MemLp`, which implies the new hypothesis.

## Velocity dimension

Following fork **P3.6-F2-A**, everything here takes **independent** `{d n}`: no proof in this file
uses the velocity dimension, and the lattice index and the velocity space never meet.  The source's
statements are the instances at `n = d`.  The `n = d` weld appears only in the field-bound layer
downstream, where a `d`-vector is fed into the velocity slot.

## Main declarations

* `fiberL2`, `mixedL2` (M001) and their nonnegativity.
* `fiberL2_eq_sqrt_integral` — the reconciliation certificate against the source's Bochner form.
* `fiberL2_sq`, `mixedL2_sq` — the two norm identities.
* `fiberL2_sub_right` — velocity-shift invariance, hypothesis-free (slice 5's item E1).
* `fiberL2_eq_norm_coeffSlice`, `mixedL2_eq_norm` — the `CoeffL2` reuse certificates.
* `integral_norm_fiber_trilinear_le` (M002.a) — the per-mode Hölder atom.

No `Real.pi` and no periodic box occurs anywhere in this module or in its imports.
-/

namespace CylinderFourier

open MeasureTheory
open scoped ENNReal

variable {d n : ℕ}

/-! ## The two norms (milestone M001) -/

/-- **`L²_η` fiber norm.**  For a bare coefficient family
`F : (Fin d → ℤ) → EuclideanSpace ℝ (Fin n) → ℂ`, the velocity-frequency `L²` norm of the `k`-th
fiber, as a real number: `fiberL2 F k = ‖F k‖_{L²(dη)}`.

This is literally the Mathlib `L²` seminorm, not a new encoding: for `a : CoeffL2 d n` it *is*
`‖coeffSlice d n k a‖` (`fiberL2_eq_norm_coeffSlice`).  The source
(`PDE/HarmonicAnalysis/TrilinearEstimate.lean`) instead writes `√(∫ η, ‖F k η‖ ^ 2)`; the two
agree on every a.e.-strongly-measurable fiber, by `fiberL2_eq_sqrt_integral`. -/
noncomputable def fiberL2 (F : (Fin d → ℤ) → EuclideanSpace ℝ (Fin n) → ℂ) (k : Fin d → ℤ) : ℝ :=
  (eLpNorm (F k) 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))).toReal

/-- **Mixed `ℓ²_k L²_η` norm.**  `mixedL2 F = √(∑' k, fiberL2 F k ^ 2)`.

Not to be confused with the module `AnalysisBase.HarmonicAnalysis.Cylinder.MixedL2`, which defines
the two mixed `L²` *spaces* `CylinderL2 d n` and `CoeffL2 d n` and no function of this name.  The
two are bridged by `mixedL2_eq_norm`: on a genuine `a : CoeffL2 d n`, `mixedL2` is the `CoeffL2`
norm.  Here `F` is a bare function, so the `tsum` may diverge, in which case `mixedL2 F = 0`. -/
noncomputable def mixedL2 (F : (Fin d → ℤ) → EuclideanSpace ℝ (Fin n) → ℂ) : ℝ :=
  Real.sqrt (∑' k : Fin d → ℤ, fiberL2 F k ^ 2)

/-- The fiber norm is nonnegative. -/
theorem fiberL2_nonneg (F : (Fin d → ℤ) → EuclideanSpace ℝ (Fin n) → ℂ) (k : Fin d → ℤ) :
    0 ≤ fiberL2 F k :=
  ENNReal.toReal_nonneg

/-- The mixed norm is nonnegative. -/
theorem mixedL2_nonneg (F : (Fin d → ℤ) → EuclideanSpace ℝ (Fin n) → ℂ) : 0 ≤ mixedL2 F :=
  Real.sqrt_nonneg _

/-! ## Reconciliation with the source's Bochner-integral form -/

/-- **The reconciliation certificate for the `eLpNorm` re-basing (fork P3.6-F1-A).**  On an
a.e.-strongly-measurable fiber, the `L²` seminorm is the square root of the Bochner integral of
the squared pointwise norm — the source's own definition of `fiberL2`:

`fiberL2 F k = √(∫ η, ‖F k η‖ ^ 2)`.

Both branches are genuine.  If `F k ∈ L²`, this is `MemLp.eLpNorm_eq_integral_rpow_norm` at
`p = 2`.  If not, **both sides are `0`**: the left because `eLpNorm = ∞` and `(∞).toReal = 0`, the
right because `η ↦ ‖F k η‖ ^ 2` is then not integrable (`memLp_two_iff_integrable_sq_norm`, which
is where the measurability hypothesis is spent) and the Bochner integral of a non-integrable
function is `0` by convention. -/
theorem fiberL2_eq_sqrt_integral (F : (Fin d → ℤ) → EuclideanSpace ℝ (Fin n) → ℂ)
    (k : Fin d → ℤ)
    (hF : AEStronglyMeasurable (F k) (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    fiberL2 F k = Real.sqrt (∫ η, ‖F k η‖ ^ 2) := by
  by_cases hmem : MemLp (F k) 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))
  · have hrpow : (∫ η, ‖F k η‖ ^ ((2 : ℝ≥0∞).toReal)) = ∫ η, ‖F k η‖ ^ 2 := by
      simp only [ENNReal.toReal_ofNat]
      simp_rw [Real.rpow_two]
    rw [fiberL2, hmem.eLpNorm_eq_integral_rpow_norm two_ne_zero (by finiteness),
      ENNReal.toReal_ofReal (by rw [hrpow]; positivity), hrpow, Real.sqrt_eq_rpow]
    norm_num
  · have htop : eLpNorm (F k) 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) = ∞ := by
      by_contra hne
      exact hmem ((memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr (lt_top_iff_ne_top.mpr hne))
    have hint : ¬ Integrable (fun η => ‖F k η‖ ^ 2)
        (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
      rw [← memLp_two_iff_integrable_sq_norm hF]
      exact hmem
    rw [fiberL2, htop, integral_undef hint, ENNReal.toReal_top, Real.sqrt_zero]

/-- **Fiber norm identity (M001).**  `fiberL2 F k ^ 2 = ∫ η, ‖F k η‖ ^ 2`.

⚠️ **Disclosed divergence.**  The source's statement is hypothesis-free, because there `fiberL2`
*is* the square root of that Bochner integral.  Here `fiberL2` is the `L²` seminorm, so the
identity needs `hF : AEStronglyMeasurable (F k) volume` — the honest minimum, and true of every
fiber any consumer supplies (all downstream theorems assume `MemLp`, which is strictly stronger).
See `fiberL2_eq_sqrt_integral` for why the two readings agree. -/
theorem fiberL2_sq (F : (Fin d → ℤ) → EuclideanSpace ℝ (Fin n) → ℂ) (k : Fin d → ℤ)
    (hF : AEStronglyMeasurable (F k) (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    fiberL2 F k ^ 2 = ∫ η, ‖F k η‖ ^ 2 := by
  rw [fiberL2_eq_sqrt_integral F k hF,
    Real.sq_sqrt (integral_nonneg fun η => by positivity)]

/-- **Mixed norm identity (M001).**  `mixedL2 F ^ 2 = ∑' k, fiberL2 F k ^ 2`.

Unconditional, exactly as in the source: the summand is nonnegative, so the `tsum` is nonnegative
even when the family is not summable (in which case both sides are `0`). -/
theorem mixedL2_sq (F : (Fin d → ℤ) → EuclideanSpace ℝ (Fin n) → ℂ) :
    mixedL2 F ^ 2 = ∑' k : Fin d → ℤ, fiberL2 F k ^ 2 := by
  rw [mixedL2, Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _)]

/-- **Velocity-shift invariance of the fiber norm (M001, the P05a atom).**  Translating the
velocity-frequency argument of every fiber by a fixed `c` leaves each fiber `L²` norm unchanged:

`fiberL2 (fun k η => F k (η - c)) k = fiberL2 F k`.

For a.e.-strongly-measurable fibers this follows from measure-preserving translation.
For other fibers, both extended seminorms are infinite because the inverse translation also
preserves a.e. strong measurability. -/
theorem fiberL2_sub_right (F : (Fin d → ℤ) → EuclideanSpace ℝ (Fin n) → ℂ)
    (c : EuclideanSpace ℝ (Fin n)) (k : Fin d → ℤ) :
    fiberL2 (fun k η => F k (η - c)) k = fiberL2 F k := by
  rw [fiberL2, fiberL2]
  by_cases hF : AEStronglyMeasurable (F k) volume
  · rw [Internal.EuclideanVelocity.eLpNorm_sub_right (F k) hF c]
  · have hShift : ¬ AEStronglyMeasurable (fun η => F k (η - c)) volume := by
      intro h
      apply hF
      simpa only [Function.comp_def, sub_neg_eq_add, add_sub_cancel_right] using!
        h.comp_measurePreserving (measurePreserving_sub_right volume (-c))
    rw [eLpNorm_of_not_aestronglyMeasurable hShift, eLpNorm_of_not_aestronglyMeasurable hF]

/-! ## The `CoeffL2` reuse certificates

These two lemmas are the proof that the `eLpNorm` re-basing introduces **no third real-valued `L²`
encoding** into the repo: on a genuine coefficient field the two norms of this file are the
`Plancherel/Slice.lean` slice norm and the `CoeffL2` norm, on the nose. -/

/-- **Reuse certificate.**  On a coefficient field `a : CoeffL2 d n`, the bare-function fiber norm
is the `L²` norm of the coefficient slice: `fiberL2 (fun k η => a (k, η)) k = ‖coeffSlice d n k a‖`.
-/
theorem fiberL2_eq_norm_coeffSlice (a : CoeffL2 d n) (k : Fin d → ℤ) :
    fiberL2 (fun k η => (a : CoeffIndex d n → ℂ) (k, η)) k = ‖coeffSlice d n k a‖ := by
  rw [fiberL2, Lp.norm_def, eLpNorm_congr_ae (coeFn_coeffSlice a k)]

/-- **Reuse certificate.**  On a coefficient field `a : CoeffL2 d n`, the bare-function mixed norm
is the `CoeffL2` norm itself: `mixedL2 (fun k η => a (k, η)) = ‖a‖`.  Together with
`fiberL2_eq_norm_coeffSlice` this is the answer to "is `mixedL2` a third norm encoding?" — it is
not; it is the bare-function shadow of the `CoeffL2` norm. -/
theorem mixedL2_eq_norm (a : CoeffL2 d n) :
    mixedL2 (fun k η => (a : CoeffIndex d n → ℂ) (k, η)) = ‖a‖ := by
  rw [mixedL2]
  simp_rw [fiberL2_eq_norm_coeffSlice]
  rw [← normSq_eq_tsum_normSq_coeffSlice, Real.sqrt_sq (norm_nonneg a)]

/-! ## The per-mode Hölder atom (milestone M002.a) -/

/-- **Per-mode fiber bound (M002.a).**  For fibers `F`, `G`, a lattice symbol `H`, and *any*
per-mode velocity shift `c` (the intended instance being the P05 transport shift
`t • latticeToEuclidean ℓ`), the velocity-frequency integral of the pointwise triple product is
bounded by the product of the two fiber `L²` norms and `‖H ℓ‖`:

`∫ η, ‖F k η * H ℓ * G (k-ℓ) (η - c)‖ ≤ fiberL2 F k * ‖H ℓ‖ * fiberL2 G (k-ℓ)`.

Factor `‖H ℓ‖` out of the integrand, apply the `L²` Cauchy–Schwarz/Hölder inequality
(`integral_mul_le_Lp_mul_Lq_of_nonneg` at `p = q = 2`) to `|F(k,·)| · |G(k-ℓ, ·-c)|`, and identify
the two Hölder factors with the fiber norms via `fiberL2_eq_sqrt_integral` and `fiberL2_sub_right`.
The two `MemLp` hypotheses are the source's own. -/
theorem integral_norm_fiber_trilinear_le (F G : (Fin d → ℤ) → EuclideanSpace ℝ (Fin n) → ℂ)
    (H : (Fin d → ℤ) → ℂ) (c : EuclideanSpace ℝ (Fin n)) (k l : Fin d → ℤ)
    (hF : MemLp (F k) 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (hG : MemLp (G (k - l)) 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ∫ η, ‖F k η * H l * G (k - l) (η - c)‖ ≤ fiberL2 F k * ‖H l‖ * fiberL2 G (k - l) := by
  -- `L²` membership of the shifted `G`-fiber (velocity translation is measure preserving).
  have hGshift : MemLp (fun η => G (k - l) (η - c)) 2
      (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
    have h := hG.comp_measurePreserving
      (measurePreserving_sub_right (volume : Measure (EuclideanSpace ℝ (Fin n))) c)
    simpa only [Function.comp_def] using! h
  -- Repackage the two memberships at the `ENNReal.ofReal 2` exponent Hölder expects.
  have hFmem : MemLp (fun η => ‖F k η‖) (ENNReal.ofReal 2)
      (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
    rw [show ENNReal.ofReal 2 = 2 by norm_num]; exact hF.norm
  have hGmem : MemLp (fun η => ‖G (k - l) (η - c)‖) (ENNReal.ofReal 2)
      (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
    rw [show ENNReal.ofReal 2 = 2 by norm_num]; exact hGshift.norm
  -- Identify the two Hölder `rpow`-`2` factors with the `npow`-`2` fiber-norm surface.
  have hF2 : (∫ η, ‖F k η‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = fiberL2 F k := by
    rw [fiberL2_eq_sqrt_integral F k hF.aestronglyMeasurable, Real.sqrt_eq_rpow]
    simp_rw [Real.rpow_two]
  have hG2 : (∫ η, ‖G (k - l) (η - c)‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = fiberL2 G (k - l) := by
    rw [← fiberL2_sub_right G c (k - l),
      fiberL2_eq_sqrt_integral (fun k η => G k (η - c)) (k - l) hGshift.aestronglyMeasurable,
      Real.sqrt_eq_rpow]
    simp_rw [Real.rpow_two]
  -- Fiber Cauchy–Schwarz on `|F(k,·)| · |G(k-l, ·-c)|`.
  have key : ∫ η, ‖F k η‖ * ‖G (k - l) (η - c)‖ ≤ fiberL2 F k * fiberL2 G (k - l) := by
    have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))) Real.HolderConjugate.two_two
      (f := fun η => ‖F k η‖) (g := fun η => ‖G (k - l) (η - c)‖)
      (ae_of_all _ fun _ => norm_nonneg _) (ae_of_all _ fun _ => norm_nonneg _) hFmem hGmem
    calc ∫ η, ‖F k η‖ * ‖G (k - l) (η - c)‖
        ≤ (∫ η, ‖F k η‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
            * (∫ η, ‖G (k - l) (η - c)‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := hcs
      _ = fiberL2 F k * fiberL2 G (k - l) := by rw [hF2, hG2]
  -- Factor `‖H l‖` out of the triple-product integrand and close.
  have hnorm : (fun η => ‖F k η * H l * G (k - l) (η - c)‖)
      = fun η => ‖H l‖ * (‖F k η‖ * ‖G (k - l) (η - c)‖) := by
    funext η; rw [norm_mul, norm_mul]; ring
  calc ∫ η, ‖F k η * H l * G (k - l) (η - c)‖
      = ∫ η, ‖H l‖ * (‖F k η‖ * ‖G (k - l) (η - c)‖) := by rw [hnorm]
    _ = ‖H l‖ * ∫ η, ‖F k η‖ * ‖G (k - l) (η - c)‖ := integral_const_mul _ _
    _ ≤ ‖H l‖ * (fiberL2 F k * fiberL2 G (k - l)) := mul_le_mul_of_nonneg_left key (norm_nonneg _)
    _ = fiberL2 F k * ‖H l‖ * fiberL2 G (k - l) := by ring

end CylinderFourier
