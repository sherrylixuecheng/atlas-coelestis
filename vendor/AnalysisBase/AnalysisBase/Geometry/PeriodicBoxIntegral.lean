import AnalysisBase.Geometry.PeriodicBox
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The fundamental periodic box `[0, 2π]^d` and its Bochner integral

The representation layer for integration over the closed box
`periodicBox d = [0, 2π]^d ⊆ Geometry.X d`, together with the coordinate-`0`
Fubini peel that every dimension induction on the box consumes.

## Contents

* `periodicBox d` — the closed product box `[0, 2π]^d`, with `measurableSet_periodicBox`.
* `boxIntegral f` — the Bochner integral `∫ x, f x ∂(volume.restrict (periodicBox d))`
  of a `ℂ`-valued integrand.
* `volume_restrict_periodicBox_eq_pi` — the box-restricted Lebesgue measure *is* the
  product of the one-dimensional `[0, 2π]`-restricted measures.
* `cons_add` — the `Fin.cons` shift identity, peeling a translation through coordinate `0`.
* `boxIntegral_succ_eq_iterated` — the coordinate-`0` peel of an `(n+1)`-dimensional box
  integral into an outer `Set.Icc 0 (2π)` integral of an inner `n`-dimensional box integral.
* `integrable_cons_prod_of_integrable`, `integrable_cons_slice_ae` — the two integrability
  transfers the peel needs, on the product measure and on the a.e. slice.

## Which box is this?

`periodicBox d` is the **closed** box `[0, 2π]^d`.  The cylinder-Fourier layer's
`CylinderFourier.Internal.TorusBox.sourceBox d` is the **half-open** box `(0, 2π]^d`;
the two differ by a null set, and
`CylinderFourier.Internal.TorusBox.boxMeasure_eq_volume_restrict_periodicBox` proves that
the two restricted measures — hence every integral against them — are literally equal.
The closed spelling is kept here because the Fubini peel below slices against
`Set.Icc 0 (2π)`.

## Scope

This module is deliberately Fourier-free: no modes, no pairings, no coefficients, no
integration by parts, no quotient tori.
-/

namespace PeriodicBoxIntegral

open Geometry MeasureTheory

/-! ### The box and its integral -/

/-- The fundamental periodic box: the **closed** product box `[0, 2π]^d`, as a subset of
the coordinate space `Geometry.X d = Fin d → ℝ`. -/
noncomputable def periodicBox (d : ℕ) : Set (X d) :=
  Set.pi Set.univ fun _ : Fin d => Set.Icc 0 (2 * Real.pi)

/-- The periodic box is measurable: it is a countable product of intervals. -/
theorem measurableSet_periodicBox {d : ℕ} : MeasurableSet (periodicBox d) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Icc

/-- The Bochner integral of a `ℂ`-valued function over the fundamental periodic box,
taken against Lebesgue measure restricted to `periodicBox d`. -/
noncomputable def boxIntegral {d : ℕ} (f : X d → ℂ) : ℂ :=
  ∫ x, f x ∂(volume.restrict (periodicBox d))

/-! ### The box measure is a product measure -/

/-- The box-restricted Lebesgue measure on `[0, 2π]^n` is the product, over coordinates, of
the one-dimensional `[0, 2π]`-restricted Lebesgue measures.  This is the single identity
that turns every statement about `periodicBox` into a statement about `Measure.pi`. -/
theorem volume_restrict_periodicBox_eq_pi {n : ℕ} :
    (volume.restrict (periodicBox n) : Measure (X n))
      = Measure.pi (fun _ : Fin n => volume.restrict (Set.Icc (0 : ℝ) (2 * Real.pi))) := by
  rw [periodicBox, volume_pi, Measure.restrict_pi_pi]

/-! ### The coordinate-`0` peel -/

/-- `Fin.cons` shift identity: adding an arbitrary vector `a` to a `Fin.cons`-tuple peels
through coordinate `0`, leaving `Fin.cons (s + a 0) (y + Fin.tail a)`.  This is the form the
dimension induction consumes: with `H x = F (x + a)`, the slice `H (Fin.cons s y)` becomes
`F (Fin.cons (s + a 0) (y + Fin.tail a))`, exposing the coordinate-`0` shift `a 0` and the
tail shift `Fin.tail a` separately. -/
theorem cons_add {n : ℕ} (s : ℝ) (y : X n) (a : X (n + 1)) :
    (Fin.cons s y : X (n + 1)) + a = Fin.cons (s + a 0) (y + Fin.tail a) := by
  ext i
  refine Fin.cases ?_ ?_ i
  · simp
  · intro j; simp [Fin.tail]

/-- The inverse of the coordinate-`0` split `MeasurableEquiv.piFinSuccAbove … 0` is
`Fin.cons`. -/
private theorem consEquiv_symm_apply {n : ℕ} (s : ℝ) (z : X n) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm (s, z)
      = Fin.cons s z := by
  simp [Fin.consEquiv]

/-- The coordinate-`0` split is measure preserving from the `(n+1)`-box measure to the
product of the coordinate-`0` interval measure with the `n`-box measure.  Factored out
because both `boxIntegral_succ_eq_iterated` and `integrable_cons_prod_of_integrable` need
exactly this set-up. -/
private theorem consEquiv_measurePreserving {n : ℕ} :
    MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0)
      (volume.restrict (periodicBox (n + 1)) : Measure (X (n + 1)))
      ((volume.restrict (Set.Icc (0 : ℝ) (2 * Real.pi))).prod
        (volume.restrict (periodicBox n) : Measure (X n))) := by
  rw [volume_restrict_periodicBox_eq_pi (n := n + 1), volume_restrict_periodicBox_eq_pi (n := n)]
  exact measurePreserving_piFinSuccAbove
    (fun _ : Fin (n + 1) => volume.restrict (Set.Icc (0 : ℝ) (2 * Real.pi))) 0

/-- Transfer of box integrability across the coordinate-`0` peel: an integrand `H`
integrable on the `(n+1)`-box is integrable, as `fun p => H (Fin.cons p.1 p.2)`, on the
product of the coordinate-`0` measure `volume.restrict (Set.Icc 0 (2π))` with the
`n`-box measure. -/
theorem integrable_cons_prod_of_integrable {n : ℕ} (H : X (n + 1) → ℂ)
    (hH : Integrable H (volume.restrict (periodicBox (n + 1)))) :
    Integrable (fun p : ℝ × X n => H (Fin.cons p.1 p.2))
      ((volume.restrict (Set.Icc (0 : ℝ) (2 * Real.pi))).prod
        (volume.restrict (periodicBox n))) := by
  have hint := (consEquiv_measurePreserving (n := n)).symm.integrable_comp_of_integrable hH
  have hfun : (fun p : ℝ × X n => H (Fin.cons p.1 p.2))
      = fun p => H ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm p) := by
    funext p
    obtain ⟨s, z⟩ := p
    rw [consEquiv_symm_apply s z]
  rw [hfun]
  exact hint

/-- Coordinate-`0` peel of the `(n+1)`-dimensional box integral as an iterated integral: the
outer integral runs over the coordinate-`0` interval `Set.Icc 0 (2π)` against Lebesgue
measure, the inner integral over the `n`-dimensional box of the `Fin.cons s ·` slice. -/
theorem boxIntegral_succ_eq_iterated {n : ℕ} (H : X (n + 1) → ℂ)
    (hH : Integrable H (volume.restrict (periodicBox (n + 1)))) :
    boxIntegral H
      = ∫ s in Set.Icc (0 : ℝ) (2 * Real.pi),
          (∫ y, H (Fin.cons s y) ∂(volume.restrict (periodicBox n))) ∂volume := by
  have hmp := consEquiv_measurePreserving (n := n)
  have hint := hmp.symm.integrable_comp_of_integrable hH
  simp only [Function.comp_def] at hint
  have hcomp := hmp.integral_comp'
    (fun y => H ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm y))
  simp only [MeasurableEquiv.symm_apply_apply] at hcomp
  rw [boxIntegral, hcomp, integral_prod _ hint]
  simp only [consEquiv_symm_apply]

/-- Per-slice integrability (a.e. form): from box integrability of `H` on the `(n+1)`-box,
for almost every head value `s` the tail slice `y ↦ H (Fin.cons s y)` is integrable on the
`n`-box. -/
theorem integrable_cons_slice_ae {n : ℕ} (H : X (n + 1) → ℂ)
    (hH : Integrable H (volume.restrict (periodicBox (n + 1)))) :
    ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) (2 * Real.pi))),
      Integrable (fun y => H (Fin.cons s y)) (volume.restrict (periodicBox n)) := by
  have h := (integrable_cons_prod_of_integrable H hH).prod_right_ae
  simpa using h

end PeriodicBoxIntegral
