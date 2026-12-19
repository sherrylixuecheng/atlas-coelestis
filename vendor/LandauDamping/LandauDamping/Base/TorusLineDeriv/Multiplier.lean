import Mathlib
import LandauDamping.Base.TorusLineDeriv.Engine
import LandauDamping.Base.CoordSobolev.WordDeriv

/-!
# The periodic lift: a torus translation-line derivative **is** `coordDerivX` of the lift

This is the whole "two carriers" reconciliation for the *position* variable, and it is one
computation: `Internal.TorusBox.boxToTorus` is additive, so the translation line
`s ↦ boxToTorus x + torusShift (s • e_j)` of the torus is the coordinate line
`s ↦ boxToTorus (x + s • Pi.single j 1)` of the `2π`-box, and differentiating along it is
`CoordSobolev.coordDerivX j` of the lift.

Composed with `Base/TorusLineDeriv/Engine.lean`'s `mFourierCoeff_lineDeriv`, this gives

    mFourierCoeff Du k = i k_j · mFourierCoeff U k

for a `Du` presented as the **descent of the lift's coordinate derivative** — the form a caller
holding a physical field on the `2π`-box actually has.

## Why the descent hypothesis `hDu` is the right one, and why it is not a hidden strengthening

`mFourierCoeff_coordDerivX_lift` takes `Du : UnitAddTorus (Fin d) → ℂ` together with
`hDu : ∀ x, Du (boxToTorus x) = du x`. Since `boxToTorus` is surjective
(`surjective_boxToTorus`), `hDu` determines `Du` completely, and it is satisfiable exactly when
`du` is `2π`-periodic — which it is when `u` is a pullback along `boxToTorus`, by
`Geometry.periodic_coordinateDerivative`. Surjectivity is also what turns the caller's bound
`∀ x : Geometry.X d, ‖du x‖ ≤ C` into the bound on `Du` that the engine needs, with `C` still bound
outside everything.

## Layer

The box `↔` torus lift bridge; it consumes `AnalysisBase`'s `Internal/TorusBox.lean` and this
repository's `Base/CoordSobolev/`. Nothing here mentions a profile, a regularizer or Landau
damping, so it is a promotion candidate travelling with `M-4-pile`/`M-batch` (the `coordDerivX`
calculus outside `Base/CoordSobolev.lean`).
-/

open MeasureTheory Metric Filter Geometry
open scoped ENNReal Topology CylinderFourier

namespace CylinderFourier

noncomputable section

variable {d : ℕ}

/-! ## `boxToTorus` is additive, and surjective -/

/-- **D8.** `boxToTorus` is additive, in the mixed spelling the translation line needs: adding a
box vector `y` to the argument translates the torus point by `torusShift` of `y` read on the `ℓ²`
carrier. (`CoordSobolev.toEuclid` is the identity on coordinates, so `torusShift (toEuclid d y)` is
`boxToTorus y`.) -/
theorem boxToTorus_add (x y : Geometry.X d) :
    Internal.TorusBox.boxToTorus (x + y)
      = Internal.TorusBox.boxToTorus x + torusShift (CoordSobolev.toEuclid d y) := by
  funext i
  change (((x + y) i / (2 * Real.pi) : ℝ) : UnitAddCircle)
      = ((x i / (2 * Real.pi) : ℝ) : UnitAddCircle) + ((y i / (2 * Real.pi) : ℝ) : UnitAddCircle)
  rw [← AddCircle.coe_add]
  congr 1
  have hco : (x + y) i = x i + y i := rfl
  rw [hco]
  ring

/-- `boxToTorus` is surjective: every torus point has a `2π`-box representative. This is what makes
the descent hypothesis `hDu` of `mFourierCoeff_coordDerivX_lift` determine `Du`, and what transfers
a bound stated on the box to a bound on the torus. -/
theorem surjective_boxToTorus :
    Function.Surjective (Internal.TorusBox.boxToTorus (d := d)) := by
  intro z
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hsurj : ∀ w : UnitAddCircle, ∃ a : ℝ, (a : UnitAddCircle) = w := fun w =>
    QuotientAddGroup.mk_surjective w
  choose r hr using hsurj
  refine ⟨fun i => 2 * Real.pi * r (z i), ?_⟩
  funext i
  change (((2 * Real.pi * r (z i)) / (2 * Real.pi) : ℝ) : UnitAddCircle) = z i
  rw [show (2 * Real.pi * r (z i)) / (2 * Real.pi) = r (z i) by field_simp]
  exact hr (z i)

/-! ## The translation line of the torus is the coordinate line of the lift -/

/-- **D9. The torus translation-line derivative of a pullback *is* `coordDerivX` of the lift.**

For `u = U ∘ boxToTorus` differentiable at `x + s • e_j`,

    d/dσ |_{σ=s} U (boxToTorus x + torusShift (σ • e_j)) = (∂_{x_j} u) (x + s • e_j).

Stated at an arbitrary parameter `s` (not only `s = 0`), which is what the engine's ball-shaped
hypothesis consumes. Regime: `DifferentiableAt` at the one point — **no `ContDiff`, no periodicity
argument, no chart**. -/
theorem lineDeriv_lift_eq_coordDerivX (U : UnitAddTorus (Fin d) → ℂ) (j : Fin d)
    (x : Geometry.X d) (s : ℝ)
    (hdiff : DifferentiableAt ℝ (fun y : Geometry.X d => U (Internal.TorusBox.boxToTorus y))
      (x + s • (Pi.single j (1 : ℝ) : Geometry.X d))) :
    HasDerivAt (fun σ : ℝ => U (Internal.TorusBox.boxToTorus x +
        torusShift (σ • (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin d)))))
      (CoordSobolev.coordDerivX j (fun y : Geometry.X d => U (Internal.TorusBox.boxToTorus y))
        (x + s • (Pi.single j (1 : ℝ) : Geometry.X d))) s := by
  have htoE : ∀ σ : ℝ, CoordSobolev.toEuclid d (σ • (Pi.single j (1 : ℝ) : Geometry.X d))
      = σ • (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin d)) := by
    intro σ
    rw [map_smul, CoordSobolev.toEuclid_single]
  have hline : ∀ σ : ℝ, Internal.TorusBox.boxToTorus (x + σ • (Pi.single j (1 : ℝ) : Geometry.X d))
      = Internal.TorusBox.boxToTorus x
        + torusShift (σ • (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin d))) := by
    intro σ
    rw [boxToTorus_add x (σ • (Pi.single j (1 : ℝ) : Geometry.X d)), htoE σ]
  have hfun : (fun σ : ℝ => U (Internal.TorusBox.boxToTorus x +
      torusShift (σ • (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin d)))))
      = fun σ : ℝ =>
        U (Internal.TorusBox.boxToTorus (x + σ • (Pi.single j (1 : ℝ) : Geometry.X d))) := by
    funext σ
    rw [hline σ]
  have haff : HasDerivAt (fun σ : ℝ => x + σ • (Pi.single j (1 : ℝ) : Geometry.X d))
      ((Pi.single j (1 : ℝ) : Geometry.X d)) s := by
    simpa using ((hasDerivAt_id s).smul_const ((Pi.single j (1 : ℝ) : Geometry.X d))).const_add x
  rw [hfun, CoordSobolev.coordDerivX_def]
  exact hdiff.hasFDerivAt.comp_hasDerivAt s haff

/-- **D10. `def:P08-field`, position half, in lift form.**

    mFourierCoeff Du k = i k_j · mFourierCoeff U k,

where `u = U ∘ boxToTorus` is the `2π`-periodic lift of `U`, `du = ∂_{x_j} u` its coordinate
derivative on the sup-normed carrier `Geometry.X d`, and `Du` the descent of `du` to the torus
(`hDu`). The regularity is the disclosed form: `u` differentiable everywhere, `du` bounded by a
constant `C` **bound outside** the point, plus measurability of the translates and integrability of
`U` on the (mass-one) torus.

Every regularity hypothesis is on the **lift** — on `Geometry.X d` and on `ℝ` — and none is on the
torus, which is why this route needs no differentiability theory on `UnitAddTorus (Fin d)`. -/
theorem mFourierCoeff_coordDerivX_lift (U : UnitAddTorus (Fin d) → ℂ)
    (u du : Geometry.X d → ℂ)
    (hu : u = fun y : Geometry.X d => U (Internal.TorusBox.boxToTorus y)) (j : Fin d)
    (hdu : ∀ x, du x = CoordSobolev.coordDerivX j u x)
    (hd : ∀ x, DifferentiableAt ℝ u x)
    (Du : UnitAddTorus (Fin d) → ℂ)
    (hDu : ∀ x : Geometry.X d, Du (Internal.TorusBox.boxToTorus x) = du x)
    (hmeas : ∀ s : ℝ, AEStronglyMeasurable
      (fun z => U (z + torusShift (s • (EuclideanSpace.single j (1 : ℝ) :
        EuclideanSpace ℝ (Fin d))))) (torusMeasure d))
    (hmeas' : AEStronglyMeasurable Du (torusMeasure d))
    (C : ℝ) (hbound : ∀ x, ‖du x‖ ≤ C)
    (hint : Integrable U (torusMeasure d)) (k : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff Du k
      = Complex.I * ((k j : ℝ) : ℂ) * UnitAddTorus.mFourierCoeff U k := by
  have hboundDu : ∀ z : UnitAddTorus (Fin d), ‖Du z‖ ≤ C := by
    intro z
    obtain ⟨y, hy⟩ := surjective_boxToTorus (d := d) z
    rw [← hy, hDu y]
    exact hbound y
  refine mFourierCoeff_lineDeriv U Du k j (r := 1) one_pos hmeas hmeas' C hboundDu
    (Filter.Eventually.of_forall fun z s _ => ?_) hint
  obtain ⟨y, hy⟩ := surjective_boxToTorus (d := d) z
  have hD9 := lineDeriv_lift_eq_coordDerivX U j y s (by rw [← hu]; exact hd _)
  have hval : Du (Internal.TorusBox.boxToTorus y
      + torusShift (s • (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin d))))
      = CoordSobolev.coordDerivX j (fun w : Geometry.X d =>
          U (Internal.TorusBox.boxToTorus w)) (y + s • (Pi.single j (1 : ℝ) : Geometry.X d)) := by
    have htoE : CoordSobolev.toEuclid d (s • (Pi.single j (1 : ℝ) : Geometry.X d))
        = s • (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin d)) := by
      rw [map_smul, CoordSobolev.toEuclid_single]
    rw [← htoE, ← boxToTorus_add y (s • (Pi.single j (1 : ℝ) : Geometry.X d)), hDu, hdu, hu]
  rw [← hy, hval]
  exact hD9

end

end CylinderFourier
