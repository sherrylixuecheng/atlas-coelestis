import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The canonical mixed cylinder `T^d × R^n` and its reference measure

This is Layer 0 of the canonical cylinder-Fourier foundation: **one** ambient type and
**one** reference measure for mixed position-velocity analysis, replacing the five parallel
encodings of the earlier development.

## Main definitions

* `CylinderFourier.Cylinder d n` — the ambient space
  `UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin n)`.  Position lives on Mathlib's
  `d`-dimensional unit additive torus, velocity on `EuclideanSpace ℝ (Fin n)` (so that the
  Hilbert-space and Fourier-transform instances are the native Mathlib ones).
* `CylinderFourier.torusMeasure d` — the position measure, an instance-free handle for
  `(volume : Measure (UnitAddTorus (Fin d)))`.
* `CylinderFourier.cylinderMeasure d n` — the reference measure
  `torusMeasure d |>.prod volume`.

The position and velocity dimensions `d` and `n` are **independent** throughout; nothing in
this development forces `n = d`.

## Normalization: mass-1 Haar (accepted divergence from the source `.tex`)

`Mathlib.Analysis.Fourier.AddCircleMulti` normalizes `UnitAddCircle` to carry the *mass-1*
Haar measure `AddCircle.haarAddCircle` (a probability measure), not Mathlib's default
`AddCircle.measureSpace` (total mass `T`).  That mass-1 convention is what makes
`UnitAddTorus.mFourierBasis` an orthonormal Hilbert basis, hence what makes the cylinder
Plancherel isometry unitary with constant `1` **for every pair `(d, n)`**.

The source `.tex` files instead integrate position over the box `Q_d = [0, 2π)^d`, of total
mass `(2π)^d`.  We therefore carry mass-1 Haar here and record the divergence explicitly:

* `torusMeasure_univ : torusMeasure d Set.univ = 1` (this file), versus the source's
  `∫_{Q_d} 1 = (2π)^d`;
* the source's balanced constant `(2π)^{n-d}` is **not** built into any measure.  It is
  deferred to a single derived scalar identity downstream (blueprint item 24,
  `plancherel_sourceNormalized`), so that no rescaled-measure `Lp` transport is ever needed.

This is a human-signed-off weakening (blueprint fork `F0`, resolved `F0-native`,
2026-07-24).  `CylinderFourier.Internal.TorusBox` supplies the pointwise bridge from the
`2π`-periodic Euclidean cover to this torus and expresses `UnitAddTorus.mFourierCoeff` as
the source-normalized box coefficient, so the two conventions can be compared explicitly.

## Implementation notes

Mathlib declares its mass-1 `MeasureSpace UnitAddCircle` as a *file-local* instance, so every
module that writes `volume` on the torus needs it in scope.  Rather than have each file
re-declare it (which produces two independently-derived-but-defeq instance paths, a latent
elaboration hazard — see the `TensorAssembly` module docstring), it is declared **once**, here,
as a `scoped` instance under the `CylinderFourier` namespace: every other file in this directory
recovers it with `open scoped CylinderFourier`.  `torusMeasure` is additionally defined
instance-freely as `Measure.pi fun _ => AddCircle.haarAddCircle`, and `torusMeasure_eq_volume`
records that it is (definitionally) the `volume` of the mass-1 convention; `cylinderMeasure`
below is built from `torusMeasure`, not from `volume`, for the same reason.
-/

namespace CylinderFourier

open MeasureTheory

/-- Mathlib's mass-1 Haar convention on `UnitAddCircle`, matching the file-local instance of
`Mathlib.Analysis.Fourier.AddCircleMulti` (and hence the normalization under which
`UnitAddTorus.mFourierBasis` is orthonormal).  Declared `scoped` (not `local`) so every other
file in `Cylinder/` can recover it with `open scoped CylinderFourier` instead of re-declaring it
— a single instance path, not one per file. -/
noncomputable scoped instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

scoped instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-! ## Item 1 — the ambient type -/

/-- **The canonical mixed cylinder.** Position on Mathlib's `d`-dimensional unit additive
torus, velocity on `EuclideanSpace ℝ (Fin n)`.  An `abbrev`, so all product measurable-space,
topological, and (on the velocity factor) inner-product instances are inherited. -/
abbrev Cylinder (d n : ℕ) : Type :=
  UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin n)

/-! ## Item 2 — the reference measure -/

/-- **The position measure**: mass-1 Haar on the `d`-torus, written without needing the
file-local `MeasureSpace UnitAddCircle` instance in scope.  See `torusMeasure_eq_volume`. -/
noncomputable def torusMeasure (d : ℕ) : Measure (UnitAddTorus (Fin d)) :=
  Measure.pi fun _ => AddCircle.haarAddCircle

/-- `torusMeasure d` *is* the `volume` of Mathlib's mass-1 torus convention. -/
theorem torusMeasure_eq_volume (d : ℕ) :
    torusMeasure d = (volume : Measure (UnitAddTorus (Fin d))) := rfl

instance instIsProbabilityMeasureTorusMeasure (d : ℕ) :
    IsProbabilityMeasure (torusMeasure d) := by
  rw [torusMeasure_eq_volume]; infer_instance

instance instSigmaFiniteTorusMeasure (d : ℕ) : SigmaFinite (torusMeasure d) :=
  inferInstance

/-- **The F0 divergence, as a checked fact.** The position factor has total mass `1`, not the
source `.tex`'s `(2π)^d`. -/
theorem torusMeasure_univ (d : ℕ) : torusMeasure d Set.univ = 1 :=
  measure_univ

/-- **The reference measure on the cylinder**: mass-1 Haar on the position torus tensored with
Lebesgue measure on the velocity space.  Built from the instance-free `torusMeasure`, not from
raw `volume`, so that no second `MeasureSpace UnitAddCircle` instance path can arise downstream
(see the module's "Implementation notes"). -/
noncomputable def cylinderMeasure (d n : ℕ) : Measure (Cylinder d n) :=
  (torusMeasure d).prod (volume : Measure (EuclideanSpace ℝ (Fin n)))

/-! ## Item 3 — σ-finiteness and the product decomposition -/

/-- `cylinderMeasure` is the product of the two factor measures, phrased through the
instance-free `torusMeasure`.  This is the form the tensor-product machinery consumes. -/
theorem cylinderMeasure_eq_prod (d n : ℕ) :
    cylinderMeasure d n
      = (torusMeasure d).prod (volume : Measure (EuclideanSpace ℝ (Fin n))) := rfl

/-- Fully instance-free unfolding of `cylinderMeasure`. -/
theorem cylinderMeasure_eq_pi_prod (d n : ℕ) :
    cylinderMeasure d n
      = (Measure.pi fun _ : Fin d => AddCircle.haarAddCircle).prod
          (volume : Measure (EuclideanSpace ℝ (Fin n))) := rfl

instance instSigmaFiniteCylinderMeasure (d n : ℕ) : SigmaFinite (cylinderMeasure d n) := by
  rw [cylinderMeasure_eq_prod]; infer_instance

/-- The reference measure on a product rectangle.  Only the position factor is a probability
measure, so for `n ≠ 0` the reference measure is σ-finite but infinite. -/
theorem cylinderMeasure_prod (d n : ℕ) (s : Set (UnitAddTorus (Fin d)))
    (t : Set (EuclideanSpace ℝ (Fin n))) :
    cylinderMeasure d n (s ×ˢ t) = torusMeasure d s * volume t := by
  rw [cylinderMeasure_eq_prod, Measure.prod_prod]

end CylinderFourier
