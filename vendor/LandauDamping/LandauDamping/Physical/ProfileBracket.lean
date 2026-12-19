import LandauDamping.Physical.Profile
import LandauDamping.Physical.CompetitorBracket

/-!
# The profile's `𝒟ₜ` bracket **is** the competitor's velocity gradient

`Limit.dtBracket t j g = ∂_{v_j}g − t·∂_{z_j}g` is the bracket the coefficient layer's
`Limit.dtMoment` names, and `Limit.CompetitorBracket` proves the competitor's moment family
realizes it — but at an *arbitrary* class member `g`.  This module supplies the one link that turns
that into a statement about the competitor's own profile:

    dtBracket t j (physProfile f⁰ F t) z v = ∂_{v_j}F(t, z + t·v, v) − ∂_{v_j}f⁰(v) .

## Why it is exactly a chain rule and nothing else

`physProfile f⁰ F t z w = F t (z + t·w) w − f⁰(w)` carries the free-transport shift **inside** the
velocity slot, so differentiating in `v_j` picks up the position derivative as well:

* the velocity slice `w ↦ F t (z + t·w) w` differentiates along `(0, t·e_j, e_j)`;
* the position slice `y ↦ F t (y + t·v) v` differentiates along `(0, e_j, 0)`.

Subtracting `t` times the second from the first cancels the `t·e_j` position component by linearity
of the total derivative, and what survives is the pure velocity direction `(0, 0, e_j)` — which is
the `Lf (0, 0, e_j)` that `Limit.PhysicalCompetitor.hpde` already names as `∂_{v_j}f`.  That
cancellation is the analytic content of the profile change of variables in the *velocity* direction,
the companion of the `∂_t + v·∇_x` cancellation `Limit.hasDerivAt_comp_freeTransport` performs in
the time direction.

The equilibrium contributes `−∂_{v_j}f⁰(v)`: it does not see the position variable, so the position
slice never sees it and it survives the subtraction untouched.

## Regime

Every `d`, `t`, `j`, `z`, `v`, every `F` totally differentiable at the point
`(t, z + t·v, v)` of the characteristic — which is what `hpde`'s witness supplies at every
`t ∈ (0, T)` — and every Schwartz `f⁰`.  No class membership, no periodicity, no integrability:
this is pointwise differential calculus.

## Fidelity

The bracket half of blueprint item 19.24 of `_formalization/r10_physical_uniqueness.blueprint.md`;
helper, no source `label:`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

open scoped ContDiff RealInnerProductSpace

noncomputable section

variable {d : ℕ}

/-! ## The two slice injections -/

/-- The **sheared velocity injection** `w ↦ (0, t·w, w)`, as a continuous linear map: the
derivative of the velocity slice `w ↦ (t, z + t·w, w)` of the free-transport characteristic. -/
def velShearInjL (d : ℕ) (t : ℝ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] (ℝ × X d × EuclideanSpace ℝ (Fin d)) :=
  (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).prod
    ((t • (euclideanToXL d)).prod (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))))

@[simp] theorem velShearInjL_apply (t : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    velShearInjL d t w = ((0 : ℝ), t • euclideanToX w, w) := rfl

/-- The **position injection** `y ↦ (0, y, 0)`, the derivative of the position slice
`y ↦ (t, y + t·v, v)`. -/
def posInjL (d : ℕ) : X d →L[ℝ] (ℝ × X d × EuclideanSpace ℝ (Fin d)) :=
  (0 : X d →L[ℝ] ℝ).prod
    ((ContinuousLinearMap.id ℝ (X d)).prod (0 : X d →L[ℝ] EuclideanSpace ℝ (Fin d)))

@[simp] theorem posInjL_apply (y : X d) :
    posInjL d y = ((0 : ℝ), y, (0 : EuclideanSpace ℝ (Fin d))) := rfl

/-! ## The two slices of the characteristic -/

/-- The velocity slice of the free-transport characteristic is differentiable, with derivative the
restriction of the total derivative along `(0, t·w, w)`. -/
theorem hasFDerivAt_velocityShear_of_hasFDerivAt
    {F : ℝ → X d → EuclideanSpace ℝ (Fin d) → ℂ}
    {Lf : (ℝ × X d × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℂ} {t : ℝ} {z : X d}
    {v : EuclideanSpace ℝ (Fin d)}
    (hF : HasFDerivAt (fun q : ℝ × X d × EuclideanSpace ℝ (Fin d) => F q.1 q.2.1 q.2.2) Lf
      (t, z + t • euclideanToX v, v)) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) => F t (z + t • euclideanToX w) w)
      (Lf.comp (velShearInjL d t)) v := by
  have hcurve : HasFDerivAt
      (fun w : EuclideanSpace ℝ (Fin d) =>
        ((t, z + t • euclideanToX w, w) : ℝ × X d × EuclideanSpace ℝ (Fin d)))
      (velShearInjL d t) v := by
    have hpos : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) => z + t • euclideanToX w)
        (t • (euclideanToXL d)) v := by
      have hlin : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) => t • euclideanToX w)
          (t • (euclideanToXL d)) v := by
        have h := ((euclideanToXL d).hasFDerivAt (x := v)).const_smul t
        exact h
      exact hlin.const_add z
    exact (hasFDerivAt_const t v).prodMk (hpos.prodMk (hasFDerivAt_id v))
  exact hF.comp v hcurve

/-- The position slice of the free-transport characteristic is differentiable, with derivative the
restriction of the total derivative along `(0, y, 0)`. -/
theorem hasFDerivAt_positionShear_of_hasFDerivAt
    {F : ℝ → X d → EuclideanSpace ℝ (Fin d) → ℂ}
    {Lf : (ℝ × X d × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℂ} {t : ℝ} {z : X d}
    {v : EuclideanSpace ℝ (Fin d)}
    (hF : HasFDerivAt (fun q : ℝ × X d × EuclideanSpace ℝ (Fin d) => F q.1 q.2.1 q.2.2) Lf
      (t, z + t • euclideanToX v, v)) :
    HasFDerivAt (fun y : X d => F t (y + t • euclideanToX v) v) (Lf.comp (posInjL d)) z := by
  have hcurve : HasFDerivAt
      (fun y : X d => ((t, y + t • euclideanToX v, v) : ℝ × X d × EuclideanSpace ℝ (Fin d)))
      (posInjL d) z := by
    have hpos : HasFDerivAt (fun y : X d => y + t • euclideanToX v)
        (ContinuousLinearMap.id ℝ (X d)) z := (hasFDerivAt_id z).add_const _
    exact (hasFDerivAt_const t z).prodMk (hpos.prodMk (hasFDerivAt_const v z))
  exact hF.comp z hcurve

/-! ## The bracket, computed -/

/-- The `X d`-image of a Euclidean coordinate vector is the coordinate direction `Pi.single j 1`
that `CoordSobolev.coordDerivX` differentiates along: the two spaces carry the same underlying
function type and differ only by the norm. -/
@[simp] theorem euclideanToX_single (j : Fin d) :
    euclideanToX (EuclideanSpace.single j (1 : ℝ)) = (Pi.single j (1 : ℝ) : X d) := rfl

/-- **The chain rule that connects `Limit.dtBracket` to `Limit.physProfile`** — blueprint item
19.24's bracket half.

    dtBracket t j (physProfile f⁰ F t) z v = ∂_{v_j}F(t, z + t·v, v) − ∂_{v_j}f⁰(v) ,

with `∂_{v_j}F` read off the total-derivative witness as `Lf (0, 0, e_j)`.  The `t·∂_{z_j}`
subtraction is exactly what cancels the position component the velocity slice picks up from the
free-transport shift.

Regime: every `d`, `t`, `j`, `z`, `v`; `F` totally differentiable at `(t, z + t·v, v)` and `f⁰`
Schwartz.  Nothing else. -/
theorem dtBracket_physProfile {F : ℝ → X d → EuclideanSpace ℝ (Fin d) → ℂ}
    {Lf : (ℝ × X d × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℂ} {t : ℝ} {z : X d}
    {v : EuclideanSpace ℝ (Fin d)} (f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ)
    (hF : HasFDerivAt (fun q : ℝ × X d × EuclideanSpace ℝ (Fin d) => F q.1 q.2.1 q.2.2) Lf
      (t, z + t • euclideanToX v, v)) (j : Fin d) :
    dtBracket t j (physProfile f0 F t) z v
      = Lf ((0 : ℝ), (0 : X d), EuclideanSpace.single j (1 : ℝ))
        - fderiv ℝ (fun w : EuclideanSpace ℝ (Fin d) => f0 w) v
            (EuclideanSpace.single j (1 : ℝ)) := by
  -- the velocity slice
  have hvel : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) => physProfile f0 F t z w)
      ((Lf.comp (velShearInjL d t)) - fderiv ℝ (fun w : EuclideanSpace ℝ (Fin d) => f0 w) v) v := by
    have hF' := hasFDerivAt_velocityShear_of_hasFDerivAt (F := F) (Lf := Lf) (z := z) hF
    have hf0 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) => f0 w)
        (fderiv ℝ (fun w : EuclideanSpace ℝ (Fin d) => f0 w) v) v :=
      (f0.differentiableAt).hasFDerivAt
    exact hF'.sub hf0
  -- the position slice
  have hpos : HasFDerivAt (fun y : X d => physProfile f0 F t y v) (Lf.comp (posInjL d)) z := by
    have hF' := hasFDerivAt_positionShear_of_hasFDerivAt (F := F) (Lf := Lf) (v := v) hF
    exact hF'.sub_const (f0 v)
  -- read both derivatives off
  have hv : fderiv ℝ (fun w : EuclideanSpace ℝ (Fin d) => physProfile f0 F t z w) v
      (EuclideanSpace.single j (1 : ℝ))
      = Lf ((0 : ℝ), t • (Pi.single j (1 : ℝ) : X d), EuclideanSpace.single j (1 : ℝ))
        - fderiv ℝ (fun w : EuclideanSpace ℝ (Fin d) => f0 w) v
            (EuclideanSpace.single j (1 : ℝ)) := by
    rw [hvel.fderiv]
    rfl
  have hz : CoordSobolev.coordDerivX j (fun y : X d => physProfile f0 F t y v) z
      = Lf ((0 : ℝ), (Pi.single j (1 : ℝ) : X d), (0 : EuclideanSpace ℝ (Fin d))) := by
    rw [CoordSobolev.coordDerivX_def, hpos.fderiv]
    rfl
  -- linearity of the total derivative splits the sheared direction
  have hsplit : Lf ((0 : ℝ), t • (Pi.single j (1 : ℝ) : X d), EuclideanSpace.single j (1 : ℝ))
      = ((t : ℝ) : ℂ) * Lf ((0 : ℝ), (Pi.single j (1 : ℝ) : X d),
          (0 : EuclideanSpace ℝ (Fin d)))
        + Lf ((0 : ℝ), (0 : X d), EuclideanSpace.single j (1 : ℝ)) := by
    have hadd : ((0 : ℝ), t • (Pi.single j (1 : ℝ) : X d), EuclideanSpace.single j (1 : ℝ))
        = t • ((0 : ℝ), (Pi.single j (1 : ℝ) : X d), (0 : EuclideanSpace ℝ (Fin d)))
          + ((0 : ℝ), (0 : X d), EuclideanSpace.single j (1 : ℝ)) := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp
    rw [hadd, map_add, map_smul, Complex.real_smul]
  rw [dtBracket_apply, hv, hz, hsplit]
  ring

end

end Limit

end LandauDamping
