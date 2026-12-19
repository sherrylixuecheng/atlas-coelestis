import LandauDamping.Physical.Competitor

/-!
# The physical competitor's profile, and its pure time-ODE

`cleanLD.tex`'s classical solution solves `∂_t f + v·∇_x f + E_f·∇_v f = 0` on
`(0,T) × 𝕋^d × ℝ^d`.  The **profile** change of variables

```
g(t, z, v) = f(t, z + t·v, v) − f⁰(v)
```

transports along the free flow, so the first two terms of the equation collapse into the single
`t`-derivative of `s ↦ g(s, z, v)`: what is left is a *pure time ODE*, whose right-hand side is
the field evaluated on the characteristic times the velocity gradient.  This is the step that
turns the source's Vlasov equation into something the coefficient machinery can integrate.

## What this module contains

* `Limit.physProfile` — the profile itself, together with `Limit.physProfile_def` and
  `Limit.periodicX2pi_physProfile` (`z`-periodicity, inherited from the competitor's `hper`;
  `f⁰` is independent of `x`).
* `Limit.hasDerivAt_comp_freeTransport` — the one place the chain rule is spent: the curve
  `s ↦ (s, z + s·v, v)` is affine with velocity `(1, v, 0)`, so a total derivative `Lf` of `F`
  at the point of the characteristic differentiates `s ↦ F s (z + s·v) v` with value
  `Lf (1, v, 0)` — exactly the source's `(∂_t + v·∇_x) f`.
* `Limit.fderiv_velocity_eq_of_hasFDerivAt` — the companion projection along the `v_j` line,
  which names `∂_{v_j} f` as `Lf (0, 0, e_j)`; `Limit.velInjL`,
  `Limit.hasFDerivAt_velocitySlice_of_hasFDerivAt` and
  `Limit.fderiv_velocity_apply_eq_of_hasFDerivAt` are its `fderiv`-spelled form.
* `Limit.hasDerivAt_physProfile_of_competitor` — **the item**: the profile of a
  `Limit.PhysicalCompetitor` satisfies the pure time ODE, with the derivative witness produced
  alongside; `Limit.hasDerivAt_physProfile_of_competitor_fderiv` is the same statement with the
  velocity gradient spelled as an `fderiv`.

## Which `f⁰` is subtracted

The literal one — `cleanLD.tex`'s own Schwartz equilibrium, evaluated at `v`.  That this agrees
with the equilibrium the coefficient machinery carries is **not** automatic and was the substance
of `MATH-R10-competitor-coefficient-convention`: `Limit.analyticMomentFamilyOfSchwartz f⁰`
reconstructs to a `2π`-dilated proxy of `f⁰`, not to `f⁰`.
`Limit.physProfile_eq_sub_equilibriumSummand` (`Physical/CompetitorEquilibrium.lean`) supplies the
missing identity: the term subtracted here **is**

    (fourierModeNormalization d)⁻¹ · profileReconstruction
      (analyticMomentFamilyOfSchwartz (velocityDilate f⁰) 0) 0 v ,

i.e. exactly the equilibrium summand of the public assembly theorems' initial-trace clause, read at
the dilate.  Nothing in this module's statements changes as a result; the identity is what lets
them stay spelled the source's way.

## Why the derivative witness stays existential

`Limit.PhysicalCompetitor.hpde` supplies a witness `Lf` for the total derivative rather than
asserting differentiability separately, precisely so that no differentiability side condition has
to be discharged before the equation can be stated.  The conclusion below therefore *also*
produces that witness: a statement spelled with `fderiv ℝ (fun w => F t _ w) v` would have to
prove differentiability first, and the consumer (the moment-coefficient ODE) wants the witness
anyway, to name `∂_{v_j} F`.

## Regime

`t ∈ (0, T)` — the source's own `(t₁, t₂)`, the open interval on which the equation is asserted —
and every `z : X d`, `v ∈ ℝ^d`.  The two counts on which this is weaker than the source are
`Limit.PhysicalCompetitor`'s and are recorded there; nothing is lost or added here.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

open scoped ContDiff ENNReal RealInnerProductSpace

noncomputable section

variable {d : ℕ}

/-! ## The profile -/

/-- **The profile of a physical solution**: `g(t, z, v) = f(t, z + t·v, v) − f⁰(v)`, the free
transport change of variables applied to the perturbation. -/
def physProfile (f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ)
    (F : ℝ → X d → EuclideanSpace ℝ (Fin d) → ℂ) (t : ℝ) (z : X d)
    (v : EuclideanSpace ℝ (Fin d)) : ℂ :=
  F t (z + t • euclideanToX v) v - f0 v

theorem physProfile_def (f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ)
    (F : ℝ → X d → EuclideanSpace ℝ (Fin d) → ℂ) (t : ℝ) (z : X d)
    (v : EuclideanSpace ℝ (Fin d)) :
    physProfile f0 F t z v = F t (z + t • euclideanToX v) v - f0 v := rfl

/-- The profile is `2π`-periodic in the profile position variable, because the free transport
shift commutes with the lattice shift and `f⁰` does not see `x` at all.

Stated against the competitor's `hper` field directly rather than against the whole bundle, so
that it is reusable for any periodic `F`. -/
theorem periodicX2pi_physProfile {F : ℝ → X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hper : ∀ (t : ℝ) (v : EuclideanSpace ℝ (Fin d)), PeriodicX2pi fun x : X d => F t x v)
    (f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) (t : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    PeriodicX2pi fun z : X d => physProfile f0 F t z v := by
  intro m z
  have hshift : z + twoPiShift m + t • euclideanToX v
      = z + t • euclideanToX v + twoPiShift m := by
    abel
  simp only [physProfile_def, hshift, sub_left_inj]
  exact hper t v m (z + t • euclideanToX v)

/-! ## The two directional projections of a total derivative -/

/-- **The free-transport curve is differentiable, and its derivative is the total derivative
along `(1, v, 0)`.**  This is the only place the chain rule is spent: the curve
`s ↦ (s, z + s·v, v)` is affine in `s` with constant velocity `(1, v, 0)`, so composing it with a
total derivative `Lf` of `F` at the point of the characteristic gives the source's
`(∂_t + v·∇_x) f`. -/
theorem hasDerivAt_comp_freeTransport {F : ℝ → X d → EuclideanSpace ℝ (Fin d) → ℂ}
    {Lf : (ℝ × X d × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℂ} {t : ℝ} {z : X d}
    {v : EuclideanSpace ℝ (Fin d)}
    (hF : HasFDerivAt (fun q : ℝ × X d × EuclideanSpace ℝ (Fin d) => F q.1 q.2.1 q.2.2) Lf
      (t, z + t • euclideanToX v, v)) :
    HasDerivAt (fun s : ℝ => F s (z + s • euclideanToX v) v)
      (Lf ((1 : ℝ), euclideanToX v, (0 : EuclideanSpace ℝ (Fin d)))) t := by
  have htime : HasDerivAt (fun s : ℝ => s) (1 : ℝ) t := hasDerivAt_id t
  have hpos : HasDerivAt (fun s : ℝ => z + s • euclideanToX v) (euclideanToX v) t := by
    have h := (htime.smul_const (euclideanToX v)).const_add z
    rwa [one_smul] at h
  have hvel : HasDerivAt (fun _ : ℝ => v) (0 : EuclideanSpace ℝ (Fin d)) t :=
    hasDerivAt_const t v
  have hcurve : HasDerivAt
      (fun s : ℝ => (s, z + s • euclideanToX v, v) : ℝ → ℝ × X d × EuclideanSpace ℝ (Fin d))
      ((1 : ℝ), euclideanToX v, (0 : EuclideanSpace ℝ (Fin d))) t :=
    htime.prodMk (hpos.prodMk hvel)
  exact hF.comp_hasDerivAt t hcurve

/-- **The velocity-partial projection.**  Along the `v_j` line through `v`, the total derivative
`Lf` differentiates to `Lf (0, 0, e_j)` — this is what names `∂_{v_j} f`. -/
theorem fderiv_velocity_eq_of_hasFDerivAt {F : ℝ → X d → EuclideanSpace ℝ (Fin d) → ℂ}
    {Lf : (ℝ × X d × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℂ} {t : ℝ} {x : X d}
    {v : EuclideanSpace ℝ (Fin d)} (j : Fin d)
    (hF : HasFDerivAt (fun q : ℝ × X d × EuclideanSpace ℝ (Fin d) => F q.1 q.2.1 q.2.2) Lf
      (t, x, v)) :
    HasDerivAt (fun r : ℝ => F t x (v + r • EuclideanSpace.single j (1 : ℝ)))
      (Lf ((0 : ℝ), (0 : X d), EuclideanSpace.single j (1 : ℝ))) 0 := by
  have htime : HasDerivAt (fun _ : ℝ => t) (0 : ℝ) 0 := hasDerivAt_const 0 t
  have hpos : HasDerivAt (fun _ : ℝ => x) (0 : X d) 0 := hasDerivAt_const 0 x
  have hvel : HasDerivAt (fun r : ℝ => v + r • EuclideanSpace.single j (1 : ℝ))
      (EuclideanSpace.single j (1 : ℝ)) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const
      (EuclideanSpace.single j (1 : ℝ))).const_add v
    rwa [one_smul] at h
  have hcurve : HasDerivAt
      (fun r : ℝ => (t, x, v + r • EuclideanSpace.single j (1 : ℝ)) :
        ℝ → ℝ × X d × EuclideanSpace ℝ (Fin d))
      ((0 : ℝ), (0 : X d), EuclideanSpace.single j (1 : ℝ)) 0 :=
    htime.prodMk (hpos.prodMk hvel)
  have hF' : HasFDerivAt (fun q : ℝ × X d × EuclideanSpace ℝ (Fin d) => F q.1 q.2.1 q.2.2) Lf
      ((fun r : ℝ => (t, x, v + r • EuclideanSpace.single j (1 : ℝ))) 0) := by
    simpa using hF
  exact hF'.comp_hasDerivAt 0 hcurve

/-- The velocity injection `w ↦ (0, 0, w)` as a continuous linear map — the derivative of the
velocity slice `w ↦ (t, x, w)` through a fixed base point. -/
def velInjL (d : ℕ) : EuclideanSpace ℝ (Fin d) →L[ℝ] (ℝ × X d × EuclideanSpace ℝ (Fin d)) :=
  (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).prod
    ((0 : EuclideanSpace ℝ (Fin d) →L[ℝ] X d).prod
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))))

@[simp] theorem velInjL_apply (w : EuclideanSpace ℝ (Fin d)) :
    velInjL d w = ((0 : ℝ), (0 : X d), w) := rfl

/-- The velocity slice of a totally differentiable `F` is differentiable, with derivative the
restriction of `Lf` to the velocity factor. -/
theorem hasFDerivAt_velocitySlice_of_hasFDerivAt {F : ℝ → X d → EuclideanSpace ℝ (Fin d) → ℂ}
    {Lf : (ℝ × X d × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℂ} {t : ℝ} {x : X d}
    {v : EuclideanSpace ℝ (Fin d)}
    (hF : HasFDerivAt (fun q : ℝ × X d × EuclideanSpace ℝ (Fin d) => F q.1 q.2.1 q.2.2) Lf
      (t, x, v)) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) => F t x w) (Lf.comp (velInjL d)) v := by
  have hinj : HasFDerivAt
      (fun w : EuclideanSpace ℝ (Fin d) => ((t, x, w) : ℝ × X d × EuclideanSpace ℝ (Fin d)))
      (velInjL d) v :=
    (hasFDerivAt_const t v).prodMk ((hasFDerivAt_const x v).prodMk (hasFDerivAt_id v))
  exact hF.comp v hinj

/-- The `fderiv`-spelled form of `Limit.fderiv_velocity_eq_of_hasFDerivAt`: the witness's velocity
evaluation *is* `∂_{v_j} F`, with no differentiability side condition left to discharge. -/
theorem fderiv_velocity_apply_eq_of_hasFDerivAt
    {F : ℝ → X d → EuclideanSpace ℝ (Fin d) → ℂ}
    {Lf : (ℝ × X d × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℂ} {t : ℝ} {x : X d}
    {v : EuclideanSpace ℝ (Fin d)} (j : Fin d)
    (hF : HasFDerivAt (fun q : ℝ × X d × EuclideanSpace ℝ (Fin d) => F q.1 q.2.1 q.2.2) Lf
      (t, x, v)) :
    fderiv ℝ (fun w : EuclideanSpace ℝ (Fin d) => F t x w) v
        (EuclideanSpace.single j (1 : ℝ))
      = Lf ((0 : ℝ), (0 : X d), EuclideanSpace.single j (1 : ℝ)) := by
  rw [(hasFDerivAt_velocitySlice_of_hasFDerivAt hF).fderiv]
  rfl

/-! ## The profile ODE -/

/-- **The profile of a physical competitor satisfies a pure time ODE.**

The profile change of variables kills `∂_t + v·∇_x` exactly, so what is left of
`∂_t f + v·∇_x f + E_f·∇_v f = 0` at the point `(t, z + t·v, v)` of the characteristic is

```
d/ds [ g(s, z, v) ] |_{s = t} = − ∑_j E_f(t, z + t·v)_j · ∂_{v_j} f(t, z + t·v, v).
```

The derivative witness `Lf` is produced rather than assumed: `Limit.PhysicalCompetitor.hpde`
supplies it, and the consumer needs it to name `∂_{v_j} f`. -/
theorem hasDerivAt_physProfile_of_competitor {W : LatticeVec d → ℂ}
    {T : ℝ} {K L : ℕ} {n0 : ℂ} {f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ}
    {F : ℝ → X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (H : PhysicalCompetitor W T K L n0 f0 F)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T) (z : X d) (v : EuclideanSpace ℝ (Fin d)) :
    ∃ Lf : (ℝ × X d × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℂ,
      HasFDerivAt (fun q : ℝ × X d × EuclideanSpace ℝ (Fin d) => F q.1 q.2.1 q.2.2) Lf
          (t, z + t • euclideanToX v, v)
        ∧ HasDerivAt (fun s : ℝ => physProfile f0 F s z v)
            (-(∑ j : Fin d,
                physFieldOfDensity W
                    (fun y : X d => (∫ w : EuclideanSpace ℝ (Fin d), F t y w) - n0)
                    (z + t • euclideanToX v) j
                  * Lf ((0 : ℝ), (0 : X d), EuclideanSpace.single j (1 : ℝ)))) t := by
  obtain ⟨Lf, hF, heq⟩ := H.hpde t ht (z + t • euclideanToX v) v
  refine ⟨Lf, hF, ?_⟩
  have htrans : HasDerivAt (fun s : ℝ => F s (z + s • euclideanToX v) v)
      (Lf ((1 : ℝ), euclideanToX v, (0 : EuclideanSpace ℝ (Fin d)))) t :=
    hasDerivAt_comp_freeTransport hF
  have hval : Lf ((1 : ℝ), euclideanToX v, (0 : EuclideanSpace ℝ (Fin d)))
      = -(∑ j : Fin d,
            physFieldOfDensity W
                (fun y : X d => (∫ w : EuclideanSpace ℝ (Fin d), F t y w) - n0)
                (z + t • euclideanToX v) j
              * Lf ((0 : ℝ), (0 : X d), EuclideanSpace.single j (1 : ℝ))) := by
    linear_combination heq
  rw [hval] at htrans
  exact htrans.sub_const (f0 v)

/-- **The profile ODE, spelled with `fderiv`** — the blueprint's display, obtained from the
witness form by `Limit.fderiv_velocity_apply_eq_of_hasFDerivAt`.  Use the witness form when the
consumer needs the witness itself; use this one when it only needs the value. -/
theorem hasDerivAt_physProfile_of_competitor_fderiv {W : LatticeVec d → ℂ} {T : ℝ} {K L : ℕ}
    {n0 : ℂ}
    {f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ}
    {F : ℝ → X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (H : PhysicalCompetitor W T K L n0 f0 F)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T) (z : X d) (v : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s : ℝ => physProfile f0 F s z v)
      (-(∑ j : Fin d,
          physFieldOfDensity W
              (fun y : X d => (∫ w : EuclideanSpace ℝ (Fin d), F t y w) - n0)
              (z + t • euclideanToX v) j
            * fderiv ℝ (fun w : EuclideanSpace ℝ (Fin d) => F t (z + t • euclideanToX v) w) v
                (EuclideanSpace.single j (1 : ℝ)))) t := by
  obtain ⟨Lf, hF, hderiv⟩ := hasDerivAt_physProfile_of_competitor H ht z v
  have hsum : (∑ j : Fin d,
        physFieldOfDensity W
            (fun y : X d => (∫ w : EuclideanSpace ℝ (Fin d), F t y w) - n0)
            (z + t • euclideanToX v) j
          * fderiv ℝ (fun w : EuclideanSpace ℝ (Fin d) => F t (z + t • euclideanToX v) w) v
              (EuclideanSpace.single j (1 : ℝ)))
      = ∑ j : Fin d,
          physFieldOfDensity W
              (fun y : X d => (∫ w : EuclideanSpace ℝ (Fin d), F t y w) - n0)
              (z + t • euclideanToX v) j
            * Lf ((0 : ℝ), (0 : X d), EuclideanSpace.single j (1 : ℝ)) :=
    Finset.sum_congr rfl fun j _ => by
      rw [fderiv_velocity_apply_eq_of_hasFDerivAt j hF]
  rw [hsum]
  exact hderiv

end

end Limit

end LandauDamping
