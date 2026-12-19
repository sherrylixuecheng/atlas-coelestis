import Mathlib
import LandauDamping.Base.TorusLineDeriv.Multiplier
import LandauDamping.Base.CoordSobolev.SrcFourierDeriv
import LandauDamping.Gevrey.Nonlinear.Interface
import LandauDamping.Gevrey.Nonlinear.VelocityWeight

/-!
# `𝒟ₜ = ∇_v − t∇_z` is the Fourier multiplier with symbol `i(η − tk)`

`def:P08-field` says the transport operator `𝒟ₜ := ∇_v − t∇_z` acts on the mixed coefficient as
multiplication by `i(η − tk)` componentwise. `Nonlinear.IsDtCoeff` is that statement as a
predicate, and until now nothing in either repository discharged it from a differential operator:
`CoordSobolev.shiftedVelocityDeriv` lives on the sup-normed `Geometry.X d` while the transform's
position variable is the quotient `UnitAddTorus (Fin d)`. This module closes that seam.

## The three legs, and where each is proved

`Nonlinear.srcCoeffIntegral_eq_srcFourier_fiberCoeff` (`VelocityWeight.lean:103`) factors the mixed
coefficient through the velocity transform of the torus fibre **definitionally and with no
hypotheses**, so the seam splits into three independent fibrewise facts:

* **position**: `mFourierCoeff (∂_{z_j} U) k = i k_j · mFourierCoeff U k`, proved in
  `Base/TorusLineDeriv/{Engine,Multiplier}.lean`;
* **fibre `↔` velocity derivative**: `euclidCoordDerivX j (fibre) = fibre of ∂_{v_j}`, proved as
  `euclidCoordDerivX_fiberCoeff_eq` below;
* **velocity transform of a derivative**: `srcFourier (∂_{v_j} φ) η = i η_j · srcFourier φ η`,
  proved in `Base/CoordSobolev/SrcFourierDeriv.lean`.

`dtSymbol_eq_sub` is the one line that adds the two symbols up, written as its own lemma so the
addition is visible in the assembly rather than buried in a `simp`.

## Why the profile is presented as `G`, not as an `L²` representative

`hasDerivAt_fiberCoeff_of_dominated` and `euclidCoordDerivX_fiberCoeff_eq` are stated for a bare
function `G : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ`, **not** for
`Nonlinear.fiberCoeff h k` with `h : CylinderL2 d d`. That is deliberate and it is not a
convenience: `Lp.coeFn h` is an arbitrary member of an a.e.-class, so a hypothesis asserting that
*it* is differentiable in `v` for a.e. `x` is not something any caller can supply — it would put the
whole bridge in the vacuity class. So the regularity is carried by an explicit representative `G`,
and `h` enters only through
`hh : (h : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d] fun p => G p.1 p.2`.
The same reasoning rules out stating the lift hypotheses pointwise on the cylinder.

Everything the fibre needs then survives the a.e. identification, because `mFourierCoeff` only sees
the a.e.-class of its argument and `srcFourier` is an integral in `v`.

## Where the constants sit, and the shape decision behind `DtBridgeRegular`

Every bound in `DtBridgeRegular` is **globally uniform**: one `C` bound before the component `j`,
before the position variable and before the velocity variable (`∃ C, ∀ j x v, …`, never
`∀ v, ∃ C`). Neighbourhood-uniform and compact-uniform bounds were both available; the global one
is taken because it is what the branch actually delivers — the position variable ranges over a
compact quotient, and on the Schwartz branch `(S5)` the velocity derivative of the profile is
globally bounded by a Schwartz seminorm. `dtBridgeRegular_of_mFourier_mul_schwartz` exhibits
exactly that. The
consequence is that `DtBridgeRegular` acquires **no `v₀`-dependent constant** and uniform-by-type
holds at the use site as well as at the statement site.

## Why `fibre_schwartz` is exact, and what that costs a caller

`DtBridgeRegular.fibre_schwartz` asks for `mFourierCoeff (G · v) k = b k v` at **every** `v`, where
the blueprint's side condition (S5) — and `AnalysisBase`'s `CylinderFourier.SchwartzPositionCoeff`,
which reifies it — asks only for a.e. equality. That is a real strengthening and it was not chosen
for convenience: **the proofs do not survive weakening it.** `euclidCoordDerivX_fiberCoeff_eq` needs
`DifferentiableAt ℝ (fun v => mFourierCoeff (G · v) k) v`, and the assembly needs
`euclidCoordDerivX j (fibre) = euclidCoordDerivX j (b k)`; a derivative is not an a.e. notion, so
neither follows from a.e. equality with a smooth function. It is the same obstruction that forces
`G` rather than `Lp.coeFn h` above, one level in.

**The consequence for a caller is that (S5) as the blueprint wrote it is not the hypothesis the
bundle meets** — `SchwartzPositionCoeff h b` alone cannot feed `DtBridgeRegular`. What it *can* feed
is the profile's own side of the assembly, which enters only a.e.: that is
`isDtCoeff_of_schwartzPositionCoeff`, and `fiberCoeff_eq_schwartz` is what bridges the two
spellings there.

## What this module does *not* do

It does **not** construct `Dth`, and it does **not** prove
`MemLp (shiftedVelocityDeriv t g · · j) 2 (cylinderMeasure d d)`. The caller supplies `Dth` as an
element of `CylinderL2 d d` together with `hDh`; the `L²` obligation stays with the caller by
design. Nor does it touch `MATH-P08-Seps-witness`: slice 4's expansion still needs its own `ψ`.

⚠️ **Updated 2026-08-07.** This section used to add "so no `IsDtCoeff` at nonzero data exists in the
tree yet". **That is no longer true, and the obligation is discharged one module over rather than
here.** `Gevrey/Nonlinear/DtWitness.lean` proves that `MemLp` (`Nonlinear.memLp_dtField`) from an
`L¹`-and-`L²` velocity envelope on the representative and feeds
`isDtCoeff_of_shiftedVelocityDeriv` **verbatim**, so `exists_isDtCoeff_of_mFourier_mul_schwartz`
exhibits an `IsDtCoeff` at every `t` and every `d`. This module's own division of labour is
unchanged: it still takes `Dth` from the caller, and no statement here was weakened or
strengthened. What is still not derived is the envelope bundle for `S_ε f_ε` itself
(`MATH-P08-Seps-dtbundle`).
-/

open MeasureTheory CylinderFourier CoordSobolev SchwartzMap LineDeriv Geometry
open scoped FourierTransform SchwartzMap ENNReal CylinderFourier

namespace LandauDamping.Nonlinear

noncomputable section

variable {d : ℕ}

/-! ## `SchwartzPositionCoeff`, in the `fiberCoeff` spelling -/

/-- **D14.** `AnalysisBase`'s `SchwartzPositionCoeff` is stated against the `Lp` class
`positionCoeff`; `Nonlinear.fiberCoeff` is the bare function. They agree a.e. with **no
hypothesis**: `CylinderFourier.coeFn_positionCoeff` discharges its own `MemLp` internally
(via `memLp_mFourierCoeff_torusSlice`) and its right-hand side is `fiberCoeff` by definition. -/
theorem fiberCoeff_eq_schwartz {h : CylinderL2 d d}
    {b : (Fin d → ℤ) → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)}
    (hb : CylinderFourier.SchwartzPositionCoeff h b) (k : Fin d → ℤ) :
    fiberCoeff h k =ᵐ[volume] fun v => b k v :=
  (CylinderFourier.coeFn_positionCoeff d d h k).symm.trans (hb k)

/-! ## Two reparametrization helpers for the velocity line -/

/-- A derivative along the `j`-th velocity coordinate line, from plain differentiability. -/
theorem hasDerivAt_velocityLine {F : EuclideanSpace ℝ (Fin d) → ℂ} (j : Fin d)
    (v : EuclideanSpace ℝ (Fin d)) (hF : DifferentiableAt ℝ F v) :
    HasDerivAt (fun σ : ℝ =>
        F (v + σ • (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin d))))
      (CoordSobolev.euclidCoordDerivX j F v) 0 := by
  have haff : HasDerivAt (fun σ : ℝ =>
      v + σ • (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin d)))
      (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin d)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin d))).const_add v
  have hbase : HasFDerivAt F (fderiv ℝ F v)
      ((fun σ : ℝ => v + σ • (EuclideanSpace.single j (1 : ℝ) :
        EuclideanSpace ℝ (Fin d))) 0) := by
    simpa using hF.hasFDerivAt
  rw [CoordSobolev.euclidCoordDerivX_eq_fderiv j v hF]
  simpa [Function.comp_def] using hbase.comp_hasDerivAt (0 : ℝ) haff

/-- Translating the base point along the same line: a derivative at parameter `0` from the shifted
base point is a derivative at parameter `s` from the original one. -/
theorem hasDerivAt_velocityLine_shift {F : EuclideanSpace ℝ (Fin d) → ℂ} {D : ℂ}
    (v₀ e : EuclideanSpace ℝ (Fin d)) (s : ℝ)
    (h : HasDerivAt (fun σ : ℝ => F (v₀ + s • e + σ • e)) D 0) :
    HasDerivAt (fun σ : ℝ => F (v₀ + σ • e)) D s := by
  have hfun : (fun σ : ℝ => F (v₀ + σ • e))
      = fun σ : ℝ => F (v₀ + s • e + (σ - s) • e) := by
    funext σ
    congr 1
    rw [add_assoc, ← add_smul]
    congr 2
    ring
  have hg : HasDerivAt (fun σ : ℝ => F (v₀ + s • e + σ • e)) D (s - s) := by
    simpa using h
  rw [hfun]
  exact hg.comp_sub_const s s

/-! ## V1 — the torus fibre commutes with the velocity derivative -/

/-- **D15. The velocity-line derivative of the torus fibre**, the parametric-integral engine of
`Base/TorusLineDeriv/Engine.lean` run with the velocity line as parameter instead of the position
line. The mode factor is again parameter-independent and unimodular, so the domination constant is
unchanged.

Hypotheses are the blueprint's (S4): measurability of every position slice and of every velocity
derivative slice, one bound `C` **outside** `j`, `x` and `v`, differentiability of `G x` in the
velocity at every point, and integrability of every position slice on the mass-one torus. -/
theorem hasDerivAt_fiberCoeff_of_dominated
    (G : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ) (k : Fin d → ℤ) (j : Fin d)
    (v₀ : EuclideanSpace ℝ (Fin d))
    (hmeas : ∀ v, AEStronglyMeasurable (fun x => G x v) (torusMeasure d))
    (hmeas' : ∀ v, AEStronglyMeasurable
      (fun x => CoordSobolev.euclidCoordDerivX j (fun v' => G x v') v) (torusMeasure d))
    (C : ℝ)
    (hbound : ∀ (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)),
      ‖CoordSobolev.euclidCoordDerivX j (fun v' => G x v') v‖ ≤ C)
    (hdiff : ∀ (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)),
      DifferentiableAt ℝ (fun v' => G x v') v)
    (hint : ∀ v, Integrable (fun x => G x v) (torusMeasure d)) :
    HasDerivAt (fun s : ℝ => UnitAddTorus.mFourierCoeff
        (fun x => G x (v₀ + s •
          (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin d)))) k)
      (UnitAddTorus.mFourierCoeff
        (fun x => CoordSobolev.euclidCoordDerivX j (fun v' => G x v') v₀) k) 0 := by
  have hmain := CylinderFourier.hasDerivAt_mFourierCoeff_family_of_dominated
    (W := fun s x => G x (v₀ + s •
      (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin d))))
    (W' := fun s x => CoordSobolev.euclidCoordDerivX j (fun v' => G x v')
      (v₀ + s • (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin d))))
    (s₀ := 0) (r := 1) one_pos (fun s _ => hmeas _)
    (by simpa only [zero_smul, add_zero] using hmeas' v₀) C
    (Filter.Eventually.of_forall fun x s _ => hbound x _)
    (Filter.Eventually.of_forall fun x s _ =>
      hasDerivAt_velocityLine_shift v₀ _ s
        (hasDerivAt_velocityLine j _ (hdiff x _)))
    (by simpa only [zero_smul, add_zero] using hint v₀) k
  simpa only [zero_smul, add_zero] using hmain

/-- **D16. V1, closed: the torus fibre commutes with `∂_{v_j}`.**

    euclidCoordDerivX j (fun v => mFourierCoeff (G · v) k) v
      = mFourierCoeff (fun x => euclidCoordDerivX j (G x ·) v) k,

at **every** `v`, with the constant of the domination hypothesis bound outside `x` and `v`.

This is what `VelocityWeight.lean:103`'s own docstring warned was missing ("nothing here commutes
`v_j` past `fiberCoeff`"), for `∂_{v_j}` in place of `v_j`. The extra hypothesis `hfibre` — the
fibre is differentiable in the velocity — is what the Schwartz branch `(S5)` supplies for free. -/
theorem euclidCoordDerivX_fiberCoeff_eq
    (G : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ) (k : Fin d → ℤ) (j : Fin d)
    (hmeas : ∀ v, AEStronglyMeasurable (fun x => G x v) (torusMeasure d))
    (hmeas' : ∀ v, AEStronglyMeasurable
      (fun x => CoordSobolev.euclidCoordDerivX j (fun v' => G x v') v) (torusMeasure d))
    (C : ℝ)
    (hbound : ∀ (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)),
      ‖CoordSobolev.euclidCoordDerivX j (fun v' => G x v') v‖ ≤ C)
    (hdiff : ∀ (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)),
      DifferentiableAt ℝ (fun v' => G x v') v)
    (hint : ∀ v, Integrable (fun x => G x v) (torusMeasure d))
    (hfibre : ∀ v : EuclideanSpace ℝ (Fin d), DifferentiableAt ℝ
      (fun v' : EuclideanSpace ℝ (Fin d) =>
        UnitAddTorus.mFourierCoeff (fun x => G x v') k) v)
    (v : EuclideanSpace ℝ (Fin d)) :
    CoordSobolev.euclidCoordDerivX j
        (fun v' : EuclideanSpace ℝ (Fin d) =>
          UnitAddTorus.mFourierCoeff (fun x => G x v') k) v
      = UnitAddTorus.mFourierCoeff
        (fun x => CoordSobolev.euclidCoordDerivX j (fun v' => G x v') v) k :=
  (hasDerivAt_velocityLine j v (hfibre v)).unique
    (hasDerivAt_fiberCoeff_of_dominated G k j v hmeas hmeas' C hbound hdiff hint)

/-! ## The symbol adds up -/

/-- **D17.** The one line that makes the two legs add up to the source's symbol:

    dtSymbol t k η j = i η_j − t · (i k_j).

Written as its own lemma so the addition is visible in the assembly. If either leg's sign were
flipped this would be the statement that fails, and `dtSymbol_shift`'s cancellation
`(η − tℓ) − t(k − ℓ) = η − tk` would break with it — the tripwire recorded in the blueprint's
risk 1. -/
theorem dtSymbol_eq_sub (t : ℝ) (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    dtSymbol t k η j
      = Complex.I * ((η j : ℝ) : ℂ) - (t : ℂ) * (Complex.I * ((k j : ℝ) : ℂ)) := by
  rw [dtSymbol_apply]
  have hco : ((η - t • latticeToEuclidean k) j : ℝ) = η j - t * (k j : ℝ) := by
    simp [latticeToEuclidean_apply]
  rw [hco]
  push_cast
  ring

/-! ## The canonical `2π`-periodic lift of a cylinder profile -/

/-- The canonical `2π`-periodic lift of a profile on the cylinder to
`Geometry.X d → Geometry.X d → ℂ`, which is the carrier `CoordSobolev.shiftedVelocityDeriv` acts
on: read the position through the quotient `boxToTorus` and the velocity through the change of norm
`toEuclid`. -/
def dtLift (G : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ) :
    Geometry.X d → Geometry.X d → ℂ :=
  fun y w => G (Internal.TorusBox.boxToTorus y) (CoordSobolev.toEuclid d w)

/-- **`𝒟ₜ` of the canonical lift, leg by leg.** This is the declaration that makes
`def:P08-field`'s operator `𝒟ₜ = ∇_v − t∇_z` visibly the thing being transformed: the velocity leg
of `CoordSobolev.shiftedVelocityDeriv t (dtLift G)` is `euclidCoordDerivX j` of the velocity slice
of `G` and the position leg is `coordDerivX j` of the position lift, with no constant. -/
theorem shiftedVelocityDeriv_dtLift (t : ℝ)
    (G : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ) (j : Fin d)
    (y : Geometry.X d) (v : EuclideanSpace ℝ (Fin d)) :
    CoordSobolev.shiftedVelocityDeriv t (dtLift G) y ((CoordSobolev.toEuclid d).symm v) j
      = CoordSobolev.euclidCoordDerivX j
          (fun v' => G (Internal.TorusBox.boxToTorus y) v') v
        - (t : ℂ) * CoordSobolev.coordDerivX j
          (fun y' : Geometry.X d => G (Internal.TorusBox.boxToTorus y') v) y := by
  have hvel : CoordSobolev.coordDerivX j
      (fun w : Geometry.X d => dtLift G y w) ((CoordSobolev.toEuclid d).symm v)
      = CoordSobolev.euclidCoordDerivX j
        (fun v' => G (Internal.TorusBox.boxToTorus y) v') v := by
    rw [CoordSobolev.euclidCoordDerivX_apply]
    rfl
  have hpos : (fun y' : Geometry.X d => dtLift G y' ((CoordSobolev.toEuclid d).symm v))
      = fun y' : Geometry.X d => G (Internal.TorusBox.boxToTorus y') v := by
    funext y'
    exact congrArg (G (Internal.TorusBox.boxToTorus y'))
      ((CoordSobolev.toEuclid d).apply_symm_apply v)
  rw [CoordSobolev.shiftedVelocityDeriv, hvel, hpos]

/-! ## The regularity bundle, `(S1)`–`(S5)` -/

/-- **D19. `ass:P08-S` in the shape the bridge spends it**, as one hypothesis.

`G` is the profile on the cylinder, `Dz j` the descent to the torus of the `j`-th position
derivative of its lift, and `b` the Schwartz family of `(S5)`.

Every bound is a single constant bound **outside** everything it is uniform in (`∃ C, ∀ j x v`,
never `∀ v, ∃ C`), so no field carries a point-dependent constant and uniform-by-type survives at
the use site. `dtBridgeRegular_of_mFourier_mul_schwartz` exhibits the whole bundle at an arbitrary
lattice mode, so it is not vacuous and the position leg is not degenerate there. -/
structure DtBridgeRegular (d : ℕ)
    (G : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
    (Dz : Fin d → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
    (b : (Fin d → ℤ) → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) : Prop where
  /-- **(S1)** Every position slice of the profile is measurable on the torus. -/
  slice_meas : ∀ v, AEStronglyMeasurable (fun x => G x v) (torusMeasure d)
  /-- **(S1)** Every position slice is integrable on the mass-one torus. -/
  slice_int : ∀ v, Integrable (fun x => G x v) (torusMeasure d)
  /-- **(S2)** The position lift is differentiable, at every point and every velocity. -/
  pos_diff : ∀ (v : EuclideanSpace ℝ (Fin d)) (y : Geometry.X d),
    DifferentiableAt ℝ
      (fun y' : Geometry.X d => G (Internal.TorusBox.boxToTorus y') v) y
  /-- **(S2)** `Dz j` is the descent to the torus of the lift's `j`-th coordinate derivative.
  Since `boxToTorus` is surjective this determines `Dz j`, and it is satisfiable precisely because
  the coordinate derivative of a `2π`-periodic function is `2π`-periodic. -/
  pos_descend : ∀ (j : Fin d) (v : EuclideanSpace ℝ (Fin d)) (y : Geometry.X d),
    Dz j (Internal.TorusBox.boxToTorus y) v
      = CoordSobolev.coordDerivX j
        (fun y' : Geometry.X d => G (Internal.TorusBox.boxToTorus y') v) y
  /-- **(S1)** The descended position derivative is measurable on the torus. -/
  pos_deriv_meas : ∀ (j : Fin d) (v : EuclideanSpace ℝ (Fin d)),
    AEStronglyMeasurable (fun x => Dz j x v) (torusMeasure d)
  /-- **(S3)** One constant dominates every position derivative — bound before the component,
  before the position and before the velocity. -/
  pos_bound : ∃ C : ℝ, ∀ (j : Fin d) (v : EuclideanSpace ℝ (Fin d)) (y : Geometry.X d),
    ‖CoordSobolev.coordDerivX j
      (fun y' : Geometry.X d => G (Internal.TorusBox.boxToTorus y') v) y‖ ≤ C
  /-- **(S4)** The profile is differentiable in the velocity, at every point. -/
  vel_diff : ∀ (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)),
    DifferentiableAt ℝ (fun v' => G x v') v
  /-- **(S4)** Every velocity-derivative slice is measurable on the torus. -/
  vel_deriv_meas : ∀ (j : Fin d) (v : EuclideanSpace ℝ (Fin d)),
    AEStronglyMeasurable
      (fun x => CoordSobolev.euclidCoordDerivX j (fun v' => G x v') v) (torusMeasure d)
  /-- **(S4)** One constant dominates every velocity derivative — bound before the component,
  before the position and before the velocity. -/
  vel_bound : ∃ C : ℝ, ∀ (j : Fin d) (x : UnitAddTorus (Fin d))
      (v : EuclideanSpace ℝ (Fin d)),
    ‖CoordSobolev.euclidCoordDerivX j (fun v' => G x v') v‖ ≤ C
  /-- **(S5)** `ass:P08-S` ("smooth in `z`, Schwartz in `v`"): every torus-Fourier fibre of the
  profile *is* a Schwartz function of the velocity — exactly, not merely a.e., because
  `euclidCoordDerivX` is not an a.e. notion. -/
  fibre_schwartz : ∀ (k : Fin d → ℤ) (v : EuclideanSpace ℝ (Fin d)),
    UnitAddTorus.mFourierCoeff (fun x => G x v) k = b k v

namespace DtBridgeRegular

variable {G : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
  {Dz : Fin d → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
  {b : (Fin d → ℤ) → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)}

/-- The fibre of the profile *is* the Schwartz representative, as functions. -/
theorem fibre_eq (hreg : DtBridgeRegular d G Dz b) (k : Fin d → ℤ) :
    (fun v : EuclideanSpace ℝ (Fin d) => UnitAddTorus.mFourierCoeff (fun x => G x v) k)
      = fun v => b k v :=
  funext fun v => hreg.fibre_schwartz k v

/-- The position slices of the profile stay measurable after a position translation: the torus
measure is translation invariant (`instIsAddRightInvariantTorusMeasure`). -/
theorem slice_meas_translate (hreg : DtBridgeRegular d G Dz b)
    (v : EuclideanSpace ℝ (Fin d)) (a : UnitAddTorus (Fin d)) :
    AEStronglyMeasurable (fun x => G (x + a) v) (torusMeasure d) := by
  simpa [Function.comp_def] using
    (hreg.slice_meas v).comp_measurePreserving (measurePreserving_add_right (torusMeasure d) a)

/-- **The position leg, per fibre.** `mFourierCoeff (Dz j · v) k = i k_j · mFourierCoeff (G · v) k`,
by `CylinderFourier.mFourierCoeff_coordDerivX_lift` — the whole position half of the seam, with
every regularity hypothesis on the lift. -/
theorem mFourierCoeff_pos_leg (hreg : DtBridgeRegular d G Dz b) (j : Fin d)
    (v : EuclideanSpace ℝ (Fin d)) (k : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (fun x => Dz j x v) k
      = Complex.I * ((k j : ℝ) : ℂ)
        * UnitAddTorus.mFourierCoeff (fun x => G x v) k := by
  obtain ⟨C, hC⟩ := hreg.pos_bound
  exact CylinderFourier.mFourierCoeff_coordDerivX_lift (fun x => G x v)
    (fun y : Geometry.X d => G (Internal.TorusBox.boxToTorus y) v)
    (CoordSobolev.coordDerivX j
      (fun y : Geometry.X d => G (Internal.TorusBox.boxToTorus y) v)) rfl j
    (fun _ => rfl) (hreg.pos_diff v) (fun x => Dz j x v)
    (hreg.pos_descend j v)
    (fun s => hreg.slice_meas_translate v _) (hreg.pos_deriv_meas j v) C (hC j v)
    (hreg.slice_int v) k

/-- **The velocity leg, per fibre.**
`euclidCoordDerivX j (fibre) v = mFourierCoeff (∂_{v_j} G · v) k` at every `v`, i.e.
`euclidCoordDerivX_fiberCoeff_eq` with the bundle's hypotheses. -/
theorem euclidCoordDerivX_fibre (hreg : DtBridgeRegular d G Dz b) (j : Fin d)
    (k : Fin d → ℤ) (v : EuclideanSpace ℝ (Fin d)) :
    CoordSobolev.euclidCoordDerivX j
        (fun v' : EuclideanSpace ℝ (Fin d) =>
          UnitAddTorus.mFourierCoeff (fun x => G x v') k) v
      = UnitAddTorus.mFourierCoeff
        (fun x => CoordSobolev.euclidCoordDerivX j (fun v' => G x v') v) k := by
  obtain ⟨C, hC⟩ := hreg.vel_bound
  refine euclidCoordDerivX_fiberCoeff_eq G k j hreg.slice_meas (hreg.vel_deriv_meas j) C
    (hC j) hreg.vel_diff hreg.slice_int (fun v' => ?_) v
  rw [hreg.fibre_eq k]
  exact (b k).differentiableAt

end DtBridgeRegular

/-! ## `srcFourier` bookkeeping -/

/-- `srcFourier` only sees the a.e.-class of its argument: it is an integral in the velocity. -/
theorem srcFourier_congr_ae {φ ψ : EuclideanSpace ℝ (Fin d) → ℂ}
    (h : φ =ᵐ[volume] ψ) (η : EuclideanSpace ℝ (Fin d)) :
    Background.srcFourier φ η = Background.srcFourier ψ η := by
  rw [Background.srcFourier_apply, Background.srcFourier_apply]
  refine integral_congr_ae ?_
  filter_upwards [h] with v hv
  rw [hv]

/-- On a Schwartz argument, `Background.srcFourier` *is* `AnalysisBase`'s `srcFtCLM`: both are
Mathlib's `𝓕` read at the dilated frequency `(2π)⁻¹ • η`. -/
theorem srcFourier_eq_srcFtCLM (g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (η : EuclideanSpace ℝ (Fin d)) :
    Background.srcFourier (fun v => g v) η = CylinderFourier.srcFtCLM d g η := rfl

/-! ## The deliverable -/

/-- **D18, core.** `def:P08-field` with the profile's own fibres supplied as an a.e. identification
with the Schwartz family, rather than through a representative.

Everything the bridge does happens here; the two theorems below differ only in how the caller
supplies `hhfib`, which is the *only* place the profile `h` itself (as opposed to the explicit
representative `G`) is used. Split out for that reason: `hhfib` is available either from a
representative (`isDtCoeff_of_shiftedVelocityDeriv`) or from `AnalysisBase`'s reified `ass:P08-S`
(`isDtCoeff_of_schwartzPositionCoeff`), and neither door should have to re-run the assembly. -/
theorem isDtCoeff_of_fiberCoeff_ae (t : ℝ) (h : CylinderL2 d d)
    (Dth : Fin d → CylinderL2 d d)
    (G : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
    (Dz : Fin d → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
    (b : (Fin d → ℤ) → 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (Dt : Fin d → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
    (hreg : DtBridgeRegular d G Dz b)
    (hhfib : ∀ k : Fin d → ℤ, fiberCoeff h k =ᵐ[volume] fun v => b k v)
    (hDt : ∀ (j : Fin d) (y : Geometry.X d) (v : EuclideanSpace ℝ (Fin d)),
      Dt j (Internal.TorusBox.boxToTorus y) v
        = CoordSobolev.shiftedVelocityDeriv t (dtLift G) y
          ((CoordSobolev.toEuclid d).symm v) j)
    (hDh : ∀ j, (Dth j : Cylinder d d → ℂ)
      =ᵐ[cylinderMeasure d d] fun p => Dt j p.1 p.2) :
    IsDtCoeff t h Dth := by
  intro j k η
  -- the Schwartz representative of the transported fibre
  set A : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
    (∂_{(EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin d))} (b k))
      - ((t : ℂ) * Complex.I * ((k j : ℝ) : ℂ)) • b k with hA
  -- Step 1: `Dt` splits into its two legs at every torus point, by surjectivity of `boxToTorus`.
  have hsplit : ∀ (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)),
      Dt j x v = CoordSobolev.euclidCoordDerivX j (fun v' => G x v') v
        - (t : ℂ) * Dz j x v := by
    intro x v
    obtain ⟨y, hy⟩ := CylinderFourier.surjective_boxToTorus (d := d) x
    rw [← hy, hDt j y v, shiftedVelocityDeriv_dtLift t G j y v, hreg.pos_descend j v y]
  -- Step 2: the fibre of `Dt j` is `A`, at every velocity.
  have hfib : ∀ v : EuclideanSpace ℝ (Fin d),
      UnitAddTorus.mFourierCoeff (fun x => Dt j x v) k = A v := by
    intro v
    obtain ⟨Cv, hCv⟩ := hreg.vel_bound
    obtain ⟨Cz, hCz⟩ := hreg.pos_bound
    have hintv : Integrable
        (fun x => CoordSobolev.euclidCoordDerivX j (fun v' => G x v') v) (torusMeasure d) :=
      CylinderFourier.integrable_of_bound_torusMeasure (hreg.vel_deriv_meas j v) Cv
        (fun x => hCv j x v)
    have hintz : Integrable (fun x => (t : ℂ) * Dz j x v) (torusMeasure d) := by
      refine (CylinderFourier.integrable_of_bound_torusMeasure (hreg.pos_deriv_meas j v) Cz
        ?_).const_mul _
      intro x
      obtain ⟨y, hy⟩ := CylinderFourier.surjective_boxToTorus (d := d) x
      rw [← hy, hreg.pos_descend j v y]
      exact hCz j v y
    have hstep : UnitAddTorus.mFourierCoeff (fun x => Dt j x v) k
        = UnitAddTorus.mFourierCoeff
            (fun x => CoordSobolev.euclidCoordDerivX j (fun v' => G x v') v) k
          - (t : ℂ) * UnitAddTorus.mFourierCoeff (fun x => Dz j x v) k := by
      rw [show (fun x => Dt j x v)
          = fun x => CoordSobolev.euclidCoordDerivX j (fun v' => G x v') v
            - (t : ℂ) * Dz j x v from funext fun x => hsplit x v,
        CylinderFourier.mFourierCoeff_sub hintv hintz k,
        CylinderFourier.mFourierCoeff_const_mul]
    rw [hstep, ← hreg.euclidCoordDerivX_fibre j k v, hreg.mFourierCoeff_pos_leg j v k,
      hreg.fibre_schwartz k v, hreg.fibre_eq k, hA]
    rw [CylinderFourier.euclidCoordDerivX_schwartz j (b k)]
    simp only [SchwartzMap.sub_apply, SchwartzMap.smul_apply, smul_eq_mul]
    ring
  -- Step 3: transport both fibres across the a.e. identifications.
  have hDthfib : fiberCoeff (Dth j) k =ᵐ[volume] fun v => A v := by
    filter_upwards [CylinderFourier.ae_slice_of_ae_cylinderMeasure (hDh j)] with v hv
    rw [fiberCoeff, CylinderFourier.mFourierCoeff_congr_ae hv k, hfib v]
  -- Step 4: the transform of `A` is the symbol times the transform of `b k`.
  rw [srcCoeffIntegral_eq_srcFourier_fiberCoeff, srcCoeffIntegral_eq_srcFourier_fiberCoeff,
    srcFourier_congr_ae hDthfib η, srcFourier_congr_ae (hhfib k) η, dtSymbol_eq_sub,
    srcFourier_eq_srcFtCLM, srcFourier_eq_srcFtCLM, hA, map_sub, map_smul]
  rw [SchwartzMap.sub_apply, SchwartzMap.smul_apply, smul_eq_mul,
    CylinderFourier.srcFtCLM_lineDerivOp_apply]
  ring

/-- **D18. `def:P08-field`: `𝒟ₜ = ∇_v − t∇_z` is the Fourier multiplier with symbol
`i(η − tk)` componentwise.**

Given a profile `h : CylinderL2 d d` presented a.e. by an explicit representative `G`, a family
`Dt` presented a.e. by `Dth`, and the identification of `Dt` on the box with
`CoordSobolev.shiftedVelocityDeriv t (dtLift G)`, the mixed coefficients of `Dth j` are those of
`h` multiplied by `Nonlinear.dtSymbol t k η j` — **pointwise** in `(k, η)`, which is what
`prod_deriv`, `NLeps_coeff` and `commutator_coeff` consume.

Note what is *not* here: nothing constructs `Dth`, and nothing proves a `MemLp`. The `L²`
realization of the derivative image stays with the caller. -/
theorem isDtCoeff_of_shiftedVelocityDeriv (t : ℝ) (h : CylinderL2 d d)
    (Dth : Fin d → CylinderL2 d d)
    (G : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
    (Dz : Fin d → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
    (b : (Fin d → ℤ) → 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (Dt : Fin d → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
    (hreg : DtBridgeRegular d G Dz b)
    (hh : (h : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d] fun p => G p.1 p.2)
    (hDt : ∀ (j : Fin d) (y : Geometry.X d) (v : EuclideanSpace ℝ (Fin d)),
      Dt j (Internal.TorusBox.boxToTorus y) v
        = CoordSobolev.shiftedVelocityDeriv t (dtLift G) y
          ((CoordSobolev.toEuclid d).symm v) j)
    (hDh : ∀ j, (Dth j : Cylinder d d → ℂ)
      =ᵐ[cylinderMeasure d d] fun p => Dt j p.1 p.2) :
    IsDtCoeff t h Dth :=
  isDtCoeff_of_fiberCoeff_ae t h Dth G Dz b Dt hreg
    (fun k => by
      filter_upwards [CylinderFourier.ae_slice_of_ae_cylinderMeasure hh] with v hv
      rw [fiberCoeff, CylinderFourier.mFourierCoeff_congr_ae hv k, hreg.fibre_schwartz k v])
    hDt hDh

/-- **D18, the door a caller holding `AnalysisBase`'s reified `ass:P08-S` walks through.** Same
conclusion, with `CylinderFourier.SchwartzPositionCoeff h b` in place of the representative
identification `hh`.

This exists because `DtBridgeRegular.fibre_schwartz` is **exact** where
`SchwartzPositionCoeff` is a.e., so a caller holding the latter cannot feed the bundle for `h` — see
this module's "Why `fibre_schwartz` is exact" section. `fiberCoeff_eq_schwartz` is what closes that
gap, and it closes it precisely here: the profile's own fibres enter the assembly only a.e., so the
a.e. form is enough for *them*, while the derivative side still needs the exact form. -/
theorem isDtCoeff_of_schwartzPositionCoeff (t : ℝ) (h : CylinderL2 d d)
    (Dth : Fin d → CylinderL2 d d)
    (G : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
    (Dz : Fin d → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
    (b : (Fin d → ℤ) → 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (Dt : Fin d → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
    (hreg : DtBridgeRegular d G Dz b)
    (hb : CylinderFourier.SchwartzPositionCoeff h b)
    (hDt : ∀ (j : Fin d) (y : Geometry.X d) (v : EuclideanSpace ℝ (Fin d)),
      Dt j (Internal.TorusBox.boxToTorus y) v
        = CoordSobolev.shiftedVelocityDeriv t (dtLift G) y
          ((CoordSobolev.toEuclid d).symm v) j)
    (hDh : ∀ j, (Dth j : Cylinder d d → ℂ)
      =ᵐ[cylinderMeasure d d] fun p => Dt j p.1 p.2) :
    IsDtCoeff t h Dth :=
  isDtCoeff_of_fiberCoeff_ae t h Dth G Dz b Dt hreg
    (fun k => fiberCoeff_eq_schwartz hb k) hDt hDh

/-! ## The coordinate calculus the witness needs -/

/-- The lattice functional `y ↦ ⟪ℓ, y⟫` on the `2π`-box, complexified, as a continuous linear map.
It is its own derivative, which is what makes the mode `e^{i⟪ℓ,y⟫}` differentiable with no
computation beyond `HasFDerivAt.cexp`. -/
noncomputable def modeCLM (ℓ : Fin d → ℤ) : Geometry.X d →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp
    (∑ i : Fin d, (ℓ i : ℝ) • (ContinuousLinearMap.proj i : Geometry.X d →L[ℝ] ℝ))

theorem modeCLM_apply (ℓ : Fin d → ℤ) (y : Geometry.X d) :
    modeCLM ℓ y = ((∑ i, (ℓ i : ℝ) * y i : ℝ) : ℂ) := by
  simp [modeCLM]

theorem modeCLM_single (ℓ : Fin d → ℤ) (j : Fin d) :
    modeCLM ℓ (Pi.single j (1 : ℝ) : Geometry.X d) = ((ℓ j : ℝ) : ℂ) := by
  rw [modeCLM_apply]
  congr 1
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)
    (fun i _ hij => by simp [hij])]
  simp

/-- The pullback of the mode `mFourier ℓ` along `boxToTorus`, times a constant, is differentiable on
the box, with derivative `(mFourier ℓ · c) • (i · ⟪ℓ, ·⟫)`. -/
theorem hasFDerivAt_mFourier_boxToTorus_mul (ℓ : Fin d → ℤ) (c : ℂ) (y : Geometry.X d) :
    HasFDerivAt (fun y' : Geometry.X d =>
        UnitAddTorus.mFourier ℓ (Internal.TorusBox.boxToTorus y') * c)
      (c • (UnitAddTorus.mFourier ℓ (Internal.TorusBox.boxToTorus y)
        • (Complex.I • modeCLM ℓ))) y := by
  have hpull : (fun y' : Geometry.X d =>
      UnitAddTorus.mFourier ℓ (Internal.TorusBox.boxToTorus y') * c)
      = fun y' : Geometry.X d => Complex.exp (Complex.I * modeCLM ℓ y') * c := by
    funext y'
    rw [Internal.TorusBox.mFourier_boxToTorus, modeCLM_apply]
  have hval : UnitAddTorus.mFourier ℓ (Internal.TorusBox.boxToTorus y)
      = Complex.exp (Complex.I * modeCLM ℓ y) := by
    rw [Internal.TorusBox.mFourier_boxToTorus, modeCLM_apply]
  have hlin : HasFDerivAt (fun y' : Geometry.X d => Complex.I * modeCLM ℓ y')
      (Complex.I • modeCLM ℓ) y := (modeCLM ℓ).hasFDerivAt.const_mul Complex.I
  rw [hpull, hval]
  exact hlin.cexp.mul_const c

/-- The coordinate derivative of the mode on the box: `∂_{y_j} e^{i⟪ℓ,y⟫} = i ℓ_j e^{i⟪ℓ,y⟫}`.
**This is the factor the position leg of the bridge multiplies by**, and it is nonzero exactly when
`ℓ_j ≠ 0` — which is why the satisfiability witness below is stated at a general `ℓ`. -/
theorem coordDerivX_mFourier_boxToTorus_mul (ℓ : Fin d → ℤ) (c : ℂ) (j : Fin d)
    (y : Geometry.X d) :
    CoordSobolev.coordDerivX j (fun y' : Geometry.X d =>
        UnitAddTorus.mFourier ℓ (Internal.TorusBox.boxToTorus y') * c) y
      = Complex.I * ((ℓ j : ℝ) : ℂ)
        * (UnitAddTorus.mFourier ℓ (Internal.TorusBox.boxToTorus y) * c) := by
  rw [CoordSobolev.coordDerivX_def, (hasFDerivAt_mFourier_boxToTorus_mul ℓ c y).fderiv]
  simp only [ContinuousLinearMap.smul_apply, modeCLM_single, smul_eq_mul]
  ring

/-! ## `DtBridgeRegular` is satisfiable, and at a mode that exercises the position leg -/

/-- **D19a. The satisfiability witness**, and it is not optional: without it `D18` would sit in the
same class as `MATH-P08-PacketC-nonvacuity` — a theorem whose hypotheses no gate in this repository
can see are meetable, since `check_axioms` inspects the proof term and not the hypotheses.

The witness is the separable product `G x v = e_ℓ(x) · χ v` at an **arbitrary lattice mode `ℓ`** and
an arbitrary Schwartz `χ`, with the position derivative descent
`Dz j x v = i ℓ_j · e_ℓ(x) χ v`. The Schwartz family it exhibits is
`b k = mFourierCoeff (e_ℓ) k • χ`, which is what `mFourierCoeff_const_mul` produces, so **no
orthogonality of the modes is needed** as an input.

**Why `ℓ` is general and not `0`.** At `ℓ = 0` we have `e_0 = 1`, so `Dz = 0` and the position-leg
identity `mFourierCoeff (Dz j · v) k = i k_j · mFourierCoeff (G · v) k` degenerates to `0 = 0` for
every `k ≠ 0` — the `i k_j` half of the bridge, which is the half the translation-subgroup argument
of `Base/TorusLineDeriv/Engine.lean` exists to prove, would then be exercised by nothing in the
tree. At `ℓ ≠ 0` the descent is a genuinely nonzero object obtained by actually differentiating
`e^{i⟪ℓ,y⟫}` (`coordDerivX_mFourier_boxToTorus_mul`), and
`DtBridgeRegular.mFourierCoeff_pos_leg` at this instance *derives* the orthogonality
`mFourierCoeff (e_ℓ) k = 0` for `k ≠ ℓ` rather than assuming it. The `ℓ = 0` case is still
available and is the old degenerate witness. -/
theorem dtBridgeRegular_of_mFourier_mul_schwartz (ℓ : Fin d → ℤ)
    (χ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    DtBridgeRegular d
      (fun x v => UnitAddTorus.mFourier ℓ x * χ v)
      (fun j x v => Complex.I * ((ℓ j : ℝ) : ℂ) * (UnitAddTorus.mFourier ℓ x * χ v))
      (fun k => (UnitAddTorus.mFourierCoeff
        (fun x : UnitAddTorus (Fin d) => UnitAddTorus.mFourier ℓ x) k) • χ) := by
  have hmode : Continuous fun x : UnitAddTorus (Fin d) => UnitAddTorus.mFourier ℓ x :=
    (UnitAddTorus.mFourier ℓ).continuous
  have hsm : ∀ v : EuclideanSpace ℝ (Fin d), AEStronglyMeasurable
      (fun x : UnitAddTorus (Fin d) => UnitAddTorus.mFourier ℓ x * χ v) (torusMeasure d) :=
    fun v => hmode.aestronglyMeasurable.mul_const _
  have hnorm : ∀ (x : UnitAddTorus (Fin d)) (z : ℂ),
      ‖UnitAddTorus.mFourier ℓ x * z‖ = ‖z‖ := by
    intro x z
    rw [norm_mul, CylinderFourier.norm_mFourier_apply, one_mul]
  have hvd : ∀ (j : Fin d) (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)),
      CoordSobolev.euclidCoordDerivX j
          (fun v' => UnitAddTorus.mFourier ℓ x * χ v') v
        = UnitAddTorus.mFourier ℓ x
          * CoordSobolev.euclidCoordDerivX j (fun v' => χ v') v :=
    fun j x v => CoordSobolev.euclidCoordDerivX_const_mul j _ v χ.differentiableAt
  -- one constant bounds every velocity derivative, uniformly in the component and the point
  set Cv : ℝ := ∑ i : Fin d, SchwartzMap.seminorm ℝ 0 0
    (∂_{(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin d))} χ) with hCvdef
  have hCv : ∀ (j : Fin d) (v : EuclideanSpace ℝ (Fin d)),
      ‖CoordSobolev.euclidCoordDerivX j (fun v' => χ v') v‖ ≤ Cv := by
    intro j v
    rw [CylinderFourier.euclidCoordDerivX_schwartz j χ]
    refine le_trans (SchwartzMap.norm_le_seminorm ℝ _ v) ?_
    rw [hCvdef]
    exact Finset.single_le_sum (f := fun i : Fin d => SchwartzMap.seminorm ℝ 0 0
      (∂_{(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin d))} χ))
      (fun i _ => apply_nonneg _ _) (Finset.mem_univ j)
  -- and one constant bounds every position derivative
  set Cz : ℝ := (∑ i : Fin d, |(ℓ i : ℝ)|) * SchwartzMap.seminorm ℝ 0 0 χ with hCzdef
  refine
    { slice_meas := hsm
      slice_int := fun v =>
        CylinderFourier.integrable_of_bound_torusMeasure (hsm v) ‖(χ v : ℂ)‖
          (fun x => le_of_eq (hnorm x (χ v)))
      pos_diff := fun v y => (hasFDerivAt_mFourier_boxToTorus_mul ℓ (χ v) y).differentiableAt
      pos_descend := fun j v y => (coordDerivX_mFourier_boxToTorus_mul ℓ (χ v) j y).symm
      pos_deriv_meas := fun j v => (hmode.aestronglyMeasurable.mul_const _).const_mul _
      pos_bound := ⟨Cz, fun j v y => ?_⟩
      vel_diff := fun x v => χ.differentiableAt.const_mul _
      vel_deriv_meas := fun j v => by
        simpa only [hvd] using (hmode.aestronglyMeasurable.mul_const
          (CoordSobolev.euclidCoordDerivX j (fun v' => χ v') v))
      vel_bound := ⟨Cv, fun j x v => ?_⟩
      fibre_schwartz := fun k v => ?_ }
  · have hn : ‖Complex.I * ((ℓ j : ℝ) : ℂ)
        * (UnitAddTorus.mFourier ℓ (Internal.TorusBox.boxToTorus y) * (χ v : ℂ))‖
      = |(ℓ j : ℝ)| * ‖(χ v : ℂ)‖ := by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        hnorm]
    rw [coordDerivX_mFourier_boxToTorus_mul ℓ (χ v) j y, hn, hCzdef]
    refine mul_le_mul ?_ (SchwartzMap.norm_le_seminorm ℝ χ v) (norm_nonneg _)
      (Finset.sum_nonneg fun i _ => abs_nonneg _)
    exact Finset.single_le_sum (f := fun i : Fin d => |(ℓ i : ℝ)|)
      (fun i _ => abs_nonneg _) (Finset.mem_univ j)
  · rw [hvd j x v, hnorm]
    exact hCv j v
  · rw [show (fun x : UnitAddTorus (Fin d) => UnitAddTorus.mFourier ℓ x * (χ v : ℂ))
        = fun x : UnitAddTorus (Fin d) => (χ v : ℂ) * UnitAddTorus.mFourier ℓ x from
      funext fun x => mul_comm _ _, CylinderFourier.mFourierCoeff_const_mul]
    rw [SchwartzMap.smul_apply, smul_eq_mul, mul_comm]

end

end LandauDamping.Nonlinear
