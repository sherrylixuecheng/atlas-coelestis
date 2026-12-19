import LandauDamping.RegularizedVP.CarrierBridge
import LandauDamping.Base.CoordSobolev

/-!
# L8 -- exact skew cancellation (`lem:P00B-skew-cancellation`)

The quadratic pairing `re ⟪f, S_ε(𝓕·𝒟ₜ u)⟫` vanishes **exactly** -- no constant, no
error term. This is what makes the `L²` energy estimate of `EnergyEstimates.lean`
close: the nonlinear transport term contributes nothing to the growth of the physical
energy.

## The gates, and which of them are still seams

Four of the inputs are carried as explicit propositions rather than derived. Two of them are
still the honest seam of a packet-grade argument the source itself marks incomplete; **two are
now derivable, and one of those is derivable with strictly less than the source assumes.**

* `ZPeriodicLift` -- `z`-block `P`-periodicity of the lift, which is what makes the
  `z`-boundary flux free on `𝕋^d`. Still a gate here, and rightly: it is a property of the
  lift, not something this layer could establish. It *is* derived on the `Gevrey/Nonlinear`
  side (`Nonlinear.Witness.zPeriodicLift_dtLift`, at `P = 2π`, from `boxToTorus`'s fibres).
* `VDecayFlux` -- the `v`-direction boundary flux at infinity. The source flags this as
  a `MISSING_HYPOTHESIS` in its own analysis, so it was a hypothesis here too, threaded
  through the bundle's `vDecayClass` parameter. **`P16b` item 31 retires it as a *necessary*
  input.** `RegularizedVP.integral_fderiv_eq_zero_of_integrable`
  (`Concrete/IBP.lean`) gets `∫ ∂_j G = 0` over `ℝ^d` from Mathlib's
  `integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable` at `g ≡ 1`, which needs **two
  integrability conditions and no decay-at-infinity hypothesis at all**. So the `v`-boundary
  flux vanishes for integrability reasons, and the source's own missing hypothesis was not
  needed for this step.
* `ShiftedDivIBP` -- the integration-by-parts identity over `[0,P)^d × ℝ^d` with the
  boundary flux vanishing. A genuine equation of Bochner integrals, never `True`.
  **`P16b` item 33 makes it a theorem**: `RegularizedVP.shiftedDivIBP_of_integrable`
  (`Concrete/IBP.lean`) derives it from smoothness of the field and the lift, `P`-periodicity
  of **both**, and integrability per direction -- the `v`-half by item 31 after Fubini, the
  `z`-half by `integral_box_fderiv_z_eq_zero` (Fubini over the `j`-th coordinate, the
  fundamental theorem on `[0,P]`, boundary killed by periodicity). It needs `0 < d`, since the
  Pi-order `Set.Ico (0 : X d) (fun _ => P)` is empty at `d = 0`.
* `LiftL2Transport` -- the lift ↔ `L²` transport, i.e. that the inner product of the
  descended lifts in the ambient Hilbert space is the lift integral. This is the seam
  where the Euclidean lift `X d = Fin d → ℝ` meets whatever measure space the ambient
  space is built over, and it is **gated rather than constructed** so that no
  box ↔ torus identification is fabricated. Still a gate here; supplied concretely by
  `Nonlinear.Witness.liftL2Transport_of_isBoxLift` (`0 < d`, `P = 2π`).

**The gates stay, and that is not inertia.** `l2_skew_cancellation` is consumed at two
different carriers (`H_phys d` and `CylinderL2 d d`) and two different periods, and item 33's
theorem carries hypotheses this layer's statement does not -- in particular `P`-periodicity of
the **field** `F`, which the concrete `pullbackField` satisfies only because it is a finite
Fourier sum. Specializing the layer to the derivable case would narrow it for no gain. What
*has* changed is the honest reading of the note below about unused hypotheses: it predicted
that a future discharge of `hIBP` would have to use exactly `hu_per`, `hF_smooth` and
`hdecay`, and item 33 uses the first two and **not** the third.

## What *is* genuinely proved

`re_fderiv_normSq` (the one-direction chain rule for `‖·‖²`, whose content is that
`conj g · Dg + g · conj(Dg)` is a complex number plus its own conjugate),
`re_conj_mul_skewIntegrand` (the pointwise real-part identity, applying that kernel to
both `fderiv` slots of `𝒟ₜ = ∇_v − t∇_z`), `re_inner_skew_reduction` (self-adjointness
of `S_ε` plus the transport gate), and the assembly `l2_skew_cancellation`.

## Surface note -- two different spaces, and the ambient one is abstract

The lift lives on the Euclidean `X d = Fin d → ℝ` (a genuine `NormedSpace ℝ`, which is
what lets `fderiv` be taken in each block), while the pairing is taken in an ambient
complex inner-product space `H`. These are **not** the same space, and nothing here
identifies them -- that is exactly what `LiftL2Transport` is for. The vector structure
(`F ∈ ℝ^d`, `𝒟ₜu ∈ ℂ^d`, the `−t∇_z` term, the per-component dot product) is kept
explicit throughout.

**`H` is a bare `{H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]`, deliberately.**
The layer was written at `H = H_phys d = L²(volume)` over `ZV d`, and every consumer in
`RegularizedVP` still instantiates it there by unification. But the proofs below use
*nothing* about the carrier beyond the complex inner product: no `Lp`, no measure, no
`MemLp`, no completeness, no `IsScalarTower` (in particular `instIsScalarTowerHphys` of
`CarrierBridge.lean` is not used by any of them). Generalizing the binder is therefore
free -- the proof scripts are unchanged -- and it is what lets `Gevrey/Nonlinear`'s
`prop:P08-decomp` reach `lem:P08-drift`(ii) on the cylinder carrier `CylinderL2 d d`
**without** transporting anything across the `cylinderMeasure ↔ volume` measure seam.
The alternative (a `subst`-based isometry from the measure equality) was measured and
rejected; it drags in the `MATH-torus-instance` instance diamond for no gain.

The binder `descendToHphys` keeps its historical name at every declaration so that no call
site changes; read it as "the descent map into the ambient space".

## Surface note -- the period is a parameter too, for the same measured reason

`ZPeriodicLift`, `fundamentalDomain`, `ShiftedDivIBP` and `LiftL2Transport` carry a period
`P : ℝ`. The layer was written at `P = 1` (the unit cell), and every `RegularizedVP` consumer
still instantiates it there. But `Gevrey/Nonlinear`'s `prop:P08-decomp` reads position through
`Internal.TorusBox.boxToTorus`, which is `x ↦ x / (2π)`, so its lifts are `2π`-periodic: at
`P = 1` its drift gates and its `𝒟ₜ` gates would demand a lift periodic in two incommensurable
periods, hence (being continuous) constant in `z`. Carrying `P` is what keeps one bundle in one
normalization. **This is not a rescaling of `z`**: `shiftedVelocityDeriv` is untouched and no
factor appears anywhere; only the periodicity requirement and the integration domain move.
Like the carrier generalization, the period is *inert* -- no proof below inspects the
fundamental domain, and the change cost zero proof lines. See `MATH-P08-drift-period-cover`.

**Update 2026-08-09: `P = 2π` on the `Gevrey/Nonlinear` side is now derived, not chosen.** That
entry stayed open after the parameterization for one reason -- `Algebraic.lean` *asserted*
`P = 2 * Real.pi` to match `dtLift`, and nothing proved a lift factoring through `boxToTorus` was
`2π`-periodic, so a change to that normalization would have desynchronized the two halves with no
gate firing. `Nonlinear.Witness.zPeriodicLift_dtLift`
(`Gevrey/Nonlinear/Witness/Lift.lean`) proves `ZPeriodicLift (2 * Real.pi) (dtLift G)` for an
**arbitrary** profile `G`, from `Internal.TorusBox.boxToTorus`'s fibres alone; such a change now
breaks a build. `MATH-P08-drift-period-cover` is **closed**. `P = 1` remains this layer's own
instantiation, and is a convention.

## Provenance

Ported from `PDE/Kinetic/RegularizedVP/SkewCancellation.lean` at TestProject tag
`phase4-reference` (`d806e17`). Statements and proofs verbatim; the shifted-derivative
operators are re-pointed from the source's `FieldTrace` namespace onto this repo's
`CoordSobolev` (Stage 5 moved them, for the reason that page records), the geometry
namespace is `Geometry` rather than `PDEGeometry`, and `H_phys` is `CarrierBridge`'s.
-/

open Geometry MeasureTheory CoordSobolev
open scoped ComplexConjugate Topology

noncomputable section

namespace RegularizedVP

variable {d : ℕ}

/-- The fundamental domain `[0,P)^d × ℝ^d` of the `(z,v)`-lift: the `z`-block runs over a
fundamental box of the `P`-periodic cover of the torus `𝕋^d` (so the `z`-boundary flux is free by
periodicity), the `v`-block over all of `ℝ^d`.

**The period is a parameter, and it must be the one the lift is actually periodic in.**  The layer
was written at `P = 1`, and every `RegularizedVP` consumer still instantiates it there.  But
`Gevrey/Nonlinear`'s `prop:P08-decomp` reads position through `Internal.TorusBox.boxToTorus`
(`x ↦ x / (2π)`), whose lifts are `2π`-periodic, and a continuous function periodic in both `1`
and `2π` is constant in `z` — the two normalizations are incommensurable.  Carrying `P` is what
keeps a single bundle in one normalization; `MATH-P08-drift-period-cover` records the seam this
parameter closes.  Nothing in this layer's proofs inspects the domain, so the parameter is inert:
it changed no proof line. -/
def fundamentalDomain (d : ℕ) (P : ℝ) : Set (X d × X d) :=
  (Set.Ico (0 : X d) (fun _ => P)) ×ˢ (Set.univ : Set (X d))

/-- At `P = 1` the fundamental domain is the unit cell `[0,1)^d × ℝ^d` the layer was written
against: `(1 : X d)` is `fun _ => (1 : ℝ)`, so this is definitional. -/
theorem fundamentalDomain_one (d : ℕ) :
    fundamentalDomain d 1 = (Set.Ico (0 : X d) 1) ×ˢ (Set.univ : Set (X d)) := rfl

/-- `‖u‖²` lifted to `ℂ`: `normSqC u z v = (‖u z v‖^2 : ℂ)`. -/
def normSqC (u : X d → X d → ℂ) : X d → X d → ℂ :=
  fun z v => ((‖u z v‖ ^ 2 : ℝ) : ℂ)

/-- The skew integrand `𝓕 · 𝒟ₜu`: `F ∈ ℝ^d`, `𝒟ₜu ∈ ℂ^d`, summed per component. The
`−t∇_z` term is explicit inside `shiftedVelocityDeriv`. -/
def skewIntegrand (t : ℝ) (F : X d → X d → (Fin d → ℝ)) (u : X d → X d → ℂ) :
    X d → X d → ℂ :=
  fun z v => ∑ j : Fin d, ((F z v j : ℝ) : ℂ) * shiftedVelocityDeriv t u z v j

/-- **`v`-decay flux** predicate -- always an explicit hypothesis, never derived: for each
`z`, the weighted field `‖u z v‖² • F z v` tends to `0` along the cocompact filter in `v`.
That is the boundary-flux-at-infinity input the `v`-direction divergence theorem needs,
and the source marks it as a missing hypothesis of its own argument. -/
def VDecayFlux (_t : ℝ) (F : X d → X d → (Fin d → ℝ)) (u : X d → X d → ℂ) : Prop :=
  ∀ z : X d, Filter.Tendsto (fun v : X d => (‖u z v‖ ^ 2) • F z v)
    (Filter.cocompact (X d)) (𝓝 0)

/-- **`z`-block `P`-periodicity** of the lift: shifting any `z`-coordinate by the period `P` leaves
`u` unchanged. This makes the `z`-boundary flux free on `𝕋^d`, provided the fundamental domain is
taken at the *same* `P` — which is why both carry the period explicitly.

`P = 1` is the unit-cell convention of the `RegularizedVP` layer. `P = 2π` is **not** a convention:
it is forced by `Internal.TorusBox.boxToTorus`, hence holds of `Gevrey/Nonlinear`'s `dtLift`, and
since 2026-08-09 it is derived rather than asserted — `Nonlinear.Witness.zPeriodicLift_dtLift`
proves `ZPeriodicLift (2 * Real.pi) (dtLift G)` for every profile `G`
(`MATH-P08-drift-period-cover`, closed). This docstring called both numbers "the convention" until
then. -/
def ZPeriodicLift (P : ℝ) (u : X d → X d → ℂ) : Prop :=
  ∀ (z v : X d) (j : Fin d), u (z + Pi.single j P) v = u z v

/-- **Integration-by-parts gate**: the shifted-divergence identity over `[0,P)^d × ℝ^d`
with the boundary flux vanishing. The integral of `∑_j F_j · (𝒟ₜ(normSqC u))_j` equals
minus the integral of `(𝒟ₜ · F) · ‖u‖²`. A genuine equation of real Bochner integrals,
never `True`.

`P` is the period of the `z`-cover; it must be the one `ZPeriodicLift` is stated at, since
periodicity in `P` is what makes the `z`-boundary flux over `[0,P)^d` cancel. -/
def ShiftedDivIBP (P t : ℝ) (F : X d → X d → (Fin d → ℝ)) (u : X d → X d → ℂ) : Prop :=
  (∫ p in fundamentalDomain d P, ∑ j : Fin d,
      (F p.1 p.2 j) * (shiftedVelocityDeriv t (normSqC u) p.1 p.2 j).re)
    = - ∫ p in fundamentalDomain d P,
        (shiftedDivergence t (fun z' v' j => ((F z' v' j : ℝ) : ℂ)) p.1 p.2).re
          * ‖u p.1 p.2‖ ^ 2

/-- **Lift ↔ `L²` transport gate**: the real part of the ambient inner product of the
descended lifts equals the lift integral of `conj(u) · W` over `[0,P)^d × ℝ^d`. Carries the
integrability that lets `.re` and `∫` commute. Genuine proposition, never `True` -- and the
only place the Euclidean lift meets the ambient measure space.

The ambient space is any complex inner-product space; at `H = H_phys d`, `P = 1` this is the
original `Lp(ZV)` statement, and at `H = CylinderL2 d d`, `P = 2π` it is the gate
`prop:P08-decomp` supplies (that is the cover `Internal.TorusBox.boxToTorus` and hence `dtLift`
use). -/
def LiftL2Transport {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (P : ℝ)
    (descendToHphys : (X d → X d → ℂ) → H)
    (u : X d → X d → ℂ) (W : X d → X d → ℂ) : Prop :=
  (inner ℂ (descendToHphys u) (descendToHphys W)).re
    = ∫ p in fundamentalDomain d P, (conj (u p.1 p.2) * W p.1 p.2).re

/-- **The analytic kernel** -- the one-direction `fderiv` chain rule for `‖·‖²`. For
`g : X d → ℂ` differentiable at `x` and a direction `h`, the real part of the directional
derivative of `w ↦ (‖g w‖² : ℂ)` is `2 · Re(conj (g x) · D g x h)`.

The genuine analytic content: writing `‖g‖² = conj g · g`, the product rule produces
`conj (g x) · Dg + g x · conj(Dg)`, a complex number plus its own conjugate, whose real
part is twice the real part of `conj (g x) · Dg`. -/
theorem re_fderiv_normSq {g : X d → ℂ} {x : X d} (hg : DifferentiableAt ℝ g x)
    (h : X d) :
    (fderiv ℝ (fun w => ((‖g w‖ ^ 2 : ℝ) : ℂ)) x h).re
      = 2 * (conj (g x) * fderiv ℝ g x h).re := by
  -- Rewrite the squared norm as `conj g · g`.
  have hfun : (fun w => ((‖g w‖ ^ 2 : ℝ) : ℂ)) = fun w => conj (g w) * g w := by
    funext w
    rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
  -- `HasFDerivAt` facts for `g`, for `conj ∘ g`, and for the product `conj g · g`.
  have hgf : HasFDerivAt g (fderiv ℝ g x) x := hg.hasFDerivAt
  have hconjAt : HasFDerivAt (fun z : ℂ => conj z) (Complex.conjCLE : ℂ →L[ℝ] ℂ) (g x) :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt
  have hconj : HasFDerivAt (fun w => conj (g w))
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ g x)) x :=
    hconjAt.comp x hgf
  have hmul : HasFDerivAt (fun w => conj (g w) * g w)
      (conj (g x) • fderiv ℝ g x
        + g x • (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ g x)) x :=
    hconj.mul hgf
  rw [hfun, hmul.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
    smul_eq_mul]
  -- `(conj (g x) · a + g x · conj a).re = 2 · (conj (g x) · a).re`.
  rw [Complex.add_re]
  have e1 : (g x * conj (fderiv ℝ g x h)).re = (conj (g x) * fderiv ℝ g x h).re := by
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  rw [e1]; ring

/-- **The pointwise real-part identity.** For a lift `u` differentiable in each block at
`(z,v)` and a *real* field `F`, the real part of `conj(u) · (𝓕·𝒟ₜu)` equals
`½ ∑_j F_j · Re (𝒟ₜ‖u‖²)_j`.

Both `fderiv` slots of `shiftedVelocityDeriv` (the `∂_{v_j}` slot at `w ↦ u z w` and the
`−t·∂_{z_j}` slot at `y ↦ u y v`) are handled by `re_fderiv_normSq`; the real coefficient
`−t` and the real field `F z v j` both commute with `.re`. -/
theorem re_conj_mul_skewIntegrand {t : ℝ} {F : X d → X d → (Fin d → ℝ)}
    {u : X d → X d → ℂ} {z v : X d}
    (hv : DifferentiableAt ℝ (fun w : X d => u z w) v)
    (hz : DifferentiableAt ℝ (fun y : X d => u y v) z) :
    (conj (u z v) * skewIntegrand t F u z v).re
      = (1 / 2) * ∑ j : Fin d, (F z v j)
          * (shiftedVelocityDeriv t (normSqC u) z v j).re := by
  -- Push `conj (u z v) ·` into the defining sum and distribute `.re`; reduce to one component.
  simp only [skewIntegrand]
  rw [Finset.mul_sum, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  -- The analytic kernel applied to each `fderiv` slot of `𝒟ₜ‖u‖²`.
  have hNv : (fderiv ℝ (fun w : X d => normSqC u z w) v (Pi.single j (1 : ℝ))).re
      = 2 * (conj (u z v) *
          fderiv ℝ (fun w : X d => u z w) v (Pi.single j (1 : ℝ))).re :=
    re_fderiv_normSq hv _
  have hNz : (fderiv ℝ (fun y : X d => normSqC u y v) z (Pi.single j (1 : ℝ))).re
      = 2 * (conj (u z v) *
          fderiv ℝ (fun y : X d => u y v) z (Pi.single j (1 : ℝ))).re :=
    re_fderiv_normSq hz _
  -- Expand both shifted-velocity derivatives; rewrite the right `.re` via the kernel.
  simp only [shiftedVelocityDeriv_def]
  rw [Complex.sub_re, Complex.re_ofReal_mul, hNv, hNz]
  set Dv := fderiv ℝ (fun w : X d => u z w) v (Pi.single j (1 : ℝ))
  set Dz := fderiv ℝ (fun y : X d => u y v) z (Pi.single j (1 : ℝ))
  -- Rearrange the left product so the real coefficients factor out of `.re`.
  rw [show conj (u z v) * (((F z v j : ℝ) : ℂ) * (Dv - (t : ℂ) * Dz))
        = ((F z v j : ℝ) : ℂ) * (conj (u z v) * Dv)
          - ((t * F z v j : ℝ) : ℂ) * (conj (u z v) * Dz) by push_cast; ring,
      Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  ring

/-- **Self-adjoint reduction and inner → integral transport.**

Given self-adjointness of `Seps`, the representation `descendToHphys u = Seps f`, and the
transport gate, the real part of the ambient pairing of `f` with the skew integrand
collapses to the explicit lift integral `½ ∫ ∑_j F_j · Re (𝒟ₜ‖u‖²)_j`.

Self-adjointness moves `Seps` off the second slot; the representation rewrites `Seps f` to
`descendToHphys u`; the transport gate passes to the lift integral; the pointwise identity
is applied under the integral and `½` pulled out. The box ↔ torus identification is *not*
derived -- it is the content of the supplied gate.

Regime: every `d`, `t`, every period `P` (no positivity needed -- the domain is never inspected),
real field `F`, and **every** complex inner-product space `H` -- nothing about the carrier is used
beyond its inner product (module docstring). -/
theorem re_inner_skew_reduction {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {t : ℝ} {F : X d → X d → (Fin d → ℝ)}
    {u : X d → X d → ℂ}
    {Seps : H → H}
    {descendToHphys : (X d → X d → ℂ) → H}
    {f : H} (P : ℝ)
    (hu_diff : ∀ z v : X d,
      DifferentiableAt ℝ (fun w : X d => u z w) v ∧
        DifferentiableAt ℝ (fun y : X d => u y v) z)
    (hSadj : ∀ a b : H, inner ℂ (Seps a) b = inner ℂ a (Seps b))
    (hu_rep : descendToHphys u = Seps f)
    (htransport : LiftL2Transport P descendToHphys u (skewIntegrand t F u)) :
    (inner ℂ f (Seps (descendToHphys (skewIntegrand t F u)))).re
      = (1 / 2) * ∫ p in fundamentalDomain d P, ∑ j : Fin d,
          (F p.1 p.2 j) * (shiftedVelocityDeriv t (normSqC u) p.1 p.2 j).re := by
  -- Move `Seps` off the second slot, then rewrite `Seps f = descendToHphys u`.
  rw [← hSadj f (descendToHphys (skewIntegrand t F u)), ← hu_rep]
  -- Transport gate: pass to the lift integral of `conj(u) · skewIntegrand`.
  have htr : (inner ℂ (descendToHphys u)
        (descendToHphys (skewIntegrand t F u))).re
      = ∫ p in fundamentalDomain d P,
          (conj (u p.1 p.2) * skewIntegrand t F u p.1 p.2).re := htransport
  rw [htr]
  -- The pointwise identity under the integral.
  have hpt : ∀ p : X d × X d,
      (conj (u p.1 p.2) * skewIntegrand t F u p.1 p.2).re
        = (1 / 2) * ∑ j : Fin d,
            (F p.1 p.2 j) * (shiftedVelocityDeriv t (normSqC u) p.1 p.2 j).re :=
    fun p => re_conj_mul_skewIntegrand (hu_diff p.1 p.2).1 (hu_diff p.1 p.2).2
  rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt)]
  -- Pull the constant `½` out of the integral.
  exact MeasureTheory.integral_const_mul _ _

set_option linter.unusedVariables false in
/-- **L8 -- skew cancellation** (`lem:P00B-skew-cancellation`,
`eq:P00B-skew-cancellation`).

For a smooth, `z`-periodic lift `u` represented through the supplied descent map, and a
smooth *real* field `F` whose shifted divergence vanishes, the real part of the ambient
pairing of `f` with the skew integrand `𝓕 · 𝒟ₜu` vanishes **exactly** -- no constant, no
error term.

`re_inner_skew_reduction` collapses the pairing to `½ ∫ ∑_j F_j · Re (𝒟ₜ‖u‖²)_j`; the IBP
gate rewrites that as `−∫ Re(𝒟ₜ·F) · ‖u‖²`; the divergence-free hypothesis makes the
integrand vanish pointwise, so the integral -- and hence the whole expression -- is `0`.

The four gate propositions are the honest seam; the lift ↔ `Lp(ZV)` identification is
carried by `htransport`, never derived.

**Three hypotheses are formally unused, and that is a fact about the gating, not an
oversight.** `hu_per` (`z`-periodicity), `hF_smooth` and `hdecay` (`v`-decay) are exactly
what would *justify* the integration-by-parts identity -- periodicity kills the
`z`-boundary flux, decay kills the `v`-boundary flux at infinity. But `hIBP` assumes that
identity outright, so it already subsumes their consequence and the proof never needs
them. They are kept because they are part of L8's stated surface and because they record
what a future discharge of `hIBP` will have to use; dropping them would make the theorem
*look* stronger while gating exactly as much. The same reading applies to `hu_smooth`,
which **is** used -- for the block differentiability the pointwise identity needs.

**That prediction is now settled, and it was two-thirds right.** `P16b` item 33
(`RegularizedVP.shiftedDivIBP_of_integrable`, `Concrete/IBP.lean`) discharges `hIBP` using
`hu_per` and `hF_smooth` -- plus `P`-periodicity of the *field*, which this statement does not
require -- and **not** `hdecay`. The `v`-boundary flux vanishes from integrability alone
(Mathlib's `integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable` at `g ≡ 1` carries no
decay-at-infinity hypothesis), so the source's own `MISSING_HYPOTHESIS` was never needed for
this step. `hdecay` therefore stays in the surface as a record of the source's argument rather
than as an input to any Lean proof, here or downstream.

**The period `P` is a parameter, and the three period-carrying gates must agree on it.**
`hu_per`, `hIBP` and `htransport` are all stated at the same `P`, which is what makes the bundle
satisfiable at a `z`-nonconstant lift: `1`- and `2π`-periodicity are incommensurable, so a
continuous lift satisfying both is constant in `z`.  `P` is inert in the proof (the fundamental
domain is never inspected), so the generalization cost zero proof lines -- the same measurement as
the carrier generalization above.  No rescaling appears in `shiftedVelocityDeriv`: the `z`
variable is untouched, only the periodicity requirement and the integration domain move.

Regime: every `d`, every `t`, every period `P`, and **every** complex inner-product space `H`. At
`H = H_phys d`, `P = 1` this is L8 as originally landed and as `EnergyEstimates.lean`,
`ProfileGWP/Surfaces.lean` and `Book/MainResults.lean` consume it; at
`H = CylinderL2 d d`, `P = 2π` it is what `prop:P08-decomp`'s Step 5 uses. -/
theorem l2_skew_cancellation {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {t : ℝ}
    {Seps : H → H}
    {f : H}
    {descendToHphys : (X d → X d → ℂ) → H}
    {u : X d → X d → ℂ} {F : X d → X d → (Fin d → ℝ)} (P : ℝ)
    (hu_smooth : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry u))
    (hu_per : ZPeriodicLift P u)
    (hu_rep : descendToHphys u = Seps f)
    (hF_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun p : X d × X d => F p.1 p.2))
    (hSadj : ∀ a b : H, inner ℂ (Seps a) b = inner ℂ a (Seps b))
    (hdivfree : ∀ z v : X d,
      shiftedDivergence t (fun z' v' j => ((F z' v' j : ℝ) : ℂ)) z v = 0)
    (hdecay : VDecayFlux t F u)
    (hIBP : ShiftedDivIBP P t F u)
    (htransport : LiftL2Transport P descendToHphys u (skewIntegrand t F u)) :
    (inner ℂ f (Seps (descendToHphys (skewIntegrand t F u)))).re = 0 := by
  -- Differentiability of `u` in each block from the joint `ContDiff` smoothness.
  have hud : Differentiable ℝ (Function.uncurry u) := hu_smooth.differentiable (by simp)
  have hu_diff : ∀ z v : X d,
      DifferentiableAt ℝ (fun w : X d => u z w) v ∧
        DifferentiableAt ℝ (fun y : X d => u y v) z := by
    intro z v
    have hv : DifferentiableAt ℝ (fun w : X d => (z, w)) v :=
      DifferentiableAt.prodMk (differentiableAt_const z) differentiableAt_fun_id
    have hz : DifferentiableAt ℝ (fun y : X d => (y, v)) z :=
      DifferentiableAt.prodMk differentiableAt_fun_id (differentiableAt_const v)
    have hvc : DifferentiableAt ℝ (Function.uncurry u ∘ fun w : X d => (z, w)) v :=
      (hud (z, v)).comp v hv
    have hzc : DifferentiableAt ℝ (Function.uncurry u ∘ fun y : X d => (y, v)) z :=
      (hud (z, v)).comp z hz
    exact ⟨hvc, hzc⟩
  -- Reduce the pairing to `½ ∫ ∑_j F_j · Re (𝒟ₜ‖u‖²)_j`.
  rw [re_inner_skew_reduction P hu_diff hSadj hu_rep htransport]
  -- The IBP gate rewrites that integral as `−∫ Re(𝒟ₜ·F) · ‖u‖²`.
  rw [hIBP]
  -- The shifted divergence of `F` vanishes, so the integrand is `0` a.e.
  have hzero : (∫ p in fundamentalDomain d P,
      (shiftedDivergence t (fun z' v' j => ((F z' v' j : ℝ) : ℂ)) p.1 p.2).re
        * ‖u p.1 p.2‖ ^ 2) = 0 := by
    have hpt : ∀ p : X d × X d,
        (shiftedDivergence t (fun z' v' j => ((F z' v' j : ℝ) : ℂ)) p.1 p.2).re
          * ‖u p.1 p.2‖ ^ 2 = 0 := by
      intro p
      rw [hdivfree p.1 p.2, Complex.zero_re, zero_mul]
    rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt),
      MeasureTheory.integral_zero]
  rw [hzero]
  ring

end RegularizedVP
