import Mathlib
import LandauDamping.Base.FieldTrace.PullbackField.Bounds
import LandauDamping.RegularizedVP.SkewCancellation
import LandauDamping.Gevrey.Nonlinear.Cancellation.Realness

/-!
# P08 slice 6, items 50, 56, 57 — the annihilation identity and the exact cancellation of the
top-order transport term

`lem:P08-annih` (`eq:P08-annih`, `eq:P08-divfree`) and `lem:P08-drift` (`eq:P08-drift`) of
`IntakeTex/P08_energy_nonlinear_commutator_pedantic.tex`.  The `lem:P08-real` layer is
`Cancellation/Realness.lean`.

This is the one place in the packet where a term is made to **vanish exactly** rather than be
estimated.  Everything else in P08 bounds a modulus; `rem:P08-why-real` explains why that is not
available here — for complex `f_ε` the surviving imaginary part costs a full extra derivative and
`prop:P08-verbatim` is simply false.

## `𝒟ₜ·𝓕_ε = 0` is kinematics, not Poisson (`rem:P08-kinematics`)

The first-pass sketch says the skew term vanishes "because `𝒟ₜ·𝓕_ε = 0`" without saying why.
The natural guess — that this is divergence-freeness of the electric field — is **false**:
`∇·E_ε = ρ_ε ≠ 0` is the Poisson equation.  What is true is stronger and cheaper: `𝒟ₜ` annihilates
*each component* of the pullback of *any* `C¹` field along free transport, because `𝒟ₜ` is the
derivation that is constant along the characteristics `x = z + t·v`.  **No property of `E` is used
at all.**

That is exactly the shape of the repository lemma this item re-exports.
`FieldTrace.shiftedDivergence_pullback_eq_zero` assumes nothing about its field `Φ` beyond
componentwise differentiability, so the false target `∇·E_ε = 0` is **structurally unreachable**
from it: there is no hypothesis slot in which a Poisson equation could be smuggled, and the
conclusion holds for fields that manifestly do not satisfy one.  `rem:P08-kinematics` warns that a
Lean development setting out to prove `∇·E_ε = 0` here "will be trying to prove something false";
the re-export below is the form that cannot make that mistake.

## Item 50 carries its `C¹` hypothesis (restated at a human gate)

The blueprint originally had item 50 discharge differentiability of `E_ε(t,·)` from item 49.  Item
49 is a blueprint **defect** — it cites three declarations that do not compose, and neither repo
has any differentiability theory on `UnitAddTorus` (`MATH-P08-fieldC1-open`).  Item 50 was
restated at the human gate to carry differentiability as an explicit named hypothesis instead, so
the statements below hold for those fields that satisfy it rather than for `E_ε`
unconditionally.  That is a disclosed narrowing and the module page records it; item 50 is no
longer a consumer of item 49.

## The four gated structures, and the two extra hypotheses item 57 needs

`lem:P08-drift`(i) is the repository's `RegularizedVP.l2_skew_cancellation` at `S_ε = id`.  That
theorem already handles complex `u` against a real coefficient field `F`, and its conclusion
`Re⟪·,·⟫ = 0` *is* the source's "purely imaginary".  It carries four of the source's proof steps
as explicit hypotheses — the `z`-periodic lift, the `v`-boundary flux, the shifted-divergence
integration by parts, and the lift-to-`L²` transport — and `drift_pairing_purely_imaginary`
carries them unchanged.

Part (ii) needs the *imaginary* part of the same pairing, and `LiftL2Transport` transports only
the real part.  Rather than introduce a second gate asserting the conclusion, the imaginary half
is obtained from **one more instance of the same gate**, at the argument `i·(F·𝒟ₜu)`, together
with the `ℂ`-linearity of the (abstract, deliberately ungated) descent map at that one point:
`hdescendI` and `htransportI`.  This is disclosed on the module page; the source proves (ii)
directly from `u²` with a second integration by parts, which this route avoids.

## The period is a parameter, and `prop:P08-decomp` needs it to be `2π`

`ZPeriodicLift`, `fundamentalDomain`, `ShiftedDivIBP` and `LiftL2Transport` carry a period `P`
(`RegularizedVP/SkewCancellation.lean`).  Both items below thread one `P` through `hper`, `hIBP`,
`htransport` and `htransportI`, so a caller works in a single normalization.  This matters here
and nowhere else in the repository: `prop:P08-decomp`'s `𝒟ₜ` gates read position through
`Internal.TorusBox.boxToTorus` (`x ↦ x / (2π)`), whose lifts are `2π`-periodic, while the layer's
historical convention was the unit cell `P = 1`.  A continuous lift periodic in both would be
constant in `z`, so at `P = 1` the composed bundle was satisfiable only on `z`-constant data.
`MATH-P08-drift-period-cover` records the finding and this repair.

## The carrier is abstract, and that is what lets `prop:P08-decomp` use these

Both items are stated over an arbitrary `{H : Type*} [NormedAddCommGroup H]
[InnerProductSpace ℂ H]`, matching `RegularizedVP/SkewCancellation.lean` as generalized for
blueprint item 69.  Nothing in either proof uses the carrier beyond its complex inner product —
no `Lp`, no measure, no `MemLp`, no completeness — so the generalization cost **zero** proof
lines and every existing consumer still unifies at `H = H_phys d`.

What it buys: `prop:P08-decomp` lives on the cylinder `CylinderFourier.CylinderL2 d d`, and its
Step 5 (`eq:P08-topgone`) is exactly item 57.  Without the abstract carrier that step would need a
`cylinderMeasure ↔ volume` isometry, which is `MATH-torus-instance`'s instance diamond; with it,
item 57 applies by unification and the measure seam is never crossed.

`rem:P08-tool-caution`(ii) demands that a formalization **discharge** realness and no-boundary
rather than assume the estimate-lint rule's conclusion.  Realness of `F` is discharged by the type
(`F` is `ℝ^d`-valued); realness of `u` is `hureal`; no-boundary is `VDecayFlux` together with
`ShiftedDivIBP`.

## Source

`IntakeTex/P08_energy_nonlinear_commutator_pedantic.tex`: `lem:P08-annih` (`eq:P08-annih`,
`eq:P08-divfree`), `rem:P08-kinematics`, `lem:P08-drift` (`eq:P08-drift`),
`rem:P08-tool-caution`(ii).
-/

namespace LandauDamping.Nonlinear

open Geometry MeasureTheory CoordSobolev CylinderFourier PeriodicBox FieldTrace RegularizedVP
open scoped ComplexConjugate

noncomputable section

variable {d : ℕ}

/-! ## Item 50 — `𝒟ₜ` annihilates the free-transport pullback of any `C¹` field -/

/-- **Item 50 — `eq:P08-annih`, componentwise.**  For a real `C¹` field `E` on the (unwrapped)
torus, each component of the free-transport pullback `𝓕_j(z,v) = E_j(z + t·v)` is annihilated by
the shifted derivative `∂_{v_j} − t ∂_{z_j}`.

Differentiability of `E` is a **named hypothesis**, not a consequence: nothing else about `E` is
used, which is `rem:P08-kinematics`.

Regime: every `d`, every `t ∈ ℝ` (no sign condition), every `(z, v)` and every component `j`. -/
theorem shiftedVelocityDeriv_realTransport_eq_zero {E : X d → (Fin d → ℝ)}
    (hE : ∀ j : Fin d, Differentiable ℝ (fun x : X d => E x j))
    (t : ℝ) (z v : X d) (j : Fin d) :
    shiftedVelocityDeriv t (fun z' v' => ((E (z' + t • v') j : ℝ) : ℂ)) z v j = 0 := by
  have hΦ : Differentiable ℝ (fun x : X d => ((E x j : ℝ) : ℂ)) :=
    Complex.ofRealCLM.differentiable.comp (hE j)
  exact shiftedVelocityDeriv_pullback_eq_zero hΦ t z v j

/-- **Item 50 — `eq:P08-divfree`.**  The shifted divergence of the free-transport pullback of a
real `C¹` field vanishes: `∑_j (∂_{v_j} − t ∂_{z_j}) 𝓕_j = 𝒟ₜ·𝓕 = 0`.

This is the hypothesis `hdivfree` of `l2_skew_cancellation`, in the exact shape that theorem
wants, which is why the real-valued (rather than `ℂ`-valued) spelling is the one carried here.

Regime: every `d`, `t`, `(z, v)`; the only hypothesis is componentwise differentiability of `E`. -/
theorem shiftedDivergence_realTransport_eq_zero {E : X d → (Fin d → ℝ)}
    (hE : ∀ j : Fin d, Differentiable ℝ (fun x : X d => E x j))
    (t : ℝ) (z v : X d) :
    shiftedDivergence t (fun z' v' j => ((E (z' + t • v') j : ℝ) : ℂ)) z v = 0 := by
  have hΦ : ∀ j : Fin d,
      Differentiable ℝ (fun x : X d => (fun i : Fin d => ((E x i : ℝ) : ℂ)) j) := fun j =>
    Complex.ofRealCLM.differentiable.comp (hE j)
  exact shiftedDivergence_pullback_eq_zero hΦ t z v

/-- **Item 50 — `lem:P08-annih` at the packet's own field.**  The P08-facing re-export of
`FieldTrace.shiftedDivergence_pullback_eq_zero` at `Φ = E_ε(t,·)`, **carrying the `C¹` hypothesis
as an explicit named hypothesis**.

This is a specialization, not a proof: the mathematics is `shiftedDivergence_pullback_eq_zero`,
and the point of the restatement is that `hC1` is the *only* thing assumed about the field.  Note
that the repository also has `shiftedDiv_pullbackField_eq_zero`, which discharges `hC1` from decay
and `L²` hypotheses on `(W, a)`; this statement is the one that says what `lem:P08-annih` says,
namely that differentiability alone suffices.

Regime: every `ε`, `W`, `a`, `t`, `(z, v)`.  No decay hypothesis on `W`, no `L²` hypothesis on
`a`, and no `0 < ε`. -/
theorem shiftedDivergence_pullbackField_eq_zero' (ε : ℝ) (W : LatticeVec d → ℂ)
    (a : MixedCoeffField d d) (t : ℝ)
    (hC1 : ∀ j : Fin d, Differentiable ℝ (fun x : X d => field ε W a t x j))
    (z v : X d) :
    shiftedDivergence t (pullbackField ε W a t) z v = 0 :=
  shiftedDivergence_pullback_eq_zero hC1 t z v

/-! ## Realness passes to the shifted derivative

Three steps, each one line of complex analysis, between "`u` is real-valued" and "the skew
integrand `∑_j F_j (∂_{v_j} − t∂_{z_j}) u` is real-valued".  They are what makes item 57's
imaginary part vanish, and they are the reason the source's `\overline{Lu} = L\bar u` is legitimate.
-/

/-- The Fréchet derivative of a real-valued `ℂ`-valued function is real-valued.

Regime: any real normed space, any `g` differentiable everywhere and real-valued everywhere.
Everywhere-realness (rather than a.e.) is what is used, and item 57 obtains it from a.e.-realness
plus continuity. -/
theorem im_fderiv_eq_zero {g : X d → ℂ} (hg : Differentiable ℝ g)
    (hre : ∀ x : X d, (g x).im = 0) (x h : X d) :
    (fderiv ℝ g x h).im = 0 := by
  have h1 : HasFDerivAt (fun y : X d => (g y).im)
      (Complex.imCLM.comp (fderiv ℝ g x)) x :=
    Complex.imCLM.hasFDerivAt.comp x (hg x).hasFDerivAt
  have h2 : HasFDerivAt (fun y : X d => (g y).im) (0 : X d →L[ℝ] ℝ) x := by
    have hconst : (fun y : X d => (g y).im) = fun _ : X d => (0 : ℝ) := funext hre
    rw [hconst]
    exact hasFDerivAt_const _ _
  have h3 : Complex.imCLM.comp (fderiv ℝ g x) = 0 := h1.unique h2
  have h4 := congrArg (fun T : X d →L[ℝ] ℝ => T h) h3
  simpa using h4

/-- The shifted derivative of a real-valued function is real-valued: this is the source's
`\overline{Lu} = L\bar u` for the first-order operator `∂_{v_j} − t ∂_{z_j}`.

Regime: every `t`, `(z, v)`, `j`; `u` differentiable in each slot separately and real-valued
everywhere. -/
theorem im_shiftedVelocityDeriv_eq_zero {t : ℝ} {u : X d → X d → ℂ}
    (hv : ∀ z : X d, Differentiable ℝ (fun w : X d => u z w))
    (hz : ∀ v : X d, Differentiable ℝ (fun y : X d => u y v))
    (hre : ∀ z v : X d, (u z v).im = 0) (z v : X d) (j : Fin d) :
    (shiftedVelocityDeriv t u z v j).im = 0 := by
  have h1 : (fderiv ℝ (fun w : X d => u z w) v (Pi.single j (1 : ℝ))).im = 0 :=
    im_fderiv_eq_zero (hv z) (fun w => hre z w) v _
  have h2 : (fderiv ℝ (fun y : X d => u y v) z (Pi.single j (1 : ℝ))).im = 0 :=
    im_fderiv_eq_zero (hz v) (fun y => hre y v) z _
  rw [shiftedVelocityDeriv_def]
  simp [Complex.sub_im, Complex.mul_im, h1, h2]

/-- The skew integrand `∑_j F_j (∂_{v_j} − t∂_{z_j}) u` of a real-valued `u` against a real
coefficient field is real-valued.

Realness of `F` is carried by its **type** (`ℝ^d`-valued), which is how the repository's
`SkewCancellation` layer discharges the realness half of `rem:P08-tool-caution`(ii).

Regime: every `t`, every `F`, every differentiable real-valued `u`. -/
theorem im_skewIntegrand_eq_zero {t : ℝ} {F : X d → X d → (Fin d → ℝ)} {u : X d → X d → ℂ}
    (hv : ∀ z : X d, Differentiable ℝ (fun w : X d => u z w))
    (hz : ∀ v : X d, Differentiable ℝ (fun y : X d => u y v))
    (hre : ∀ z v : X d, (u z v).im = 0) (z v : X d) :
    (skewIntegrand t F u z v).im = 0 := by
  simp only [skewIntegrand, Complex.im_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  simp [Complex.mul_im, im_shiftedVelocityDeriv_eq_zero hv hz hre z v j]

/-! ## Items 56 and 57 — `lem:P08-drift` -/

/-- **Item 56 — `lem:P08-drift`(i).**  The top-order transport pairing is purely imaginary:
`Re ⟪u, 𝓕·𝒟ₜu⟫ = 0`.

This is `RegularizedVP.l2_skew_cancellation` at `S_ε = id`; the existing proof already handles
complex `u` against a real coefficient field `F`, and its conclusion is the source's
"`⟪u,𝓕·𝒟ₜu⟫ = −conj⟪u,𝓕·𝒟ₜu⟫`" in real-part form.  The four gated structures
(`ZPeriodicLift`, `VDecayFlux`, `ShiftedDivIBP`, `LiftL2Transport`) are the source's four proof
steps, carried as hypotheses exactly as the repository theorem carries them.

`hdivfree` is supplied by `shiftedDivergence_realTransport_eq_zero`, i.e. by `lem:P08-annih`.

The period `P` of the `z`-cover is a parameter, carried unchanged from `l2_skew_cancellation`:
`hper`, `hIBP` and `htransport` are all stated at the same `P`, so the caller picks one
normalization and stays in it.  `prop:P08-decomp` picks `P = 2π`, the period of
`Internal.TorusBox.boxToTorus`.

Regime: every `t` (no `t ≥ 0` needed — the source states `t ≥ 0`, which is not used), every
period `P`, every smooth real `F`, every smooth `u`, any descent map satisfying the transport
gate, and **every** complex inner-product space `H` as target (module docstring). -/
theorem drift_pairing_purely_imaginary {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {t : ℝ}
    {descendToHphys : (X d → X d → ℂ) → H}
    {u : X d → X d → ℂ} {F : X d → X d → (Fin d → ℝ)} (P : ℝ)
    (hu : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry u))
    (hF : ContDiff ℝ (⊤ : ℕ∞) (fun p : X d × X d => F p.1 p.2))
    (hper : ZPeriodicLift P u)
    (hdivfree : ∀ z v : X d,
      shiftedDivergence t (fun z' v' j => ((F z' v' j : ℝ) : ℂ)) z v = 0)
    (hdecay : VDecayFlux t F u)
    (hIBP : ShiftedDivIBP P t F u)
    (htransport : LiftL2Transport P descendToHphys u (skewIntegrand t F u)) :
    (inner ℂ (descendToHphys u) (descendToHphys (skewIntegrand t F u))).re = 0 :=
  l2_skew_cancellation (Seps := id) (f := descendToHphys u) P hu hper rfl hF
    (fun _ _ => rfl) hdivfree hdecay hIBP htransport

/-- **Item 57 — `lem:P08-drift`(ii), `eq:P08-drift`.**  If `u` is in addition real-valued, the
top-order transport pairing vanishes: `⟪u, 𝓕·𝒟ₜu⟫ = 0`.

**Cheaper than the source's route.**  The source proves (ii) directly from `u²` with a second
integration by parts.  Here the real part is item 56 and the imaginary part comes from realness:
with `u` real and `F` real, `conj(u)·(F·𝒟ₜu)` is real-valued, so the transported integral of its
imaginary part is `0`.  No second integration by parts.

The imaginary part is not reachable through `LiftL2Transport`, which transports only real parts.
It is obtained from a **second instance of the same gate** at the argument `i·(F·𝒟ₜu)`
(`htransportI`), plus `ℂ`-linearity of the descent map at that one point (`hdescendI`).  Both are
disclosed narrowings; see the module page.

Regime: every `t`, every period `P` for the `z`-cover (the same `P` in `hper`, `hIBP`,
`htransport` and `htransportI`), every smooth real `F`, every smooth `u` that is real-valued
almost everywhere (everywhere-realness follows, `u` being continuous and `volume` open-positive),
and **every** complex inner-product space `H` as target — which is how `prop:P08-decomp`
(blueprint item 70, `eq:P08-topgone`) uses it at `H = CylinderFourier.CylinderL2 d d` and
`P = 2π`. -/
theorem drift_pairing_eq_zero_of_real {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {t : ℝ}
    {descendToHphys : (X d → X d → ℂ) → H}
    {u : X d → X d → ℂ} {F : X d → X d → (Fin d → ℝ)} (P : ℝ)
    (hu : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry u))
    (hF : ContDiff ℝ (⊤ : ℕ∞) (fun p : X d × X d => F p.1 p.2))
    (hper : ZPeriodicLift P u)
    (hdivfree : ∀ z v : X d,
      shiftedDivergence t (fun z' v' j => ((F z' v' j : ℝ) : ℂ)) z v = 0)
    (hdecay : VDecayFlux t F u)
    (hIBP : ShiftedDivIBP P t F u)
    (htransport : LiftL2Transport P descendToHphys u (skewIntegrand t F u))
    (hureal : ∀ᵐ p ∂(volume : Measure (X d × X d)), (Function.uncurry u p).im = 0)
    (hdescendI : descendToHphys (fun z v => Complex.I * skewIntegrand t F u z v)
      = Complex.I • descendToHphys (skewIntegrand t F u))
    (htransportI : LiftL2Transport P descendToHphys u
      (fun z v => Complex.I * skewIntegrand t F u z v)) :
    inner ℂ (descendToHphys u) (descendToHphys (skewIntegrand t F u)) = 0 := by
  -- `u` is continuous and `volume` is open-positive, so a.e. realness is realness.
  have hureal' : ∀ z v : X d, (u z v).im = 0 := by
    have hcont : Continuous (fun p : X d × X d => (Function.uncurry u p).im) :=
      Complex.continuous_im.comp hu.continuous
    have hEq : (fun p : X d × X d => (Function.uncurry u p).im)
        = fun _ : X d × X d => (0 : ℝ) :=
      (hcont.ae_eq_iff_eq (volume : Measure (X d × X d)) continuous_const).mp hureal
    exact fun z v => congrFun hEq (z, v)
  have hud : Differentiable ℝ (Function.uncurry u) := hu.differentiable (by simp)
  have hvd : ∀ z : X d, Differentiable ℝ (fun w : X d => u z w) := fun z =>
    hud.comp ((differentiable_const z).prodMk differentiable_id)
  have hzd : ∀ v : X d, Differentiable ℝ (fun y : X d => u y v) := fun v =>
    hud.comp (differentiable_id.prodMk (differentiable_const v))
  have hskew : ∀ z v : X d, (skewIntegrand t F u z v).im = 0 := fun z v =>
    im_skewIntegrand_eq_zero hvd hzd hureal' z v
  have hre0 : (inner ℂ (descendToHphys u) (descendToHphys (skewIntegrand t F u))).re = 0 :=
    drift_pairing_purely_imaginary P hu hF hper hdivfree hdecay hIBP htransport
  have hIm : (inner ℂ (descendToHphys u) (descendToHphys (skewIntegrand t F u))).im = 0 := by
    have h1 : (inner ℂ (descendToHphys u)
          (descendToHphys (fun z v => Complex.I * skewIntegrand t F u z v))).re
        = ∫ p in fundamentalDomain d P,
            (conj (u p.1 p.2) * (Complex.I * skewIntegrand t F u p.1 p.2)).re := htransportI
    have h2 : ∀ p : X d × X d,
        (conj (u p.1 p.2) * (Complex.I * skewIntegrand t F u p.1 p.2)).re = 0 := fun p => by
      simp [Complex.mul_re, Complex.mul_im, hureal' p.1 p.2, hskew p.1 p.2]
    rw [hdescendI, inner_smul_right] at h1
    simp only [h2, integral_zero] at h1
    have h3 : -(inner ℂ (descendToHphys u)
        (descendToHphys (skewIntegrand t F u))).im = 0 := by
      simpa [Complex.mul_re] using h1
    linarith
  apply Complex.ext
  · simpa using hre0
  · simpa using hIm

end

end LandauDamping.Nonlinear
