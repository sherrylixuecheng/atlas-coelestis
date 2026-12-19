import LandauDamping.Limit.Existence.SolutionOn

/-!
# P20 Layer E, part 2 — blueprint item 35's interchange, and the one input it still lacks

GATE **P20-B**'s discriminator, run as `DEC-P20-moment-construction` instructs ("the discriminator
is cheap and must be run first"). Item 35 asks for

    ∂_t ∂_η^α â_0(t, k, η) = ∂_η^α R_ε[f⁰](t, â_0(t))(k, η) ,

i.e. that `∂_η^α` passes the Duhamel time integral and that the differentiated right-hand side is
`i^{|α|}` times the equation's `α`-th moment form. The blueprint calls this "the single hardest item
in the packet outside Layer G, and the one that decides GATE P20-B".

## The chain, link by link — three of four close here

1. **The interchange itself: CLOSES.** `Limit.hasFDerivAt_intervalIntegral_of_uniform_deriv_bound`,
   below, thirty lines, off `hasFDerivAt_integral_of_dominated_loc_of_lip_interval` with the
   Lipschitz hypothesis supplied by the mean-value inequality on a convex set. It mentions no
   Landau-damping object at all: it needs only that the integrand is `η`-differentiable at every
   time of the interval with a derivative bounded **uniformly in the time and the frequency**. A
   constant dominator suffices because the interval is finite, which is exactly what the envelope
   class gives at each order.
2. **The shear fibre's smoothness is free: CLOSES.** `Limit.contDiff_shearDot_reg_fibre` derives the
   `hshearreg` hypothesis of the landed identification lemmas from the datum's own smoothness,
   because at the regularized field the shear is a finite sum of translates
   (`Limit.shearDot_reg_eq_finsetSum`). One hypothesis removed from the landed API.
3. **The identification: CLOSES, at EVERY `α` at once.**
   `Limit.iteratedCoordDerivX_regQuad_momentOf` composes the landed
   `Limit.iteratedCoordDerivX_regQuad` with `Limit.regQuadComm_of_reg_field` (Layer A's discharge of
   `GATE-E`) and `Limit.isVelocityMomentFamily_momentOf`, and its conclusion is general in `α` —
   there is no `α`-by-`α` work here and never was.
4. **The derivative passes to the Picard limit: CLOSES, given uniform convergence of the
   derivatives.** `Limit.hasFDerivAt_limit_of_uniform_deriv_convergence`, off Mathlib's
   `hasFDerivAt_of_tendstoUniformly`.

## ⚠ The missing input, stated exactly

Link 3 consumes `ContDiff ℝ ∞ (fun ζ : X d => â_0(t) m (xToEuclidean ζ))` — **all** orders at once,
because `CoordSobolev.iteratedCoordDerivX` is total and the landed identification is (rightly)
stated with `ContDiff ℝ ∞`. Link 1 consumes, at order `β`, a bound on `∂_η^β` of the integrand
uniform in `s` over the interval of integration. Link 4 consumes uniform convergence of
`∂_η^β â_0^{(n)}`.

`Limit.RegIterZero` carries **none** of these: its three fields are the zeroth-order envelope, time
Lipschitz continuity, and fibrewise *continuity*. Nothing in the equation supplies them either —
`eq:reg-profile` is transport-type in the velocity frequency and has **no `η`-smoothing**: the outer
`S_ε` multiplies by a smooth symbol, which does not regularize, and the only genuinely smoothing
operator in sight (`J_ε`, a heat convolution) acts on the *field*, which is evaluated at the single
point `η = t·k`. So the solution is exactly as smooth in `η` as its datum, no better, and the
regularity must be **propagated** rather than gained.

**Therefore blueprint item 35 is not one interchange but one class extension plus this file.** The
extension is a per-order envelope hierarchy on the iterate class — which is the cost the blueprint
attributed to branch (B-α) and that branch (B-β) was chosen to avoid. The saving does not exist;
what (B-β) does still buy is that `hvel` and `hmeas` are free
(`Limit.isVelocityMomentFamily_momentOf`, `Limit.aestronglyMeasurable_momentOf`) and that link 3 is
general, so the hierarchy is needed as *regularity input* and not as `α`-by-`α` proof effort. Paying
for it once yields `heqn` at **all** `α`, not one at a time.

Register entry `DEC-P20-moment-construction`.

## Interval and regime

Every `d`, every `0 < ε`, every `W`, every real base point `t0` and every real `t`. Links 1 and 4
mention no Landau-damping object and are promotion candidates
(`PROM-P20b-analysis-atoms`).

## Source

`IntakeTex/P00_regularized_profile_vp_gwp_pedantic.tex`, `eq:reg-profile` (`:112`) and
`lem:P00-Smap`; `IntakeTex/P10_density_volterra_reduction_pedantic.tex`, `eq:P10-D-duhamel`
(`:1695`), whose "the fixing of `η` is the whole point" is precisely link 1's content.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ContDiff Interval

noncomputable section

variable {d : ℕ}

/-! ## Link 1 — the interchange -/

/-- **Blueprint item 35's interchange, in the abstract.**

If the Duhamel integrand is differentiable in the velocity frequency at every time of the interval,
with a derivative bounded **uniformly in the time and the frequency**, then the integral is
differentiable in the velocity frequency and

    ∂_η ∫_{t0}^t G(s, η) ds = ∫_{t0}^t ∂_η G(s, η) ds .

`hasFDerivAt_integral_of_dominated_loc_of_lip_interval` at the constant dominator `B`, with the
Lipschitz hypothesis produced from the uniform derivative bound by the mean-value inequality on the
convex set `univ`. **A constant dominator is admissible because the time interval is finite**, and
that is the whole reason the envelope class is the right input: it bounds the derivative uniformly
in `(s, k, η)` rather than in an `L²` average.

⚠ **Base-time generalization (P20a Part A), disclosed.** The landed statement integrated from `0`;
it now integrates from an arbitrary base point `t0`, which is a pure substitution of `0` by `t0` in
six places — `hasFDerivAt_integral_of_dominated_loc_of_lip_interval` already takes `(a := t0)`.
Recovered at `t0 := 0`. This declaration carries no Landau-damping object and belongs in
`AnalysisBase`; it is on the `PROM-P20b-analysis-atoms` promotion batch.

Faithfulness: exact (an analysis fact; no Landau-damping object appears). -/
theorem hasFDerivAt_intervalIntegral_of_uniform_deriv_bound {t0 t B : ℝ}
    {G : ℝ → EuclideanSpace ℝ (Fin d) → ℂ}
    {G' : ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ)}
    (η₀ : EuclideanSpace ℝ (Fin d))
    (hmeas : ∀ η : EuclideanSpace ℝ (Fin d),
      AEStronglyMeasurable (fun s => G s η) (volume.restrict (Set.uIoc t0 t)))
    (hint : IntervalIntegrable (fun s => G s η₀) volume t0 t)
    (hmeas' : AEStronglyMeasurable (fun s => G' s η₀) (volume.restrict (Set.uIoc t0 t)))
    (hderiv : ∀ s ∈ Set.uIoc t0 t, ∀ η : EuclideanSpace ℝ (Fin d),
      HasFDerivAt (G s) (G' s η) η)
    (hbound : ∀ s ∈ Set.uIoc t0 t, ∀ η : EuclideanSpace ℝ (Fin d), ‖G' s η‖ ≤ B) :
    HasFDerivAt (fun η => ∫ s in t0..t, G s η) (∫ s in t0..t, G' s η₀) η₀ := by
  have hmset : MeasurableSet (Set.uIoc t0 t) := measurableSet_uIoc
  have hlip : ∀ᵐ s ∂(volume.restrict (Set.uIoc t0 t)),
      LipschitzOnWith (Real.nnabs B) (fun η => G s η) Set.univ := by
    filter_upwards [ae_restrict_mem hmset] with s hs
    refine (convex_univ (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d)))
      |>.lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
      (f := fun η => G s η) (f' := fun η => G' s η) ?_ ?_
    · intro η _
      exact (hderiv s hs η).hasFDerivWithinAt
    · intro η _
      rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_nnabs]
      exact le_trans (hbound s hs η) (le_abs_self B)
  have hdiff : ∀ᵐ s ∂(volume.restrict (Set.uIoc t0 t)),
      HasFDerivAt (fun η => G s η) (G' s η₀) η₀ := by
    filter_upwards [ae_restrict_mem hmset] with s hs
    exact hderiv s hs η₀
  have hmain := hasFDerivAt_integral_of_dominated_loc_of_lip_interval
    (F := fun η s => G s η) (F' := fun s => G' s η₀) (bound := fun _ : ℝ => B)
    (s := Set.univ) (x₀ := η₀) (a := t0) (b := t)
    Filter.univ_mem (Filter.Eventually.of_forall hmeas) hint hmeas' hlip
    intervalIntegrable_const hdiff
  exact hmain.2

/-! ## Link 2 — the shear fibre's smoothness is implied by the datum's -/

/-- **`hshearreg` is not an extra hypothesis at the regularized field.**

The landed `Limit.iteratedCoordDerivX_regQuad` and `Limit.isVelocityMomentFamily_regQuadMoment`
carry smoothness of the *sheared* fibre alongside smoothness of the datum. At the regularized field
the shear is a finite sum of constant multiples of translates of the datum's fibre
(`Limit.shearDot_reg_eq_finsetSum`), so the second hypothesis follows from the first.

Faithfulness: exact (helper). -/
theorem contDiff_shearDot_reg_fibre {ε : ℝ} (hε : 0 < ε) (W : LatticeVec d → ℂ) (t : ℝ)
    (c : MixedCoeffField d d)
    (hcreg : ∀ m : LatticeVec d, ContDiff ℝ ∞ (fun ζ : X d => c m (xToEuclidean ζ)))
    (m : LatticeVec d) :
    ContDiff ℝ ∞ (fun ζ : X d =>
      shearDot t (fieldCoeff ε W c t) (dtMul t (Seps ε c)) m (xToEuclidean ζ)) := by
  classical
  have hu : ∀ (j : Fin d) (n : LatticeVec d),
      ContDiff ℝ ∞ (fun ζ : X d => dtMul t (Seps ε c) j n (xToEuclidean ζ)) :=
    fun j n => contDiff_dtMul_fiber t (Seps ε c) j n (contDiff_Seps_fiber ε c n (hcreg n))
  have heq : (fun ζ : X d =>
        shearDot t (fieldCoeff ε W c t) (dtMul t (Seps ε c)) m (xToEuclidean ζ))
      = fun ζ : X d => ∑ l ∈ regModes (d := d) hε, ∑ j : Fin d,
          fieldCoeff ε W c t l j
            * dtMul t (Seps ε c) j (m - l) (xToEuclidean ζ - t • latticeToEuclidean l) := by
    funext ζ
    exact shearDot_reg_eq_finsetSum hε W c t (dtMul t (Seps ε c)) m (xToEuclidean ζ)
  rw [heq]
  refine ContDiff.sum fun l _ => ContDiff.sum fun j _ => ?_
  exact (contDiff_const (c := fieldCoeff ε W c t l j)).mul
    (contDiff_shift_fibre (hu j (m - l)) (t • latticeToEuclidean l))

/-! ## Link 3 — the identification, at every multi-index, given `C^∞` fibres -/

/-- **Item 35's identification half, for a moment family generated by a single field.**

    ∂_η^α ( S_ε(𝓕_ε[c]·𝒟ₜ S_ε c) )(k, ·) = i^{|α|} · regQuadMoment ε W t (momentOf c) α (k, ·) ,

at **every** multi-index. `Limit.iteratedCoordDerivX_regQuad` with all three of its side conditions
discharged: `hb` by `Limit.isVelocityMomentFamily_momentOf` (free), `hshearreg` by link 2, and
`hcomm` — `GATE-E`'s term-by-term differentiation license — by Layer A's
`Limit.regQuadComm_of_reg_field`, which holds at every `ε > 0` because `Π_ε` has finite mode
support.

⚠ **The one hypothesis that remains is `hcreg`, and it is `ContDiff ℝ ∞` — all orders at once.**
That is the discriminator's answer: the identification is general in `α` and costs nothing extra per
index, but it cannot be applied at `|α| = 1` with only one derivative in hand. See the module
docstring.

Faithfulness: exact, conditional on the smoothness hypothesis, which is standing data in this
development (it is the `S3RegX` bundle's content) and is genuinely needed because
`CoordSobolev.iteratedCoordDerivX` is total. -/
theorem iteratedCoordDerivX_regQuad_momentOf {ε : ℝ} (hε : 0 < ε) (W : LatticeVec d → ℂ)
    (t r : ℝ) (c : ℝ → MixedCoeffField d d)
    (hcreg : ∀ m : LatticeVec d, ContDiff ℝ ∞ (fun ζ : X d => c r m (xToEuclidean ζ)))
    (α : Fin d → ℕ) (k : LatticeVec d) :
    CoordSobolev.iteratedCoordDerivX α
        (fun ζ : X d => regQuad ε W t (c r) k (xToEuclidean ζ))
      = fun ζ : X d => Complex.I ^ (∑ i, α i)
          * regQuadMoment ε W t (momentOf c r) α k (xToEuclidean ζ) := by
  have hzero : momentOf c r 0 = c r := momentOf_zero c r
  have hbreg : ∀ m : LatticeVec d,
      ContDiff ℝ ∞ (fun ζ : X d => momentOf c r 0 m (xToEuclidean ζ)) := by
    intro m
    rw [hzero]
    exact hcreg m
  have hshearreg : ∀ m : LatticeVec d, ContDiff ℝ ∞ (fun ζ : X d =>
      shearDot t (fieldCoeff ε W (momentOf c r 0) t)
        (dtMul t (Seps ε (momentOf c r 0))) m (xToEuclidean ζ)) := by
    intro m
    rw [hzero]
    exact contDiff_shearDot_reg_fibre hε W t (c r) hcreg m
  have hcomm := regQuadComm_of_reg_field hε W t (momentOf c r) hbreg
  have hmain := iteratedCoordDerivX_regQuad ε W t (isVelocityMomentFamily_momentOf c r)
    hbreg hshearreg hcomm α k
  rw [hzero] at hmain
  exact hmain

/-! ## Link 4 — the derivative passes to the Picard limit -/

/-- **A uniform limit of differentiable functions whose derivatives converge uniformly is
differentiable, with the limiting derivative.**

`hasFDerivAt_of_tendstoUniformly`, with the uniform convergence supplied by a null sequence of
bounds — the shape the geometric telescope of `Limit/Existence/Local.lean` produces at order zero
and would produce at each higher order.

**This is the link that the current iterate class cannot feed:** `Limit.RegIterZero` controls
`a^{(n)}` uniformly but says nothing about `∂_η a^{(n)}`.

Faithfulness: exact (an analysis fact; no Landau-damping object appears). -/
theorem hasFDerivAt_limit_of_uniform_deriv_convergence
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℂ} {g : EuclideanSpace ℝ (Fin d) → ℂ}
    {f' : ℕ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ)}
    {g' : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ)}
    {D : ℕ → ℝ} (hD : Filter.Tendsto D Filter.atTop (nhds 0))
    (hb' : ∀ (n : ℕ) (η : EuclideanSpace ℝ (Fin d)), dist (g' η) (f' n η) ≤ D n)
    (hderiv : ∀ (n : ℕ) (η : EuclideanSpace ℝ (Fin d)), HasFDerivAt (f n) (f' n η) η)
    (hlim : ∀ η : EuclideanSpace ℝ (Fin d),
      Filter.Tendsto (fun n => f n η) Filter.atTop (nhds (g η)))
    (η : EuclideanSpace ℝ (Fin d)) : HasFDerivAt g (g' η) η := by
  have huni : TendstoUniformly f' g' Filter.atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro δ hδ
    filter_upwards [hD.eventually (gt_mem_nhds hδ)] with n hn x
    exact lt_of_le_of_lt (hb' n x) hn
  exact hasFDerivAt_of_tendstoUniformly huni hderiv hlim η

end

end Limit

end LandauDamping
