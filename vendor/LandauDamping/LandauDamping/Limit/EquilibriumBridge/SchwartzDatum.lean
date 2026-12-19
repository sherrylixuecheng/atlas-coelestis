import LandauDamping.Limit.EquilibriumBridge
import LandauDamping.Limit.EquilibriumBridge.MomentProfile

/-!
# `thm:MV`'s equilibrium hypothesis over a **Schwartz-class** physical `f⁰`

`Limit.equilibriumClass_of_analyticMomentDatum` (`Limit/EquilibriumBridge.lean`) quantifies over a
*coefficient family* carrying its naming equation, not over a physical equilibrium; that gap is the
whole residual of `_formalization/deferrals.yaml#MATH-MAIN-equilibrium-public-bridge`, and closing
it is what the human author's locked semantic decision 10 (`f⁰` is Schwartz-class, not merely
`C^∞`) unblocks. This file closes it:

    Limit.analyticMomentFamilyOfSchwartz f0 α k := 1_{k=0}·(−i)^{|α|}·∂_η^α (𝓕 f⁰)

is **built** from a Schwartz `f⁰ : 𝓢(ℝ^d_v, ℂ)` by Fourier transform, its naming equation is
**proved** (`Limit.isVelocityMomentFamily_schwartz`), and
`Limit.equilibriumClass_of_schwartz` is `thm:MV`'s equilibrium conclusion at that family.

## Where the Schwartz hypothesis is actually spent, and where it is not

Exactly one place: **`hreg`'s `C^∞` conjunct**, through "the Fourier transform of a Schwartz
function is Schwartz" (`SchwartzMap.fourierTransformCLM`). `AnalyticMomentDatum.hvel` and
`.continuousMoment` are quantified over *unbounded* multi-index order — `EquilibriumClass.hf0vel`'s
own pre-existing convention, `ass:P07-f0` — so arbitrarily many `η`-derivatives of `f̂⁰` must exist
and be continuous, which a merely-`C^∞`, non-decaying `f⁰` does not supply (such an `f⁰` need not
even be integrable, so `𝓕 f⁰` need not be defined). Nothing else uses it: the naming equation is
pure calculus and the two `L²` fields are cleanLD's own displayed hypothesis.

## The one radius margin, and why it is not avoidable

The datum is delivered at any `0 ≤ λ` **strictly** below the radius `λ₀` at which cleanLD's
displayed `L²` bound is assumed. The margin is spent once, in `hreg`'s `L¹` leg, and
`EquilibriumBridge/MomentProfile.lean`'s docstring carries the counterexample showing it is
necessary rather than an artefact of the proof: a Schwartz `f⁰` may have
`e^{λ₀‖η‖}∂^α f̂⁰ ∈ L²` at every order while `e^{λ₀⟨η⟩}f̂⁰ ∉ L¹`. cleanLD's own
`λ₀ > λ₁ > λ₂ > 0` (`cleanLD.tex:116`) supplies the margin, so no downstream hypothesis is
strengthened: `hlam1 : P.lam1 < λ` is still cleanLD's own ordering, one rung further in.

## Interval and regime

No time variable, no `ε`. Every dimension `d`, every Sobolev order `q` with `d < 2q` (cleanLD's
`M₀ > d/2 + 1` at `M₀ = q+1`), every pair `0 < λ < λ₀`, every mode.

## Source

`cleanLD.tex` `thm:MV` (`:105-120`), the `f⁰` hypothesis, read with locked semantic decision 10 of
`_formalization/main_theorem_repairs_handoff.md`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier CoordSobolev FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

open scoped ContDiff FourierTransform

variable {d : ℕ}

/-! ## The profile of a Schwartz equilibrium -/

/-- **`f̂⁰` on the chart**: the Fourier transform of the physical Schwartz equilibrium, pulled back
to the sup-normed carrier `X d` on which this repository's coordinate derivatives live. -/
noncomputable def schwartzProfile (f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) : X d → ℂ :=
  fun ζ => (𝓕 f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) (xToEuclidean ζ)

theorem schwartzProfile_apply (f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) (ζ : X d) :
    schwartzProfile f0 ζ = 𝓕 (f0 : EuclideanSpace ℝ (Fin d) → ℂ) (xToEuclidean ζ) := rfl

/-- **The Fourier transform of a Schwartz function is Schwartz**, hence `C^∞` — the single place
the Schwartz hypothesis is spent. -/
theorem contDiff_schwartzProfile (f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) :
    ContDiff ℝ ∞ (schwartzProfile f0) :=
  ((𝓕 f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ).smooth ⊤).comp (piLpCLE d).symm.contDiff

/-! ## The velocity-moment family of a Schwartz equilibrium -/

/-- **The velocity-moment family built from a Schwartz physical equilibrium.**

`f0 α k := 1_{k=0}·(−i)^{|α|}·∂_η^α(𝓕 f⁰)`. Against Mathlib's normalisation
`𝓕 g(η) = ∫ e^{−2πi⟨v,η⟩}g(v)dv` this is `(−2π)^{|α|}·𝓕(v^α f⁰)`, cleanLD's `α`-th velocity
moment up to the `(2π)^{|α|}` recorded on `Limit.equilibriumClass_of_analyticMomentDatum`. -/
noncomputable def analyticMomentFamilyOfSchwartz
    (f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) : (Fin d → ℕ) → MixedCoeffField d d :=
  momentFamilyOfProfile (schwartzProfile f0)

/-- **The naming equation, proved rather than assumed** — `ass:P07-f0` for the constructed family.
This is the sentence `MATH-MAIN-equilibrium-public-bridge`'s trigger asks for. -/
theorem isVelocityMomentFamily_schwartz (f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) :
    IsVelocityMomentFamily (analyticMomentFamilyOfSchwartz f0) := by
  intro α k
  simpa only [analyticMomentFamilyOfSchwartz, add_zero] using
    iteratedCoordDerivX_momentFamilyOfProfile (contDiff_schwartzProfile f0) α 0 k

/-- The zeroth moment at the zero mode **is** `f̂⁰` — the family is not a re-indexing of some other
function. -/
theorem analyticMomentFamilyOfSchwartz_zero_zero
    (f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) (η : EuclideanSpace ℝ (Fin d)) :
    analyticMomentFamilyOfSchwartz f0 0 0 η = 𝓕 (f0 : EuclideanSpace ℝ (Fin d) → ℂ) η := by
  have hz : iteratedCoordDerivX (0 : Fin d → ℕ) (schwartzProfile f0) = schwartzProfile f0 :=
    iteratedCoordDerivX_zero _
  rw [analyticMomentFamilyOfSchwartz, momentFamilyOfProfile_apply, zeroModeIndicator_zero, hz,
    schwartzProfile_apply, xToEuclidean_euclideanToX]
  simp

/-! ## The datum -/

/-- **`Limit.AnalyticMomentDatum` at a Schwartz-class physical equilibrium.**

All four fields of cleanLD's `f⁰` hypothesis bundle, from a Schwartz `f⁰` and cleanLD's own
displayed `L²` finiteness at a radius `λ₀` strictly above the delivered radius `λ`. -/
theorem analyticMomentDatum_of_schwartz (q : ℕ) {lam lam0 : ℝ} (hlam : 0 ≤ lam)
    (hlt : lam < lam0) (f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ)
    (hfin : AnalyticProfileL2 (q + 1) lam0 (schwartzProfile f0)) :
    AnalyticMomentDatum q lam (analyticMomentFamilyOfSchwartz f0) :=
  analyticMomentDatum_of_profile q hlam hlt (contDiff_schwartzProfile f0) hfin

/-! ## Monotonicity of cleanLD's displayed sum in the radius -/

/-- cleanLD's displayed moment sum is monotone in the radius, **given** the integrability at the
larger radius: this is what lets the hypothesis be stated at cleanLD's own `λ₀` while the datum is
built at `λ < λ₀`. Without the integrability the `√(∫ ·)` spelling would compare junk values, the
trap `AnalyticMomentDatum.hL2` records. -/
theorem physicalMomentSum_mono_lam (M : ℕ) {lam lam0 : ℝ} (hle : lam ≤ lam0)
    {a : (Fin d → ℕ) → MixedCoeffField d d}
    (hint : ∀ α ∈ multiIndexLeDeg d M, Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
      (Real.exp (lam0 * ‖ξ‖) * ‖a α 0 ξ‖) ^ 2)) :
    physicalMomentSum M lam a ≤ physicalMomentSum M lam0 a := by
  refine Finset.sum_le_sum fun α hα => Real.sqrt_le_sqrt ?_
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ξ => by positivity)
    (hint α hα) (Filter.Eventually.of_forall fun ξ => ?_)
  have h1 : Real.exp (lam * ‖ξ‖) ≤ Real.exp (lam0 * ‖ξ‖) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hle (norm_nonneg _))
  have h2 : (0 : ℝ) ≤ ‖a α 0 ξ‖ := norm_nonneg _
  have h3 : (Real.exp (lam * ‖ξ‖) * ‖a α 0 ξ‖) ^ 2
      ≤ (Real.exp (lam0 * ‖ξ‖) * ‖a α 0 ξ‖) ^ 2 := by gcongr
  exact h3

/-! ## The deliverable -/

/-- **`thm:MV`'s equilibrium conclusion, over a Schwartz-class physical `f⁰`.**

The retyped form of `Limit.equilibriumClass_of_analyticMomentDatum`: the quantifier is now over a
Schwartz `f⁰ : 𝓢(ℝ^d_v, ℂ)`, with the coefficient family **constructed** from it by Fourier
transform rather than carried as a binder. Every hypothesis is cleanLD's own —

* `hq : d < 2q` is `M₀ > d/2 + 1` at `M₀ = q + 1`;
* `hlam1 : P.lam1 < λ` and `hlt : λ < λ₀` are cleanLD's `λ₀ > λ₁ > λ₂ > 0`, with the delivered
  radius one rung inside `λ₀` (module docstring: the margin is spent in `hreg`'s `L¹` leg and is
  necessary);
* `hfin` is the assertion, implicit in cleanLD's display, that the weighted `L²` moments of order
  `≤ q+1` are finite;
* `hmom` is cleanLD's displayed bound and `hdelta0` item 5's threshold.

Faithfulness: `partial` against `thm:MV`, in exactly two respects — the radius margin `λ < λ₀`
(necessary; see the module docstring) and the `(2π)^{|α|}` normalisation, which is no longer merely
recorded but proved, as `Limit.analyticMomentFamilyOfSchwartz_eq_fourier_moment`
(`EquilibriumBridge/SchwartzMoments.lean`). The carried-family divergence of
`Limit.equilibriumClass_of_analyticMomentDatum` is gone: the quantifier here is the source's own. -/
noncomputable def equilibriumClass_of_schwartz {q : ℕ} (hq : d < 2 * q)
    (P : LDParameters d) (W : LatticeVec d → ℂ) (C_W : ℝ)
    {lam lam0 delta0 : ℝ} (hlam : 0 < lam) (hlt : lam < lam0) (hlam1 : P.lam1 < lam)
    (f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ)
    (hfin : AnalyticProfileL2 (q + 1) lam0 (schwartzProfile f0))
    (hmom : physicalMomentSum (q + 1) lam (analyticMomentFamilyOfSchwartz f0) ≤ delta0)
    (hdelta0 : delta0 ≤ bridgeDelta0 d q lam C_W) :
    EquilibriumClass P W C_W (analyticMomentFamilyOfSchwartz f0) :=
  equilibriumClass_of_analyticMomentDatum hq P W C_W hlam hlam1
    (analyticMomentDatum_of_schwartz q hlam.le hlt f0 hfin) hmom hdelta0

/-! ## Smoothness and measurability of the constructed family's fibres -/

/-- **Every fibre of the Schwartz equilibrium family is `C^∞` on the chart.**

`analyticMomentFamilyOfSchwartz f0 β k` is, on the chart, a constant times
`iteratedCoordDerivX β (𝓕 f⁰)` (`Limit.momentFamilyOfProfile_comp_xToEuclidean`), and `𝓕 f⁰` is
smooth because the Fourier transform of a Schwartz function is Schwartz
(`Limit.contDiff_schwartzProfile`). The mode cutoff is a real scalar, so no case split on `k` is
needed.

Faithfulness: exact (helper; no source label). -/
theorem contDiff_analyticMomentFamilyOfSchwartz
    (f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) (beta : Fin d → ℕ) (k : LatticeVec d) :
    ContDiff ℝ ∞ fun zeta : X d =>
      analyticMomentFamilyOfSchwartz f0 beta k (xToEuclidean zeta) := by
  have hrw : (fun zeta : X d => analyticMomentFamilyOfSchwartz f0 beta k (xToEuclidean zeta))
      = fun zeta : X d => momentFamilyOfProfile (schwartzProfile f0) beta k (xToEuclidean zeta) :=
    rfl
  rw [hrw, momentFamilyOfProfile_comp_xToEuclidean]
  exact contDiff_const.mul (contDiff_iteratedCoordDerivX beta (contDiff_schwartzProfile f0))

/-- **Every fibre of the Schwartz equilibrium family is measurable on the velocity frequency.**

This is the input `hf0meas` that `Limit.exists_uniform_fieldCoeff_bound_of_classes` and
`Limit.ptwise_density_and_field_bound_of_classes` ask of the equilibrium, at **every** order. The
older route through `Limit.MomentData.hf0contAll` reads the *datum's* admissibility bundle, which
is not available where the field constants are now chosen (they are bound before the datum); this
route reads only `f⁰`.

Faithfulness: exact (helper; no source label). -/
theorem measurable_analyticMomentFamilyOfSchwartz
    (f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) (beta : Fin d → ℕ) (k : LatticeVec d) :
    Measurable fun xi : EuclideanSpace ℝ (Fin d) =>
      analyticMomentFamilyOfSchwartz f0 beta k xi := by
  have hcomp : Continuous fun xi : EuclideanSpace ℝ (Fin d) =>
      analyticMomentFamilyOfSchwartz f0 beta k (xToEuclidean (euclideanToX xi)) :=
    (contDiff_analyticMomentFamilyOfSchwartz f0 beta k).continuous.comp (piLpCLE d).continuous
  have hfun : (fun xi : EuclideanSpace ℝ (Fin d) =>
        analyticMomentFamilyOfSchwartz f0 beta k (xToEuclidean (euclideanToX xi)))
      = fun xi : EuclideanSpace ℝ (Fin d) => analyticMomentFamilyOfSchwartz f0 beta k xi := by
    funext xi
    rw [xToEuclidean_euclideanToX]
  rw [hfun] at hcomp
  exact hcomp.measurable

/-- **The same, with cleanLD's displayed bound read at cleanLD's own radius `λ₀`.**

`equilibriumClass_of_schwartz` imposes the moment bound at the *delivered* radius `λ`, which is the
weaker hypothesis; this variant imposes it at `λ₀`, exactly where `thm:MV` writes it, and passes
through `physicalMomentSum_mono_lam`. Every hypothesis is then at the source's own radius except
the delivered one. -/
noncomputable def equilibriumClass_of_schwartz_of_bound_at_lam0 {q : ℕ} (hq : d < 2 * q)
    (P : LDParameters d) (W : LatticeVec d → ℂ) (C_W : ℝ)
    {lam lam0 delta0 : ℝ} (hlam : 0 < lam) (hlt : lam < lam0) (hlam1 : P.lam1 < lam)
    (f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ)
    (hfin : AnalyticProfileL2 (q + 1) lam0 (schwartzProfile f0))
    (hmom : physicalMomentSum (q + 1) lam0 (analyticMomentFamilyOfSchwartz f0) ≤ delta0)
    (hdelta0 : delta0 ≤ bridgeDelta0 d q lam C_W) :
    EquilibriumClass P W C_W (analyticMomentFamilyOfSchwartz f0) :=
  equilibriumClass_of_schwartz hq P W C_W hlam hlt hlam1 f0 hfin
    (le_trans (physicalMomentSum_mono_lam (q + 1) hlt.le fun α hα =>
      integrable_analyticWeight_sq_momentFamilyOfProfile le_rfl (contDiff_schwartzProfile f0)
        (hfin α (mem_multiIndexLeDeg.mp hα))) hmom) hdelta0

end Limit

end LandauDamping
