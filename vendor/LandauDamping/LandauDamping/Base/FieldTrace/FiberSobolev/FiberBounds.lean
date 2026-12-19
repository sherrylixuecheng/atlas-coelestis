import Mathlib
import LandauDamping.Base.FieldTrace.FiberSobolev.ConvSmoothness
import LandauDamping.Base.FieldTrace.FiberSobolev.HeatConv
import LandauDamping.Base.FieldTrace.FiberSobolev.YoungConvolution

/-!
# Per-derivative `L²` bounds and the fibre regularity bundle -- P00A `M008.e`/`M008.f`

Where the four preceding milestones are cashed in. `M008.e` bounds **every** derivative of the
fibre,

    ‖∂^α J_ε a k‖_{L²}  ≤  ‖∂^α ϑ̂_ε‖_{L¹} · e^{-ε²(1+|k|²)} · ‖a k‖_{L²}     (`S2`),

and `M008.f` packages the result as `S3RegX`, the exact hypothesis the sup-embedding consumes.

**This module closes debt `D-2`.** `densityTrace_wellDefined` is the fibre continuity that makes
`densityTrace`'s pointwise evaluation "an honest pointwise value, not a distributional trace" --
the packet's own phrase, and its first substantive claim about the object. Since Stage 4,
`densityTrace` has been a definition without that justification.

## How the four milestones combine

The `S2` bound is a two-line calculation once the pieces are in place, and that is the point of
the preceding work:

* `M008.d` says the derivative falls on the kernel;
* one **negation-invariant change of variables** (`integral_sub_left_eq_self`, legitimate because
  `volume` on `X n` is negation-invariant) turns `∫ (∂^α ϑ̂_ε)(η−ξ)·S ξ` into the analyst form
  `∫ (∂^α ϑ̂_ε) ξ · S (η−ξ)`, i.e. `(∂^α ϑ̂_ε) ∗ S` with the *kernel derivative* as the `L¹`
  factor;
* `M008.b` says that `L¹` factor is integrable, with norm `thetaDerivL1 ε α`;
* `M008.c`'s Young inequality turns `L¹ ∗ L² → L²`;
* `M008.a`'s `S1` bound supplies the `e^{-ε²(1+|k|²)}` Gaussian factor.

**The Gaussian lattice factor survives every step**, which is the whole reason the chain was built
this way: it is what will beat the `-i k` prefactor's polynomial growth when the field series is
summed in `M010`.

## The pullback vocabulary

Slices 4-5 established that the derivative work happens on the sup-normed `X n` while `Jeps` and
`Seps` are defined on `EuclideanSpace`. `JepsX` and `SepsX` name the two pullbacks once, so the
`M008.e` statements read as they do in the source instead of carrying `xToEuclidean` inline.

The three `SepsX` facts below (`Integrable`, `MemLp`, and equality of `eLpNorm`) are pure
transfers along the measure-preserving re-norming -- no new analysis. Recording them as lemmas
rather than inlining them is what keeps the milestone proofs readable.

## `D-2` closes on `E`, not on `X n`, and that is stronger

The source states its continuity deliverable on `X n`, because that is where its fibre lives.
Here the natural statement is on `EuclideanSpace`, **which is where `densityTrace` actually
evaluates** (`densityTrace ε a t k = Jeps ε a k (t • latticeToEuclidean k)`, with the argument in
`E`). Continuity transfers because the re-norming is a *homeomorphism*, not merely
measure-preserving -- so this is the same fact stated where it is usable.

## Provenance

Migrated from `PDE/HarmonicAnalysis/FieldTrace/FiberSobolev.lean` lines 2637-2828 (milestones
`M008.e`, `M008.f`) at TestProject tag `phase4-reference` (`d806e17`). Statements verbatim modulo
the pullback vocabulary, `latticeFreqSq k` becoming `latticeNorm k ^ 2`, and
`densityTrace_wellDefined` moving to `E`.
-/

open MeasureTheory
open CylinderFourier
open PeriodicBox
open Geometry
open CoordSobolev
open scoped BigOperators ENNReal NNReal ContDiff

namespace FieldTrace

variable {d n : ℕ} {ε : ℝ}

/-! ## The pullback vocabulary and its three transfer facts -/

/-- The regularized fibre, pulled back to `X n` where the derivative calculus lives. -/
noncomputable def JepsX (ε : ℝ) (a : MixedCoeffField d n) (k : LatticeVec d) : X n → ℂ :=
  fun η => Jeps ε a k (xToEuclidean η)

/-- The `S_ε` fibre, pulled back to `X n`. -/
noncomputable def SepsX (ε : ℝ) (a : MixedCoeffField d n) (k : LatticeVec d) : X n → ℂ :=
  fun ξ => Seps ε a k (xToEuclidean ξ)

private theorem hemb_xToEuclidean :
    MeasurableEmbedding (xToEuclidean (n := n)) :=
  (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding

/-- Transfer of `M008.a`'s `Seps_integrable` along the re-norming. -/
theorem integrable_SepsX (hε : 0 < ε) (a : MixedCoeffField d n)
    (hmeas : ∀ k : LatticeVec d, AEStronglyMeasurable (a k) volume) (ha : MixedCoeffL2 a)
    (k : LatticeVec d) :
    Integrable (SepsX ε a k) volume := by
  change Integrable ((Seps ε a k) ∘ xToEuclidean) volume
  rw [(xToEuclidean_measurePreserving n).integrable_comp_emb hemb_xToEuclidean]
  exact Seps_integrable hε a hmeas ha k

/-- Transfer of `M008.a`'s `Seps_memLp`. -/
theorem memLp_SepsX (ε : ℝ) (a : MixedCoeffField d n)
    (hmeas : ∀ k : LatticeVec d, AEStronglyMeasurable (a k) volume) (ha : MixedCoeffL2 a)
    (k : LatticeVec d) :
    MemLp (SepsX ε a k) 2 volume := by
  change MemLp ((Seps ε a k) ∘ xToEuclidean) 2 volume
  exact (Seps_memLp ε a hmeas ha k).comp_measurePreserving
    (xToEuclidean_measurePreserving n)

/-- The `L²` norm is unchanged by the pullback -- **the fact that lets `M008.a`'s `S1` bound be
used verbatim on the `X n` side**, with no constant. -/
theorem eLpNorm_SepsX_eq (ε : ℝ) (a : MixedCoeffField d n)
    (hmeas : ∀ k : LatticeVec d, AEStronglyMeasurable (a k) volume) (ha : MixedCoeffL2 a)
    (k : LatticeVec d) :
    eLpNorm (SepsX ε a k) 2 volume = eLpNorm (Seps ε a k) 2 volume :=
  eLpNorm_comp_measurePreserving (Seps_memLp ε a hmeas ha k).aestronglyMeasurable
    (xToEuclidean_measurePreserving n)

/-! ## `M008.e`/`M008.f` -- the per-derivative bounds and the `S3Reg` bundle,
**retired by the P11 slice-3 repair (blueprint item 25', decision 2 as revised)**

Five declarations stood here until P11 slice 3:

* `iteratedCoordDerivX_JepsX_eq_youngConv` -- the Young-form rewrite of the derivative;
* `integrable_iteratedCoordDerivX_JepsX` -- `dd^a J_e in L1`;
* `memLp_iteratedCoordDerivX_JepsX` -- `dd^a J_e in L2`;
* `eLpNorm_iteratedCoordDerivX_JepsX_le` -- the `S2` bound;
* `regularized_fiber_S3RegX` -- the `S3RegX q` bundle the sup-embedding consumes.

**Two of them are FALSE for the repaired `Jeps`, and three are unprovable-and-consumerless.**

*False, by counterexample, not by proof gap.* `integrable_iteratedCoordDerivX_JepsX` and
`regularized_fiber_S3RegX` (whose middle conjunct is that `Integrable`) got their `L1` conclusion
from `L1 * L1 -> L1` with `integrable_SepsX` as the second factor. The repaired fibre convolves
against the bare `a k`, and for `d >= 1` and `a k >= 0` in `L2 \ L1` Tonelli gives
`int (Theta_e * a k) = (int Theta_e)(int a k) = infinity`, the first factor being `1`. So the
`alpha = 0` case already fails.

*True but unreachable, and unconsumed.* The other three are still true statements -- the Gaussian
derivatives are `L2`, so differentiation under the integral against an `L2` datum is legitimate --
but their proofs ran through `contDiff_convKernel`/`iteratedCoordDerivX_convKernel`, whose
hypothesis is `Integrable S`. Reproving them needs a Gaussian-domination kernel class and a
parallel `L2`-data convolution calculus (~400-600 lines of general analysis). Measured at the
slice-3 gate: their **only** consumers were each other, `Wq2Aggregate.etaSobolevNorm_Jeps_le` and
`DensityTraceBound.regularized_fiber_Wq2_bound`, all of which are retired with them, because
`densityTrace_bound` is now proved directly from `HeatConv.norm_Jeps_le` by Cauchy-Schwarz.

This is the **disclosed revision** of the blueprint's F-Break count: not "delete 2, restate 2,
re-prove 2, keep-and-reprove 2" but **delete 4 (+3 dependents), restate 0, re-prove 2,
keep-and-reprove 2**. `Seps_integrable`, `integrable_SepsX`, `memLp_SepsX`, `eLpNorm_SepsX_eq` and
the whole `SymbolBound.lean` `Seps` API are untouched -- `Seps` is kept. So are
`sobolev_sup_embedding`, `CqCore`, `norm_le_L1_fourier`, `S3RegX` and all of `SupEmbedding.lean`,
which serve a different factor entirely.

## `D-2` after the repair

`densityTrace_wellDefined` survives and is **re-proved**: continuity of an `L2` convolution, from
`HeatConv.continuous_convHeat`. It is continuity only -- the repaired fibre is still `C^infinity`
in truth, but that is no longer proved here, for the reason above.
-/

/-- **`lem:P00A-continuous-fibers`, and the closure of debt `D-2`.** The fibre
`η ↦ Ĵ_ε h_k(η)` is continuous.

This is what makes `densityTrace`'s pointwise evaluation **an honest pointwise value rather than a
distributional trace** -- the packet's own phrase, and its first substantive claim about the
object. Since Stage 4, `densityTrace` has been a definition with no analytic justification; this
supplies it.

**Stated on `EuclideanSpace`, where `densityTrace` actually evaluates**
(`densityTrace ε a t k = Jeps ε a k (t • latticeToEuclidean k)`), which after the P11 repair is
also where the proof lives: the fibre is now a plain `L²` convolution on `EuclideanSpace` and the
pullback to `X n` plays no role.

**Re-proved in P11 slice 3.** The old route was `contDiff_Jeps`, i.e. `C^∞` from
`contDiff_convKernel`; that needs `Integrable (a k)`, which the repair destroys. The new route is
`HeatConv.continuous_convHeat` -- dominated convergence with a locally uniform Gaussian
dominator -- and it yields continuity only. -/
theorem densityTrace_wellDefined (hε : 0 < ε) (a : MixedCoeffField d n)
    (hmeas : ∀ k : LatticeVec d, AEStronglyMeasurable (a k) volume) (ha : MixedCoeffL2 a)
    (k : LatticeVec d) :
    Continuous (Jeps ε a k) := by
  have hconv : Continuous (fun η : EuclideanSpace ℝ (Fin n) =>
      ∫ ξ : EuclideanSpace ℝ (Fin n), (thetaepsHeat ε (η - ξ) : ℂ) * a k ξ) :=
    continuous_convHeat hε a hmeas ha k
  have : Continuous (fun η : EuclideanSpace ℝ (Fin n) => (Pieps ε k : ℂ)
      * ∫ ξ : EuclideanSpace ℝ (Fin n), (thetaepsHeat ε (η - ξ) : ℂ) * a k ξ) :=
    continuous_const.mul hconv
  exact this

/-- The regularized density trace is a genuine pointwise value of a continuous fibre. The form
`D-2` is consumed in: it names `densityTrace` explicitly, so a reader does not have to reassemble
the composition. -/
theorem continuous_densityTrace_fiber (hε : 0 < ε) (a : MixedCoeffField d d)
    (hmeas : ∀ k : LatticeVec d, AEStronglyMeasurable (a k) volume) (ha : MixedCoeffL2 a)
    (k : LatticeVec d) :
    Continuous (fun t : ℝ => densityTrace ε a t k) := by
  refine (densityTrace_wellDefined hε a hmeas ha k).comp ?_
  exact continuous_id.smul continuous_const

end FieldTrace
