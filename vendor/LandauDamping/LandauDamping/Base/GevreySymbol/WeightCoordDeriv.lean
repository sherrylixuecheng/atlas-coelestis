import Mathlib
import LandauDamping.Base.GevreySymbol.WeightDeriv
import LandauDamping.Base.CoordSobolev.WordDeriv
import LandauDamping.Base.FieldTrace.FiberSobolev.SupEmbedding

/-!
# `lem:P11-symbol-deriv`, coordinate side — item 10's multi-index corollary

Item 10 (`CylinderFourier.norm_iteratedFDeriv_sobolevGevreyWeight_le`) bounds the **iterated
Fréchet** derivative of the Gevrey–Sobolev weight by the weight. The Sobolev norms this repository
actually uses — `CoordSobolev.etaSobolevNormSq`, `FieldTrace.S3RegX` — are built from the
**coordinate multi-index** derivative `iteratedCoordDerivX` on the sup-normed carrier
`Geometry.X d`. This file is the one-line-per-step bridge:

    ‖∂^β_coord (Ψ ∘ xToEuclidean)(ζ)‖ ≤ symbolDerivConst (∑ β) μ p r · Ψ(k, xToEuclidean ζ).

The P11 blueprint listed this as part of item 10 (as
`abs_iteratedCoordDerivE_sobolevGevreyWeight_le`) and it was not built with the Fréchet half;
`MATH-P11-symbolderiv` records that item 11a is precisely what needs it.

## Why it is a bridge and not a second induction

`CoordSobolev.norm_iteratedCoordDerivX_le_norm_iteratedFDeriv` (built for this) gives the
**forward** domination `‖∂^β_coord‖ ≤ ‖iteratedFDeriv (∑ β)‖`, via
`exists_word_of_multiplicities` and the fact that the coordinate basis vectors are unit. So item 10
transfers by composition, with no re-derivation coordinate-side. **Only this direction exists** —
the reverse bound is a supremum over all unit
vectors rather than over basis words and is false without a dimensional constant — so estimates are
carried on `iteratedFDeriv` and pushed *down*, never pulled up. That is the direction items 9 and 10
are stated in, deliberately.

## Regime

`p ≤ 1`, every mode `k` (including `k = 0`), every real `r` of either sign, **every real `μ` of
either sign**, every multi-index `β`, every point. The hypotheses are exactly item 10's — no more,
and in particular no `0 < p` and no `0 ≤ r`, both of which item 10 was measured not to need.

**Regime widened by P14 item 18 (`rem:P14-sign`).** This paragraph previously opened "`0 ≤ μ`,
`p ≤ 1`, …" and both lemmas below carried `hmu : 0 ≤ mu`; `psiSup` now carries `|μ|`, so `μ < 0` is
admitted at the same constant. `Base/GevreySymbol/MuInverse.lean` is the consumer.
-/

open CylinderFourier
open CoordSobolev
open Geometry
open scoped ContDiff

namespace CylinderFourier

variable {d : ℕ}

/-- The two re-normings agree: `FieldTrace.xToEuclidean` (`WithLp.toLp 2`) and
`CoordSobolev.toEuclid d`'s coercion are the same map `X d → EuclideanSpace ℝ (Fin d)`.

Both files needed a name for the identity-on-coordinates re-norming and each introduced its own;
this records that they are interchangeable rather than leaving a formalizer to wonder. -/
theorem xToEuclidean_eq_toEuclid (z : X d) :
    (FieldTrace.xToEuclidean z : EuclideanSpace ℝ (Fin d)) = CoordSobolev.toEuclid d z := rfl

/-- The Gevrey–Sobolev weight is smooth in the velocity frequency. -/
theorem contDiff_sobolevGevreyWeight (mu p r : ℝ) (k : Fin d → ℤ) :
    ContDiff ℝ ⊤ (fun ξ : EuclideanSpace ℝ (Fin d) => sobolevGevreyWeight r mu p k ξ) := by
  have hfun : (fun ξ : EuclideanSpace ℝ (Fin d) => sobolevGevreyWeight r mu p k ξ)
      = fun ξ => mixedBracket k ξ ^ r * Real.exp (mu * mixedBracket k ξ ^ p) := by
    funext ξ
    rw [sobolevGevreyWeight]
  rw [hfun]
  exact (contDiff_mixedBracket_rpow k r).mul
    (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_mixedBracket_rpow k p)))

/-- **`lem:P11-symbol-deriv`, coordinate side** — the multi-index corollary of item 10 that
`lem:P11-sup` (item 11a) consumes:

`‖∂^β_coord (Ψ ∘ xToEuclidean)(ζ)‖ ≤ symbolDerivConst (∑ β) μ p r · Ψ(k, xToEuclidean ζ)`,
with `Ψ = Ψ_{μ,p,r}`.

Composition of `CoordSobolev.norm_iteratedCoordDerivX_le_norm_iteratedFDeriv` with item 10; the
order at which item 10 is invoked is the multi-index's **total** order `∑ j, β j`, which is what the
word realization fixes.

**`hmu : 0 ≤ mu` dropped by P14 item 18 (`rem:P14-sign`).** The landed statement opened
`{mu p r : ℝ} (hmu : 0 ≤ mu) (hp1 : p ≤ 1)`; it only forwarded `hmu` to item 10, which no longer
asks for it. -/
theorem norm_iteratedCoordDerivX_sobolevGevreyWeight_le {mu p r : ℝ} (hp1 : p ≤ 1)
    (k : Fin d → ℤ) (β : Fin d → ℕ) (ζ : X d) :
    ‖iteratedCoordDerivX β
        (fun z : X d => sobolevGevreyWeight r mu p k (FieldTrace.xToEuclidean z)) ζ‖
      ≤ symbolDerivConst (∑ j, β j) mu p r
          * sobolevGevreyWeight r mu p k (FieldTrace.xToEuclidean ζ) := by
  have hFc : ContDiff ℝ ∞ (fun ξ : EuclideanSpace ℝ (Fin d) => sobolevGevreyWeight r mu p k ξ) :=
    (contDiff_sobolevGevreyWeight mu p r k).of_le le_top
  have hbridge := CoordSobolev.norm_iteratedCoordDerivX_le_norm_iteratedFDeriv
    (fun ξ : EuclideanSpace ℝ (Fin d) => sobolevGevreyWeight r mu p k ξ) hFc β ζ
  have hitem10 := norm_iteratedFDeriv_sobolevGevreyWeight_le (n := d) (mu := mu) (p := p)
    (r := r) hp1 k (∑ j, β j) (CoordSobolev.toEuclid d ζ)
  exact le_trans hbridge hitem10

/-- **The `ℂ`-valued form, which is the one `lem:P11-sup` (item 11a) actually needs**: item 11a's
Leibniz step multiplies the weight by a `ℂ`-valued coefficient field, so the weight factor must
appear as `(Ψ : ℂ)`.

`ℝ →ₗᵢ[ℝ] ℂ` is a **linear isometry** (`Complex.ofRealLI`), so
`LinearIsometry.norm_iteratedFDeriv_comp_left` says the coercion does not change the norm of any
iterated Fréchet derivative. Composing with the word bridge, the `ℂ` case therefore costs nothing
beyond the real one — **no coordinate-side induction commuting `Complex.ofReal` past
`iteratedCoordDerivX` is needed**, which is the shape this step was expected to take.

**`hmu : 0 ≤ mu` dropped by P14 item 18 (`rem:P14-sign`).** The landed statement opened
`{mu p r : ℝ} (hmu : 0 ≤ mu) (hp1 : p ≤ 1)`; it only forwarded `hmu` to item 10, which no longer
asks for it. `LandauDamping.norm_iteratedCoordDerivX_muInv_le` (`cor:P14-mu-deriv`) is the lemma
that needs the negative-`μ` instance. -/
theorem norm_iteratedCoordDerivX_sobolevGevreyWeight_complex_le {mu p r : ℝ}
    (hp1 : p ≤ 1) (k : Fin d → ℤ) (β : Fin d → ℕ) (ζ : X d) :
    ‖iteratedCoordDerivX β
        (fun z : X d =>
          ((sobolevGevreyWeight r mu p k (FieldTrace.xToEuclidean z) : ℝ) : ℂ)) ζ‖
      ≤ symbolDerivConst (∑ j, β j) mu p r
          * sobolevGevreyWeight r mu p k (FieldTrace.xToEuclidean ζ) := by
  have hΨc : ContDiff ℝ ∞ (fun ξ : EuclideanSpace ℝ (Fin d) => sobolevGevreyWeight r mu p k ξ) :=
    (contDiff_sobolevGevreyWeight mu p r k).of_le le_top
  have hFc : ContDiff ℝ ∞
      (fun ξ : EuclideanSpace ℝ (Fin d) => ((sobolevGevreyWeight r mu p k ξ : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hΨc
  have hbridge := CoordSobolev.norm_iteratedCoordDerivX_le_norm_iteratedFDeriv
    (fun ξ : EuclideanSpace ℝ (Fin d) => ((sobolevGevreyWeight r mu p k ξ : ℝ) : ℂ)) hFc β ζ
  have hiso : ‖iteratedFDeriv ℝ (∑ j, β j)
        (fun ξ : EuclideanSpace ℝ (Fin d) => ((sobolevGevreyWeight r mu p k ξ : ℝ) : ℂ))
        (CoordSobolev.toEuclid d ζ)‖
      = ‖iteratedFDeriv ℝ (∑ j, β j)
        (fun ξ : EuclideanSpace ℝ (Fin d) => sobolevGevreyWeight r mu p k ξ)
        (CoordSobolev.toEuclid d ζ)‖ :=
    Complex.ofRealLI.norm_iteratedFDeriv_comp_left hΨc.contDiffAt (by exact_mod_cast le_top)
  have hitem10 := norm_iteratedFDeriv_sobolevGevreyWeight_le (n := d) (mu := mu) (p := p)
    (r := r) hp1 k (∑ j, β j) (CoordSobolev.toEuclid d ζ)
  refine le_trans hbridge ?_
  rw [hiso]
  exact hitem10

end CylinderFourier
