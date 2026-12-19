import LandauDamping.Limit.CauchyRepair.Product
import LandauDamping.Limit.RegLicence.S3Fibre
import LandauDamping.Limit.RegularizerError.Combined

/-!
# The qualitative `RegClass` fibre data, from the Gevrey finiteness alone

`Limit.RegClassResidual` lists four *qualitative* moment fields — `hL2`, `hL2Top`, `hl1L2` and
`hint` — that carry no class constant.  This module proves all four **at any regularized profile
solution whose moments satisfy the top-range Gevrey finiteness**, which is exactly clause 4 of
`Limit.exists_regProfileSolution_uniformNumerical_of_classes`.  Nothing here is new analysis: each
one is a two-step composition of facts that were already landed, and the point of the module is
that the composition exists, so that these fields stop being hypotheses of
`Limit.exists_regClassFamily_uniform_of_classes`.

The four routes, each from `weightedCoeffSq Ψ_{σ+1,λ(t),s} (a_α(t)) ≠ ⊤` and the solution
structure's own `RegProfileSolution.hmeas`:

* **`hL2` and `hL2Top`** — `Limit.integrable_flatFibre_sq_of_gevrey_ne_top` at the bare Sobolev
  order `p_mid = q₀ + d + 1`, which is below `σ + 1` exactly when `Limit.pmidAdmissible` holds.
  The two class fields differ only in the moment range they are asked on, so one theorem at a
  generic degree `n` serves both.
* **`hl1L2`** — the same weight domination gives `weightedCoeffSq (sobolevWeight p_mid) ≠ ⊤`, and
  `Limit.l1L2Norm_ne_top_of_weightedCoeffSq_ne_top` converts it, spending `d/2 < p_mid` (which is
  far weaker than the `d < q₀` of `Limit.q0Admissible`).
* **`hint`** — `Limit.mixedCoeffL2_of_gevrey_ne_top` turns the Gevrey finiteness into
  `FieldTrace.MixedCoeffL2`, and `FieldTrace.integrable_thetaepsHeat_mul_fiber` pairs the fibre
  with the Gaussian by Cauchy–Schwarz.  This is the argument of `Limit.RegClass.hint_zero_at`,
  stated at a general moment index rather than only at `α = 0`.

## The moment range is the one the Gevrey finiteness covers, and no more

Every statement here is quantified over the multi-indices at which the Gevrey finiteness is
supplied.  For the constructed solution that range is `|α| ≤ ⌊m⌋ + 1`; outside it the construction
asserts nothing about `a_α`, and none of these four conclusions is available there.  This is the
whole of the surviving gap in `Limit.RegClassQual.hint`, whose binder runs over *all* `α` — see
that structure's docstring and register entry `MATH-P15D-regclass-globaldata`.

## Interval and regime

The forward half-line `Set.Ici (0 : ℝ)` for the two `L²` fields (that is the range on which the
solution theorem supplies the Gevrey finiteness); a single frozen time for the pointwise lemmas;
`Limit.pmidAdmissible P q₀` throughout, i.e. `d < q₀ < σ + 1` and `q₀ + d + 1 < σ + 1`; and
`0 < ε` for the heat convolution.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

open scoped ContDiff ENNReal

noncomputable section

variable {d : ℕ}

/-! ## The intermediate-order Sobolev finiteness, from the Gevrey one -/

/-- **`p_mid` finiteness costs nothing beyond the Gevrey finiteness**, under
`Limit.pmidAdmissible`.

Pointwise domination `Limit.sobolevWeight_le_sobolevGevreyWeight` at `p_mid ≤ σ + 1`, fed to
`weightedCoeffSq_mono_weight`.  This is the first conjunct of `Limit.hfin_of_hfinTop`, isolated so
that the `ℓ¹L²` route below can spend it without importing the class layer.

Interval and regime: a frozen time `t`; a frozen coefficient field; `pmidAdmissible P q₀`. -/
theorem weightedCoeffSq_pmid_ne_top_of_gevrey (P : LDParameters d) {q0 : ℝ}
    (hpm : pmidAdmissible P q0) (t : ℝ) (b : MixedCoeffField d d)
    (hfin : weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
      (mixedCoeffUncurry b) ≠ ⊤) :
    weightedCoeffSq (sobolevWeight (pmidOf q0 d)) (mixedCoeffUncurry b) ≠ ⊤ :=
  ne_top_of_le_ne_top hfin
    (weightedCoeffSq_mono_weight
      (fun k eta => sobolevWeight_le_sobolevGevreyWeight P t hpm.2.le k eta) _)

/-! ## `RegClass.hL2` and `RegClass.hL2Top` -/

/-- **The fibrewise weighted `L²` integrability at the intermediate order, from the Gevrey
finiteness alone.**

`Limit.integrable_flatFibre_sq_of_gevrey_ne_top` at `ρ = p_mid`, with fibre measurability sliced
from `RegProfileSolution.hmeas`.  The degree `n` is a parameter: at `n = ⌊m⌋` this is
`Limit.RegClassResidual.hL2` and at `n = ⌊m⌋ + 1` it is `hL2Top`, and the constructed solution
supplies the Gevrey hypothesis at `n = ⌊m⌋ + 1`.

Interval and regime: the forward half-line; the moment range `|α| ≤ n`; `pmidAdmissible P q₀`.

Faithfulness: exact (an implication between landed class fields; no source label). -/
theorem fibreL2_pmid_of_gevrey_fin (P : LDParameters d) {q0 eps : ℝ} {W : LatticeVec d → ℂ}
    (hpm : pmidAdmissible P q0) (S : RegProfileSolution P eps W) (n : ℕ)
    (hfinTop : ∀ t ∈ Set.Ici (0 : ℝ), ∀ alpha ∈ multiIndexLeDeg d n,
      weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
        (mixedCoeffUncurry (S.a t alpha)) ≠ ⊤) :
    ∀ t ∈ Set.Ici (0 : ℝ), ∀ k : LatticeVec d, ∀ alpha ∈ multiIndexLeDeg d n,
      Integrable (fun xi : EuclideanSpace ℝ (Fin d) =>
        (sobolevGevreyWeight (pmidOf q0 d) 0 0 k xi * ‖S.a t alpha k xi‖) ^ 2) := by
  intro t ht k alpha halpha
  exact integrable_flatFibre_sq_of_gevrey_ne_top P t hpm.2.le k (S.a t alpha)
    (aestronglyMeasurable_slice_of_coeffMeasure (S.hmeas t alpha) k)
    (hfinTop t ht alpha halpha)

/-! ## `RegClass.hl1L2` -/

/-- **The mixed `ℓ¹_k L²_η` finiteness of a profile moment, from the Gevrey finiteness alone.**

`Limit.weightedCoeffSq_pmid_ne_top_of_gevrey` followed by
`Limit.l1L2Norm_ne_top_of_weightedCoeffSq_ne_top`; the latter's threshold `d/2 < p_mid` is implied
by `d < q₀` with room to spare, since `p_mid = q₀ + d + 1`.

Interval and regime: a frozen time `t` and a frozen moment index; `pmidAdmissible P q₀`.

Faithfulness: exact (an implication between landed class fields; no source label). -/
theorem l1L2Norm_ne_top_of_gevrey_fin (P : LDParameters d) {q0 : ℝ}
    (hpm : pmidAdmissible P q0) (t : ℝ) (b : MixedCoeffField d d)
    (hfin : weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
      (mixedCoeffUncurry b) ≠ ⊤)
    (hb : ∀ k, AEStronglyMeasurable (b k) volume) :
    l1L2Norm b ≠ ⊤ := by
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hq0 : (d : ℝ) < q0 := hpm.1.1
  have hp : (d : ℝ) / 2 < pmidOf q0 d := by
    rw [pmidOf]; linarith
  exact l1L2Norm_ne_top_of_weightedCoeffSq_ne_top hp b
    (weightedCoeffSq_pmid_ne_top_of_gevrey P hpm t b hfin) hb

/-! ## `RegClass.hint`, at a general moment index -/

/-- **Every heat convolution against a Gevrey-finite profile moment exists.**

`Limit.mixedCoeffL2_of_gevrey_ne_top` turns the Gevrey finiteness into `FieldTrace.MixedCoeffL2`,
and `FieldTrace.integrable_thetaepsHeat_mul_fiber` pairs the `L²` fibre with the `L²` Gaussian.
This is exactly the route of `Limit.RegClass.hint_zero_at`, run at an arbitrary moment index
instead of at `α = 0` — which is all the regularizer ever needs, but *not* all that
`Limit.RegClass.hint`'s binder asks for.

Interval and regime: a frozen time `t` and a frozen moment index; every positive scale `ε`; no
condition on `q₀`.

Faithfulness: exact (an implication between landed class fields; no source label). -/
theorem integrable_thetaepsHeat_mul_moment_of_gevrey_fin (P : LDParameters d) {eps : ℝ}
    (heps : 0 < eps) {W : LatticeVec d → ℂ} (S : RegProfileSolution P eps W)
    (t : ℝ) (alpha : Fin d → ℕ)
    (hfin : weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
      (mixedCoeffUncurry (S.a t alpha)) ≠ ⊤)
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun xi : EuclideanSpace ℝ (Fin d) =>
      (thetaepsHeat eps (eta - xi) : ℂ) * S.a t alpha k xi) volume :=
  integrable_thetaepsHeat_mul_fiber heps (S.a t alpha)
    (fun k' => aestronglyMeasurable_slice_of_coeffMeasure (S.hmeas t alpha) k')
    (mixedCoeffL2_of_gevrey_ne_top P t (S.a t alpha) hfin) k eta

end

end Limit

end LandauDamping
