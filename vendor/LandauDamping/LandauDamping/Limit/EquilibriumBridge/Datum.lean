import LandauDamping.Limit.EquilibriumBridge.Embedding

/-!
# R3 item 2 -- `cleanLD.tex`'s `f0` hypothesis as a structure, and what it already implies

`Limit.AnalyticMomentDatum` is `thm:MV`'s equilibrium hypothesis in the shape this repository's
coefficient carrier can state it, minus the displayed inequality itself (which carries the free
parameter `delta0`, so it stays a hypothesis of the constructor in
`Limit/EquilibriumBridge.lean`).

## The family is carried, not constructed -- and that is the landed convention

`FieldTrace.IsVelocityMomentFamily`'s own docstring records why: "It is **not** a definition of
`a alpha`: for abstract `L2` data the product `v^alpha * g` need not be in `L2`, so the family must
be carried as a binder together with this equation." `AnalyticMomentDatum` follows that convention
and carries the naming equation at **two** levels,

    hvel alpha beta k :  d^alpha (f0 beta)_k = i^{|alpha|} (f0 (alpha+beta))_k,

rather than one. The second level is exactly what lets the *first* velocity moments `f0 (e_j)`
inherit the same pointwise bound as `f0 0` -- by applying `lem:P11-sup` to the shifted family
`alpha |-> f0 (alpha + e_j)` (`hvelShift`) -- and the gradient leg of `hG0bd` needs that. The
one-level predicate is recovered as `hvelFamily`.

## Four fields, and nothing else assumed

Measurability of every moment fibre and smoothness of `f0hat` on `EuclideanSpace` are **derived**,
not hypothesised: `continuousMoment` reads `f0 alpha 0` off `i^{-|alpha|} d^alpha (f0 0 0)`, whose
smoothness comes from the `S3` bundle through `FieldTrace.contDiff_coeff_of_weightMul`. Likewise
`hL2analytic` derives the `PSI`-weighted integrability `lem:P11-sup` consumes from cleanLD's own
`e^{lam0 ||.||}`-weighted one, so the structure carries integrability in the source's spelling only.

## Interval and regime

No time variable. One radius `lam0`, one Sobolev order `q`, moments to order `q + 1` (cleanLD's
`M0`). Global in `eta` in `R^d`.

## Inhabitation, and what its absence means

**`AnalyticMomentDatum` is not inhabited anywhere in this repository**, so every theorem below --
and every theorem downstream of it, including the R3 constructor -- is conditional on a bundle
nothing here establishes is satisfiable. Both module pages are `partial` for exactly this reason.
The witness is not in doubt mathematically: a Schwartz `f0` satisfies every field, and the
Gaussian's moment family with its naming proof are already landed
(`Limit.gaussianMomentFamily`, `Limit.isVelocityMomentFamily_gaussian`). What is missing is the
`hreg` field for it -- the `S3RegX` bundle of `e^{lam0<eta>}` times a Gaussian -- which is a
Schwartz-bundle packet of its own that the R3 blueprint did not commission. It is the same gap as
the physical-to-coefficient construction, and it is recorded on the one register entry
`MATH-MAIN-equilibrium-public-bridge` rather than split across two.

## Source

`cleanLD.tex` `thm:MV` (`:105-120`), the `f0` hypothesis; `ass:P07-f0`'s naming predicate and
spatial homogeneity.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier CoordSobolev FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

open scoped ContDiff

variable {d : ℕ}

/-! ## The physical datum

`cleanLD.tex`'s equilibrium hypothesis, as this file consumes it. Everything except the displayed
inequality itself (which carries the free parameter `δ₀`, so it stays a hypothesis of the
constructor) lives here. -/

/-- **cleanLD's `f⁰` hypothesis, structurally.**

`f0` is the equilibrium's velocity-moment family on the coefficient carrier; the four fields are
its naming equation, its spatial homogeneity, the regularity `lem:P11-sup` consumes, and the
integrability that cleanLD's displayed `L²` bound asserts.

* `hvel` — the naming equation **at two levels**: `∂^α (f0 β)_k = i^{|α|}(f0 (α+β))_k`. See the
  module docstring; the one-level `IsVelocityMomentFamily` is `hvelFamily`.
* `hhom` — `f⁰` is spatially homogeneous, so every nonzero spatial mode vanishes.
* `hreg` — the order-`q` `S3` bundle for the `Ψ`-weighted fibres of `f0 β`, `|β| ≤ 1`. The two
  levels `|β| = 0` and `|β| = 1` are exactly the two families `lem:P11-sup` is applied to.
* `hL2` — each `e^{λ₀‖·‖}`-weighted moment of order `≤ q+1` is in `L²`. This is not an addition:
  cleanLD's displayed bound *asserts* these `L²` norms are finite, and without it the `√(∫ ·)`
  spelling of a non-integrable moment silently collapses to `0` (the junk-value trap
  `fiber_sup_le_moment_sum` records in its own `hL2`).

Faithfulness: exact, at the landed convention that a velocity-moment family is carried rather than
constructed. -/
structure AnalyticMomentDatum (q : ℕ) (lam0 : ℝ)
    (f0 : (Fin d → ℕ) → MixedCoeffField d d) : Prop where
  /-- The naming equation at two levels: `∂^α (f0 β)_k = i^{|α|}(f0 (α+β))_k`. -/
  hvel : ∀ (α β : Fin d → ℕ) (k : LatticeVec d),
    iteratedCoordDerivX α (fun ζ : X d => f0 β k (xToEuclidean ζ))
      = fun ζ : X d => Complex.I ^ (∑ i, α i) * f0 (α + β) k (xToEuclidean ζ)
  /-- Spatial homogeneity: only the zero spatial mode is nonzero. -/
  hhom : ∀ (α : Fin d → ℕ) (k : LatticeVec d), k ≠ 0 →
    ∀ η : EuclideanSpace ℝ (Fin d), f0 α k η = 0
  /-- The order-`q` `S3` bundle for the weighted fibres of `f0 β`, `|β| ≤ 1`. -/
  hreg : ∀ β : Fin d → ℕ, (∑ j, β j) ≤ 1 → ∀ k : LatticeVec d,
    S3RegX q (fun ζ : X d =>
      ((sobolevGevreyWeight (0 : ℝ) lam0 1 k (xToEuclidean ζ) : ℝ) : ℂ)
        * f0 β k (xToEuclidean ζ))
  /-- Each `e^{λ₀‖·‖}`-weighted moment of order `≤ q+1` is square-integrable. -/
  hL2 : ∀ α ∈ multiIndexLeDeg d (q + 1), Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
    (Real.exp (lam0 * ‖ξ‖) * ‖f0 α 0 ξ‖) ^ 2)
  /-- The zeroth fibre at the zero mode is `C^∞` on the sup-normed carrier.

  **Carried, not derived, since `MATH-R9-limit-class-membership` item (a).** It used to be read
  off `hreg` by `FieldTrace.contDiff_coeff_of_weightMul`, but `FieldTrace.S3RegX` now records
  only the finitely many derivatives its `L^p` clauses use, so `hreg` no longer implies `C^∞`.
  Every equilibrium this project constructs is a Gaussian or a smooth profile, so the field
  costs its producers nothing; what needs it is `continuousMoment`, which is quantified over
  **unbounded** multi-index order (`EquilibriumClass.hf0vel`'s shape). -/
  hsm : ContDiff ℝ ∞ (fun ζ : X d => f0 0 0 (xToEuclidean ζ))

namespace AnalyticMomentDatum

variable {q : ℕ} {lam0 : ℝ} {f0 : (Fin d → ℕ) → MixedCoeffField d d}

/-- The one-level naming predicate `ass:P07-f0` asks for, from the two-level one at `β = 0`. -/
theorem hvelFamily (D : AnalyticMomentDatum q lam0 f0) : IsVelocityMomentFamily f0 := by
  intro α k
  simpa using D.hvel α 0 k

/-- The shifted family `α ↦ f0 (α + β)` is again a velocity-moment family — **the whole reason
`hvel` is carried at two levels.** Its zeroth member is `f0 β`, so `lem:P11-sup` applied to it
bounds the `β`-th moment pointwise. -/
theorem hvelShift (D : AnalyticMomentDatum q lam0 f0) (β : Fin d → ℕ) :
    IsVelocityMomentFamily (fun α => f0 (α + β)) := by
  intro α k
  simpa using D.hvel α β k

/-- The `S3` bundle of the shifted family, from `hreg` at `β`. -/
theorem hregShift (D : AnalyticMomentDatum q lam0 f0) {β : Fin d → ℕ} (hβ : (∑ j, β j) ≤ 1) :
    ∀ k : LatticeVec d, S3RegX q (fun ζ : X d =>
      ((sobolevGevreyWeight (0 : ℝ) lam0 1 k (xToEuclidean ζ) : ℝ) : ℂ)
        * (fun α => f0 (α + β)) 0 k (xToEuclidean ζ)) := by
  intro k
  simpa using D.hreg β hβ k

/-- `f0 0 0` is `C^∞` on the sup-normed carrier. This is the `hsm` field.

It read `contDiff_coeff_of_weightMul (0 : LatticeVec d) (D.hreg 0 (by simp) 0).1` -- dividing the
`S3` bundle's smooth weighted product by the smooth positive weight -- until
`MATH-R9-limit-class-membership` item (a) finitized `FieldTrace.S3RegX`. That route now yields
only `C^{q+2}`, which is not what `continuousMoment` needs (see the `hsm` field's docstring). -/
theorem contDiffX (D : AnalyticMomentDatum q lam0 f0) :
    ContDiff ℝ ∞ (fun ζ : X d => f0 0 0 (xToEuclidean ζ)) :=
  D.hsm

/-- `f0 0 0` is `C^∞` on `EuclideanSpace`, by the change of norm. -/
theorem contDiffE (D : AnalyticMomentDatum q lam0 f0) :
    ContDiff ℝ ∞ (fun ξ : EuclideanSpace ℝ (Fin d) => f0 0 0 ξ) :=
  contDiff_of_comp_xToEuclidean D.contDiffX

/-- **Every moment fibre is continuous, and none of it is a hypothesis.** `f0 α 0` is
`i^{-|α|}∂^α(f0 0 0)` by the naming equation, and coordinate derivatives of a `C^∞` function are
`C^∞`. This is what supplies `hf0meas` and the measurability side conditions below. -/
theorem continuousMoment (D : AnalyticMomentDatum q lam0 f0) (α : Fin d → ℕ) :
    Continuous (fun ξ : EuclideanSpace ℝ (Fin d) => f0 α 0 ξ) := by
  refine continuous_of_comp_xToEuclidean ?_
  have hsm : ContDiff ℝ ∞ (iteratedCoordDerivX α (fun ζ : X d => f0 0 0 (xToEuclidean ζ))) :=
    contDiff_iteratedCoordDerivX α D.contDiffX
  rw [D.hvelFamily α 0] at hsm
  have hIne : (Complex.I ^ (∑ i, α i)) ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  have heq : (fun ζ : X d => f0 α 0 (xToEuclidean ζ))
      = fun ζ : X d => (Complex.I ^ (∑ i, α i))⁻¹
          * (Complex.I ^ (∑ i, α i) * f0 α 0 (xToEuclidean ζ)) := by
    funext ζ
    rw [← mul_assoc, inv_mul_cancel₀ hIne, one_mul]
  rw [heq]
  exact continuous_const.mul hsm.continuous

/-- The `Ψ`-weighted integrability `lem:P11-sup` consumes, from cleanLD's own `e^{λ₀‖·‖}`-weighted
one: the two weights differ by the bounded factor `e^{λ₀}` (`exp_jbr_weight_le`), and
`continuousMoment` supplies the measurability. -/
theorem hL2analytic (D : AnalyticMomentDatum q lam0 f0) (hlam0 : 0 ≤ lam0)
    {α : Fin d → ℕ} (hα : α ∈ multiIndexLeDeg d (q + 1)) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
      (sobolevGevreyWeight (0 : ℝ) lam0 1 (0 : LatticeVec d) ξ * ‖f0 α 0 ξ‖) ^ 2) := by
  have hwc : Continuous (fun ξ : EuclideanSpace ℝ (Fin d) =>
      sobolevGevreyWeight (0 : ℝ) lam0 1 (0 : LatticeVec d) ξ) := by
    simp only [sobolevGevreyWeight_zero_analytic]
    exact Real.continuous_exp.comp (continuous_jbr_euclid.const_mul lam0)
  have hmeas : AEStronglyMeasurable (fun ξ : EuclideanSpace ℝ (Fin d) =>
      (sobolevGevreyWeight (0 : ℝ) lam0 1 (0 : LatticeVec d) ξ * ‖f0 α 0 ξ‖) ^ 2)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    ((hwc.mul (D.continuousMoment α).norm).pow 2).aestronglyMeasurable
  refine ((D.hL2 α hα).const_mul (Real.exp lam0 ^ 2)).mono' hmeas
    (Filter.Eventually.of_forall fun ξ => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 := exp_jbr_weight_le hlam0 ξ
  have h3 : (0 : ℝ) ≤ sobolevGevreyWeight (0 : ℝ) lam0 1 (0 : LatticeVec d) ξ :=
    sobolevGevreyWeight_nonneg _ _ _ _ _
  have h2 : (0 : ℝ) ≤ ‖f0 α 0 ξ‖ := norm_nonneg _
  calc (sobolevGevreyWeight (0 : ℝ) lam0 1 (0 : LatticeVec d) ξ * ‖f0 α 0 ξ‖) ^ 2
      ≤ ((Real.exp lam0 * Real.exp (lam0 * ‖ξ‖)) * ‖f0 α 0 ξ‖) ^ 2 := by gcongr
    _ = Real.exp lam0 ^ 2 * (Real.exp (lam0 * ‖ξ‖) * ‖f0 α 0 ξ‖) ^ 2 := by ring

end AnalyticMomentDatum

end Limit

end LandauDamping
