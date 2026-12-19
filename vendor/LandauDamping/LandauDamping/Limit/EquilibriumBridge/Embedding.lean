import LandauDamping.Limit.Admissible
import LandauDamping.Base.GevreySymbol.MomentSup
import LandauDamping.Base.CoordSobolev.FrechetFromCoord

/-!
# R3 item 1 -- the exponential-weight sup embedding, located rather than built

The blueprint (`_formalization/r3_equilibrium_bridge.blueprint.md`) flags "an `L2`-summed,
finite-order, single-rate analytic bound implies a pointwise exponential bound" as R3's one
genuinely novel estimate, and asks whether an exponential-weight sibling of
`FieldTrace.sobolev_sup_embedding` already exists. **It does, and this module is its
specialization.**

`FieldTrace.fiber_sup_le_moment_sum` (`lem:P11-sup`, `Base/GevreySymbol/MomentSup.lean`) is stated
at the *general* Sobolev-Gevrey weight `PSI_{r,mu,p}(k,eta) = <k,eta>^r e^{mu<k,eta>^p}`, and at

    r = 0,   mu = lam,   p = 1,   k = 0

that weight **is** `e^{lam<eta>}` -- the exponent-`1` analytic weight `e^{lam|grad_v|}` on the
Fourier side, smoothed. `norm_zeroMode_le_analyticMomentSum` is `lem:P11-sup` at those four values,
divided by the weight at the single point `eta`. Nothing new is built here.

## The radius delivered is `lam` itself

The blueprint's radius-mismatch note 1 expects a pointwise bound extracted from an order-`M0` `L2`
bound to close only at some `lam' < lam`. **No radius is spent.** `lem:P11-sup`'s weight sits on
*both* sides of the estimate -- it bounds `PSI(eta)*||a_0(eta)||` by `PSI`-weighted `L2` moment
norms -- so dividing by `PSI(eta) = e^{lam<eta>}` returns the full rate. What buys the embedding is
the **order**: `d < 2q`, the Sobolev threshold, at moments of order `<= q + 1`. And that is what
`cleanLD.tex` already assumes: its `M0 > d/2 + 1` (`:117`) *is* `d < 2(M0 - 1)`, so cleanLD's `M0`
is `q + 1` with no strengthening at all.

## `<eta>` versus `|eta|`, and where the one factor `e^{lam}` comes from

The weight discrepancy `<eta> = sqrt(1+||eta||^2)` versus `|eta| = ||eta||` is **not** a rate loss,
in either direction:

* `||eta|| <= <eta>` (`LandauDamping.norm_le_jbr`), so `e^{-lam<eta>} <= e^{-lam||eta||}` and the
  *conclusion* holds at the full rate `lam` in cleanLD's own spelling
  (`exp_neg_jbr_le_exp_neg_norm`);
* `<xi> <= 1 + ||xi||` (`jbr_le_one_add_norm`), so cleanLD's `e^{lam|xi|}`-weighted hypothesis
  dominates the smoothed one after one factor `e^{lam}` (`exp_jbr_weight_le`, then
  `sqrt_integral_analyticWeight_le` at the level of one moment norm).

So the *hypothesis* consumed downstream, `physicalMomentSum`, is written in cleanLD's own
`e^{lam||xi||}` spelling; the smoothing lives entirely inside the constant.

## Interval and regime

No time variable. One radius `lam >= 0`, one Sobolev order `q` with `d < 2q`, global in
`eta` in `R^d`; pointwise in `eta`, not an `sSup`, inherited from `sobolev_sup_embedding`.

## Promotion

`jbr_le_one_add_norm`, `continuous_jbr_euclid`, `continuous_of_comp_xToEuclidean` and
`contDiff_of_comp_xToEuclidean` mention no Landau-damping object; register entry
`PROM-R3-equilibrium-bridge-general` records where each belongs and why it is stated here.
`continuous_jbr_euclid` in particular is a local copy and **not** a wrapper: the generic
`FieldTrace.continuous_jbr` (`Base/GevreySymbol/GaussAbsorption.lean`) is not in this module's
import closure. `||X|| <= <X>` is *not* restated -- it is the landed `LandauDamping.norm_le_jbr`.

## Source

`cleanLD.tex` `thm:MV` (`:105-120`), the `f0` hypothesis, via `lem:P11-sup`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier CoordSobolev FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

open scoped ContDiff

variable {d : ℕ}

/-! ## The `X d` / `EuclideanSpace` seam, twice

`FieldTrace.xToEuclidean` and `CoordSobolev.toEuclid` are the same re-norming of `Fin d → ℝ`, so
both transports below are one `Function.comp` and one already-landed identity. Everything after
this section works on `EuclideanSpace`, which is where `EquilibriumClass`'s fields live. -/

theorem xToEuclidean_toEuclid_symm (ξ : EuclideanSpace ℝ (Fin d)) :
    xToEuclidean ((toEuclid d).symm ξ) = ξ :=
  xToEuclidean_euclideanToX ξ

/-- Continuity on `EuclideanSpace` from continuity of the `X d` avatar. -/
theorem continuous_of_comp_xToEuclidean {G : Type*} [TopologicalSpace G]
    {g : EuclideanSpace ℝ (Fin d) → G}
    (h : Continuous (fun ζ : X d => g (xToEuclidean ζ))) : Continuous g := by
  have heq : g = (fun ζ : X d => g (xToEuclidean ζ)) ∘ (toEuclid d).symm := by
    funext ξ
    simp only [Function.comp_apply, xToEuclidean_toEuclid_symm]
  rw [heq]
  exact h.comp (toEuclid d).symm.continuous

/-- `C^∞` on `EuclideanSpace` from `C^∞` of the `X d` avatar. -/
theorem contDiff_of_comp_xToEuclidean {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (h : ContDiff ℝ ∞ (fun ζ : X d => g (xToEuclidean ζ))) : ContDiff ℝ ∞ g := by
  have heq : g = (fun ζ : X d => g (xToEuclidean ζ)) ∘ (toEuclid d).symm := by
    funext ξ
    simp only [Function.comp_apply, xToEuclidean_toEuclid_symm]
  rw [heq]
  exact h.comp (toEuclid d).symm.contDiff

/-! ## The analytic weight at the zero mode

`sobolevGevreyWeight 0 λ 1 0` is the exponent-`1` analytic weight `e^{λ⟨η⟩}`. Three unfoldings and
two comparisons; everything downstream reads the weight only through these. -/

/-- `⟨η⟩` is continuous on the velocity-frequency space. -/
theorem continuous_jbr_euclid : Continuous (fun ξ : EuclideanSpace ℝ (Fin d) => jbr ξ) := by
  simp only [jbr]
  exact (continuous_const.add (continuous_norm.pow 2)).sqrt

/-- `⟨Y⟩ ≤ 1 + ‖Y‖`, from `LandauDamping.jbr_add_le` at `X = 0`. The comparison that turns
cleanLD's `e^{λ|η|}` weight into the smoothed `e^{λ⟨η⟩}` at the cost of one factor `e^{λ}`.

`‖Y‖ ≤ ⟨Y⟩`, the companion used just below, is the landed `LandauDamping.norm_le_jbr`
(`Gevrey/Bracket.lean`) and is **not** restated here.

**General-purpose**: this belongs beside `jbr_add_le` in `Gevrey/Bracket.lean`; it is stated here
only to keep this packet to one file and not perturb a widely imported base module. Register entry
`PROM-R3-equilibrium-bridge-general`. -/
theorem jbr_le_one_add_norm {E : Type*} [SeminormedAddGroup E] (Y : E) : jbr Y ≤ 1 + ‖Y‖ := by
  have h := jbr_add_le (0 : E) Y
  rwa [zero_add, jbr_zero] at h

/-- **The weight of item 1, unfolded.** `Ψ_{0,λ,1}(0, η) = e^{λ⟨η⟩}`: Sobolev order `0` kills the
bracket power, Gevrey exponent `1` leaves the bracket bare. -/
theorem sobolevGevreyWeight_zero_analytic (lam : ℝ) (η : EuclideanSpace ℝ (Fin d)) :
    sobolevGevreyWeight (0 : ℝ) lam 1 (0 : LatticeVec d) η = Real.exp (lam * jbr η) := by
  rw [sobolevGevreyWeight, Background.mixedBracket_zero_eq_jbr, Real.rpow_zero,
    Real.rpow_one, one_mul]

/-- **The weight comparison, in the direction the hypothesis is used.**
`e^{λ⟨ξ⟩} ≤ e^{λ}·e^{λ‖ξ‖}` for `0 ≤ λ`: the smoothed analytic weight is dominated by cleanLD's
own, uniformly, by a single factor `e^{λ}`. -/
theorem exp_jbr_weight_le {lam : ℝ} (hlam : 0 ≤ lam) (ξ : EuclideanSpace ℝ (Fin d)) :
    sobolevGevreyWeight (0 : ℝ) lam 1 (0 : LatticeVec d) ξ
      ≤ Real.exp lam * Real.exp (lam * ‖ξ‖) := by
  rw [sobolevGevreyWeight_zero_analytic, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  calc lam * jbr ξ ≤ lam * (1 + ‖ξ‖) :=
        mul_le_mul_of_nonneg_left (jbr_le_one_add_norm ξ) hlam
    _ = lam + lam * ‖ξ‖ := by ring

/-- `e^{-λ⟨η⟩} ≤ e^{-λ‖η‖}` for `0 ≤ λ`: the `⟨η⟩`-rate decay is the stronger statement. -/
theorem exp_neg_jbr_le_exp_neg_norm {lam : ℝ} (hlam : 0 ≤ lam) (η : EuclideanSpace ℝ (Fin d)) :
    Real.exp (-(lam * jbr η)) ≤ Real.exp (-(lam * ‖η‖)) := by
  refine Real.exp_le_exp.mpr ?_
  have h : lam * ‖η‖ ≤ lam * jbr η := mul_le_mul_of_nonneg_left (norm_le_jbr η) hlam
  linarith

/-! ## The two moment sums

`analyticMomentSum` is the right-hand side `lem:P11-sup` produces; `physicalMomentSum` is
cleanLD's own displayed left-hand side, through Plancherel and the naming equation
`∂^α f̂⁰ = i^{|α|}(v^α f⁰)^`. They differ only by the weight, hence only by `e^{λ₀}`
(`analyticMomentSum_le`). -/

/-- The `Ψ`-weighted `L²` moment sum of `lem:P11-sup`, at the zero mode, Sobolev order `0` and
Gevrey exponent `1`. -/
noncomputable def analyticMomentSum (q : ℕ) (lam : ℝ)
    (a : (Fin d → ℕ) → MixedCoeffField d d) : ℝ :=
  ∑ α ∈ multiIndexLeDeg d q, Real.sqrt (∫ ξ : EuclideanSpace ℝ (Fin d),
    (sobolevGevreyWeight (0 : ℝ) lam 1 (0 : LatticeVec d) ξ * ‖a α 0 ξ‖) ^ 2)

/-- **cleanLD's displayed left-hand side**, `∑_{|α| ≤ M} ‖e^{λ|∇_v|}(v^α f⁰)‖_{L²_v}`, on the
Fourier side: Plancherel makes the physical `L²_v` norm the `L²_η` norm of `e^{λ‖η‖}` times the
transform, and the naming equation makes that transform `a α`. -/
noncomputable def physicalMomentSum (M : ℕ) (lam : ℝ)
    (a : (Fin d → ℕ) → MixedCoeffField d d) : ℝ :=
  ∑ α ∈ multiIndexLeDeg d M, Real.sqrt (∫ ξ : EuclideanSpace ℝ (Fin d),
    (Real.exp (lam * ‖ξ‖) * ‖a α 0 ξ‖) ^ 2)

theorem analyticMomentSum_nonneg (q : ℕ) (lam : ℝ) (a : (Fin d → ℕ) → MixedCoeffField d d) :
    0 ≤ analyticMomentSum q lam a :=
  Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _

theorem physicalMomentSum_nonneg (M : ℕ) (lam : ℝ) (a : (Fin d → ℕ) → MixedCoeffField d d) :
    0 ≤ physicalMomentSum M lam a :=
  Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _

/-- One moment norm is one summand of cleanLD's sum. Nonnegativity of the others is all that is
needed, and it is why the `√(∫ ·)` spelling of the sum is safe **given** the datum's
integrability. -/
theorem sqrt_integral_le_physicalMomentSum (M : ℕ) (lam : ℝ)
    (a : (Fin d → ℕ) → MixedCoeffField d d) {α : Fin d → ℕ}
    (hα : α ∈ multiIndexLeDeg d M) :
    Real.sqrt (∫ ξ : EuclideanSpace ℝ (Fin d), (Real.exp (lam * ‖ξ‖) * ‖a α 0 ξ‖) ^ 2)
      ≤ physicalMomentSum M lam a :=
  Finset.single_le_sum (f := fun γ => Real.sqrt (∫ ξ : EuclideanSpace ℝ (Fin d),
    (Real.exp (lam * ‖ξ‖) * ‖a γ 0 ξ‖) ^ 2)) (fun _ _ => Real.sqrt_nonneg _) hα

/-- **The single-moment weight exchange.** One `Ψ`-weighted `L²` moment norm is at most `e^{λ}`
times cleanLD's own — the `e^{λ}` of `exp_jbr_weight_le`, and the entire cost of using the smoothed
multiplier `e^{λ⟨∇_v⟩}` in place of `e^{λ|∇_v|}`.

No measurability of `g` is needed: `integral_mono_of_nonneg` asks only for the **majorant** to be
integrable, and the `√(∫ ·)` convention makes the inequality safe on the minorant side. -/
theorem sqrt_integral_analyticWeight_le {lam : ℝ} (hlam : 0 ≤ lam)
    {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hint : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
      (Real.exp (lam * ‖ξ‖) * ‖g ξ‖) ^ 2)) :
    Real.sqrt (∫ ξ : EuclideanSpace ℝ (Fin d),
        (sobolevGevreyWeight (0 : ℝ) lam 1 (0 : LatticeVec d) ξ * ‖g ξ‖) ^ 2)
      ≤ Real.exp lam * Real.sqrt (∫ ξ : EuclideanSpace ℝ (Fin d),
          (Real.exp (lam * ‖ξ‖) * ‖g ξ‖) ^ 2) := by
  have hmaj : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
      Real.exp lam ^ 2 * (Real.exp (lam * ‖ξ‖) * ‖g ξ‖) ^ 2) := hint.const_mul _
  have hpt : ∀ ξ : EuclideanSpace ℝ (Fin d),
      (sobolevGevreyWeight (0 : ℝ) lam 1 (0 : LatticeVec d) ξ * ‖g ξ‖) ^ 2
        ≤ Real.exp lam ^ 2 * (Real.exp (lam * ‖ξ‖) * ‖g ξ‖) ^ 2 := by
    intro ξ
    have h1 := exp_jbr_weight_le hlam ξ
    have h3 : (0 : ℝ) ≤ sobolevGevreyWeight (0 : ℝ) lam 1 (0 : LatticeVec d) ξ :=
      sobolevGevreyWeight_nonneg _ _ _ _ _
    have h2 : (0 : ℝ) ≤ ‖g ξ‖ := norm_nonneg _
    calc (sobolevGevreyWeight (0 : ℝ) lam 1 (0 : LatticeVec d) ξ * ‖g ξ‖) ^ 2
        ≤ ((Real.exp lam * Real.exp (lam * ‖ξ‖)) * ‖g ξ‖) ^ 2 := by gcongr
      _ = Real.exp lam ^ 2 * (Real.exp (lam * ‖ξ‖) * ‖g ξ‖) ^ 2 := by ring
  have hle : (∫ ξ : EuclideanSpace ℝ (Fin d),
        (sobolevGevreyWeight (0 : ℝ) lam 1 (0 : LatticeVec d) ξ * ‖g ξ‖) ^ 2)
      ≤ Real.exp lam ^ 2 * ∫ ξ : EuclideanSpace ℝ (Fin d),
          (Real.exp (lam * ‖ξ‖) * ‖g ξ‖) ^ 2 := by
    rw [← integral_const_mul]
    exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun ξ => by positivity) hmaj
      (Filter.Eventually.of_forall hpt)
  calc Real.sqrt (∫ ξ : EuclideanSpace ℝ (Fin d),
          (sobolevGevreyWeight (0 : ℝ) lam 1 (0 : LatticeVec d) ξ * ‖g ξ‖) ^ 2)
      ≤ Real.sqrt (Real.exp lam ^ 2 * ∫ ξ : EuclideanSpace ℝ (Fin d),
          (Real.exp (lam * ‖ξ‖) * ‖g ξ‖) ^ 2) := Real.sqrt_le_sqrt hle
    _ = Real.exp lam * Real.sqrt (∫ ξ : EuclideanSpace ℝ (Fin d),
          (Real.exp (lam * ‖ξ‖) * ‖g ξ‖) ^ 2) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_nonneg lam)]

/-- **Item 1 — the exponential-weight sup embedding, at the rate `λ` itself.**

For a velocity-moment family `a` whose zero-mode `Ψ`-weighted fibres carry the order-`q` `S3`
bundle (`d < 2q`),

    ‖a 0 0 η‖ ≤ C_sup(d,q,λ,1,0) · (∑_{|α| ≤ q} ‖e^{λ⟨·⟩}·a α 0‖_{L²}) · e^{-λ⟨η⟩}.

**No radius is spent**: the rate on the right is `λ`, the same `λ` the hypothesis carries. This is
`FieldTrace.fiber_sup_le_moment_sum` at `(r, μ, p, k) = (0, λ, 1, 0)` — the general Sobolev–Gevrey
weight at Sobolev order `0` and Gevrey exponent `1`, which is the exponent-`1` analytic weight —
divided by that weight at the single point `η`.

Pointwise in `η`, inherited from `sobolev_sup_embedding`. The `‖η‖`-rate form cleanLD states is
`norm_f0_zero_le`, and it holds at the same `λ` because `‖η‖ ≤ ⟨η⟩`.

Faithfulness: exact — the blueprint's item 1, located rather than built. -/
theorem norm_zeroMode_le_analyticMomentSum (q : ℕ) (hq : d < 2 * q) {lam : ℝ} (hlam : 0 ≤ lam)
    (a : (Fin d → ℕ) → MixedCoeffField d d) (hvel : IsVelocityMomentFamily a)
    (hreg : ∀ k : LatticeVec d, S3RegX q (fun ζ : X d =>
      ((sobolevGevreyWeight (0 : ℝ) lam 1 k (xToEuclidean ζ) : ℝ) : ℂ) * a 0 k (xToEuclidean ζ)))
    (hL2 : ∀ α ∈ multiIndexLeDeg d q, Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
      (sobolevGevreyWeight (0 : ℝ) lam 1 (0 : LatticeVec d) ξ * ‖a α 0 ξ‖) ^ 2))
    (η : EuclideanSpace ℝ (Fin d)) :
    ‖a 0 0 η‖
      ≤ Csup d q lam 1 0 * analyticMomentSum q lam a * Real.exp (-(lam * jbr η)) := by
  have hsup := fiber_sup_le_moment_sum (mu := lam) (p := 1) (r := 0) q hq hlam le_rfl
    a hvel hreg 0 hL2 η
  have hC0 : (0 : ℝ) ≤ Csup d q lam 1 0 := (Csup_pos d q hq lam 1 0).le
  have hS0 : (0 : ℝ) ≤ analyticMomentSum q lam a := analyticMomentSum_nonneg q lam a
  have hkey : Real.exp (lam * jbr η) * ‖a 0 0 η‖
      ≤ Csup d q lam 1 0 * analyticMomentSum q lam a := by
    rw [← sobolevGevreyWeight_zero_analytic]
    exact hsup
  have hexp : (0 : ℝ) < Real.exp (lam * jbr η) := Real.exp_pos _
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ hexp]
  calc ‖a 0 0 η‖ * Real.exp (lam * jbr η) = Real.exp (lam * jbr η) * ‖a 0 0 η‖ := mul_comm _ _
    _ ≤ Csup d q lam 1 0 * analyticMomentSum q lam a := hkey

end Limit

end LandauDamping
