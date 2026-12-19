import LandauDamping.Gevrey.GlobalClosure.Data
import LandauDamping.Gevrey.XastBridge.Domination

/-!
# Two sufficient conditions for `GlobalDataEner.hmod`

`GlobalDataEner`'s continuity field is `LandauDamping.EnerModulus`, the weakest hypothesis
`lem:P14-pointwise-cont` can be proved from: for every base point `t₀ ≥ 0` and every admissible
multi-index, the `𝖡`-surrogate norm of the increment `fcoeff t α − fcoeff t₀ α` tends to `0` as
`t → t₀` within `[0, ∞)`. Nothing in this repository proves it for an abstract coefficient family;
the bundle carries it, and register entry `DEC-P19-ener-modulus` records what is owed.

This file lands the two routes to it, so that a later packet has a choice and neither of the two
landed bodies of work is stranded:

* `enerModulus_of_xast_curve` — the **superseded bundle form**. A curve `x` in the carrier
  `Lp ℂ 2 (RegularizedVP.muXast d M_x)`, continuous on `[0, ∞)`, whose increments dominate the
  coefficient family's through `lem:P14-Xast-domination`'s constant. This is exactly the triple
  `(x, hxcont, hdiff)` that `GlobalDataEner` used to carry, extracted as a *theorem*: it keeps
  `gevreyNormB_le_xastNorm` / `gevreyNormB_le_xastNorm_of_carrier` and the whole of
  `Gevrey/XastBridge/` with a live consumer, and it keeps P16c's plan for
  `globalDataEner_of_linearized_gwp` buildable — through this lemma rather than directly.
* `enerModulus_of_gevrey_continuity` — continuity in the **fixed-radius** Gevrey norm at `λ₁`,
  i.e. `gevreyNormBAt P P.lam1`. Since `lam P t < P.lam1` on the forward half-line
  (`lam_lt_lam1`), a modulus in that one time-independent norm dominates the moving one. This
  discharges in advance the observation that continuity for the closure has to be proved in the
  Gevrey norm and not in `X_low`.

## Why the `X_*` route is a sufficient condition and not the field

The `X_*` domination is strictly stronger than the modulus: it supplies a rate (`C·‖x t − x t₀‖`)
where only convergence to `0` is used, and it drags in a `RegularizedVP` object and three
parameters (`M_x`, `r_*`, `s_*`) that occur nowhere else in `GlobalData`. That asymmetry is the
measurement behind `DEC-P19-ener-modulus`: the `X_*` carrier was never load-bearing in the
headline's input bundle, only in one `Tendsto`.

The arithmetic incompatibility recorded by `MATH-P16c-quadratic-budget` —
`gevreyNormB_le_xastNorm`'s `hqM : q ≤ M` forces `⌊P.m⌋ ≤ M_x` while the quadratic bundle is at
`M_x = 0` — is **unchanged** by
this reorganization. What changes is that it is now off the critical path: nothing the bundle needs
goes through `enerModulus_of_xast_curve`, so the incompatibility blocks nothing, and it would still
block anyone routing a quadratic-headline curve through this lemma. That entry is restated, not
closed.

## Interval and regime

The forward half-line `Set.Ici 0` throughout; every hypothesis is asked for only there.
`enerModulus_of_xast_curve`'s constant `xastDomConst d q P rstar sstar` is bound outside the time
and multi-index quantifiers, i.e. it is uniform in `t`, `u` and `α`.

## Main declarations

* `enerModulus_of_xast_curve` -- the `X_*`-curve sufficient condition.
* `enerModulus_of_gevrey_continuity` -- the fixed-radius Gevrey sufficient condition.
* `enerModulus_of_gevrey_continuity_at` -- the same at any radius dominating `lam P` on
  `Set.Ici 0`, of which `P.lam1` is one.
-/

namespace LandauDamping

open CylinderFourier MeasureTheory MultiIndex

open scoped ENNReal

variable {d : ℕ}

/-! ## The `X_*`-curve route -/

/-- **An `X_*`-continuous dominating curve gives the modulus of continuity.**

This is the superseded `GlobalDataEner` triple `(x, hxcont, hdiff)`, turned into a constructor of
`EnerModulus`. The proof is the block that used to sit inside
`continuousOn_gevreyNormB_curve`: `‖x t − x t₀‖ → 0` by continuity of the curve, scaled by the
domination constant, and `squeeze_zero_norm'` against `hdiff` — the squeezed quantity being
nonnegative by `gevreyNormB_nonneg`, so no `Real.norm_eq_abs` step is needed.

Faithfulness: exact. -/
theorem enerModulus_of_xast_curve (P : LDParameters d) {Mx : ℕ} {rstar sstar : ℝ} {q : ℕ}
    (fcoeff : ℝ → (Fin d → ℕ) → CoeffIndex d d → ℂ)
    (x : ℝ → Lp ℂ 2 (RegularizedVP.muXast d Mx))
    (hxcont : ContinuousOn x (Set.Ici 0))
    (hdiff : ∀ t ∈ Set.Ici (0 : ℝ), ∀ u ∈ Set.Ici (0 : ℝ), ∀ α ∈ multiIndexLeDeg d q,
      gevreyNormB P t (fcoeff t α - fcoeff u α)
        ≤ xastDomConst d q P rstar sstar * ‖x t - x u‖) :
    EnerModulus P fcoeff q := by
  intro t₀ ht₀ α hα
  -- `‖x t − x t₀‖ → 0` along `𝓝[Ici 0] t₀`, by continuity of the curve.
  have hx0 : Filter.Tendsto (fun t => ‖x t - x t₀‖)
      (nhdsWithin t₀ (Set.Ici (0 : ℝ))) (nhds 0) := by
    have hx : Filter.Tendsto (fun t => ‖x t - x t₀‖)
        (nhdsWithin t₀ (Set.Ici (0 : ℝ))) (nhds ‖x t₀ - x t₀‖) :=
      ((hxcont t₀ ht₀).sub (continuousWithinAt_const (b := x t₀))).norm
    simpa using hx
  have hCx : Filter.Tendsto (fun t => xastDomConst d q P rstar sstar * ‖x t - x t₀‖)
      (nhdsWithin t₀ (Set.Ici (0 : ℝ))) (nhds 0) := by
    have := hx0.const_mul (xastDomConst d q P rstar sstar)
    simpa using this
  refine squeeze_zero_norm' (Filter.eventually_iff_exists_mem.mpr
    ⟨Set.Ici (0 : ℝ), self_mem_nhdsWithin, ?_⟩) hCx
  intro t ht
  rw [Real.norm_of_nonneg (gevreyNormB_nonneg P t (fcoeff t α - fcoeff t₀ α))]
  exact hdiff t ht t₀ ht₀ α hα

/-! ## The fixed-radius Gevrey route -/

/-- **Continuity in the fixed-radius Gevrey norm at ANY radius dominating `λ(·)` on the forward
half-line gives the modulus of continuity** — `enerModulus_of_gevrey_continuity` with the
dominating radius freed from `P.lam1`.

Nothing in the argument uses `λ₁` itself: `gevreyNormBAt_mono_lam` needs only `lam P t ≤ μ` and
the finiteness guard at `μ`. Freeing the radius is what lets a caller whose Gevrey envelope lives
strictly **below** `λ₁` still reach the modulus — the solution carrier of
`Limit/Existence/Gevrey/` is exactly such a caller, and at the single exponent `P.s` it has no
envelope at `λ₁` itself to spend (`MATH-MAIN-same-exponent`). `μ := lam P 0` serves it, by
`LandauDamping.lam_le_lam_zero`.

Interval and regime: `Set.Ici (0 : ℝ)`, the truncated range `multiIndexLeDeg d q`, every real `μ`
dominating `lam P` there. Every `d`, every `P`.

Faithfulness: exact (helper; the radius-free form of the labelled statement above). -/
theorem enerModulus_of_gevrey_continuity_at (P : LDParameters d) {q : ℕ} {mu : ℝ}
    (hmu : ∀ t ∈ Set.Ici (0 : ℝ), lam P t ≤ mu)
    (fcoeff : ℝ → (Fin d → ℕ) → CoeffIndex d d → ℂ)
    (hfin1 : ∀ t ∈ Set.Ici (0 : ℝ), ∀ u ∈ Set.Ici (0 : ℝ), ∀ α ∈ multiIndexLeDeg d q,
      weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) mu P.s) (fcoeff t α - fcoeff u α)
        ≠ ⊤)
    (hcont : ∀ t₀ ∈ Set.Ici (0 : ℝ), ∀ α ∈ multiIndexLeDeg d q,
      Filter.Tendsto (fun t => gevreyNormBAt P mu (fcoeff t α - fcoeff t₀ α))
        (nhdsWithin t₀ (Set.Ici (0 : ℝ))) (nhds 0)) :
    EnerModulus P fcoeff q := by
  intro t₀ ht₀ α hα
  refine squeeze_zero' (Filter.Eventually.of_forall
    fun t => gevreyNormB_nonneg P t (fcoeff t α - fcoeff t₀ α)) ?_ (hcont t₀ ht₀ α hα)
  refine Filter.eventually_iff_exists_mem.mpr ⟨Set.Ici (0 : ℝ), self_mem_nhdsWithin, ?_⟩
  intro t ht
  rw [gevreyNormB_eq_gevreyNormBAt]
  exact gevreyNormBAt_mono_lam P (hmu t ht) (fcoeff t α - fcoeff t₀ α) (hfin1 t ht t₀ ht₀ α hα)

/-- **Continuity in the fixed-radius Gevrey norm at `λ₁` gives the modulus of continuity.**

The moving norm `gevreyNormB P t` is dominated by the fixed one `gevreyNormBAt P P.lam1` on the
forward half-line (`gevreyNormB_le_gevreyNormBAt_lam1`, one landed lemma — `lam_lt_lam1` — deep),
so a modulus in the fixed norm squeezes the moving one between `0` and itself.

`hfin1` is the finiteness guard that `gevreyNormBAt_mono_lam` needs on the *dominating* side: the
Gevrey functional at radius `λ₁` must not be `⊤`, or `ENNReal.toReal` would read its junk value `0`
and reverse the inequality. It is asked for on the increments, which is where the domination is
used.

Faithfulness: exact. -/
theorem enerModulus_of_gevrey_continuity (P : LDParameters d) {q : ℕ}
    (fcoeff : ℝ → (Fin d → ℕ) → CoeffIndex d d → ℂ)
    (hfin1 : ∀ t ∈ Set.Ici (0 : ℝ), ∀ u ∈ Set.Ici (0 : ℝ), ∀ α ∈ multiIndexLeDeg d q,
      weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) P.lam1 P.s) (fcoeff t α - fcoeff u α)
        ≠ ⊤)
    (hcont : ∀ t₀ ∈ Set.Ici (0 : ℝ), ∀ α ∈ multiIndexLeDeg d q,
      Filter.Tendsto (fun t => gevreyNormBAt P P.lam1 (fcoeff t α - fcoeff t₀ α))
        (nhdsWithin t₀ (Set.Ici (0 : ℝ))) (nhds 0)) :
    EnerModulus P fcoeff q :=
  enerModulus_of_gevrey_continuity_at P (mu := P.lam1) (fun _ ht => (lam_lt_lam1 P ht).le)
    fcoeff hfin1 hcont

end LandauDamping
