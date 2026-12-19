import LandauDamping.Gevrey.BootstrapQuantities
import LandauDamping.Gevrey.Radius

/-!
# The modulus of continuity that `lem:P14-pointwise-cont` actually consumes

`Ener_ε`'s coefficient family `fcoeff` is an abstract input with no function space attached, so
`lem:P14-pointwise-cont` needs *some* hypothesis saying that it varies continuously. The landed
form of that hypothesis was an `X_*`-curve domination — a curve
`x : ℝ → Lp ℂ 2 (RegularizedVP.muXast d M_x)` together with
`gevreyNormB P t (fcoeff t α − fcoeff u α) ≤ C·‖x t − x u‖`. Reading the proof
(`BootstrapContinuity/Energy.lean`) shows that the triple `(x, hxcont, hdiff)` is consumed at
**exactly one place**, to produce one statement:

    Tendsto (fun t => gevreyNormB P t (fcoeff t α − fcoeff t₀ α)) (𝓝[Ici 0] t₀) (𝓝 0) .

`LandauDamping.EnerModulus` is that statement, quantified over the base point and the multi-index.
It is the weakest hypothesis the corollaries can be proved from, hence the easiest for a later
packet to discharge from an actual solution, and it removes the `RegularizedVP` carrier — and with
it the parameters `M_x`, `r_*`, `s_*` — from `GlobalData`'s input bundle entirely. The two landed
*sufficient* conditions are `LandauDamping.enerModulus_of_xast_curve` (the old `X_*` form, so that
`Gevrey/XastBridge/` keeps a live consumer) and
`LandauDamping.enerModulus_of_gevrey_continuity` (continuity in the **fixed**-radius Gevrey norm at
`λ₁`), both in `Gevrey/GlobalClosure/EnerModulus.lean`.

## The fixed-radius surrogate norm

`gevreyNormB P t a` evaluates the `𝖡`-weight at the *time-dependent* radius `lam P t`.
`gevreyNormBAt P lam a` is the same quantity with the radius a free argument, so that
`gevreyNormB P t a = gevreyNormBAt P (lam P t) a` is `rfl` and the fixed radius `P.lam1` names a
genuine norm. A new definition is cheaper than generalizing `gevreyNormB` in place, which would
touch every P09/P14 consumer of the landed name.

The comparison `gevreyNormB P t a ≤ gevreyNormBAt P P.lam1 a` for `0 ≤ t` is one landed lemma deep
(`lam_lt_lam1`), and it is the whole legitimacy of the fixed-radius route.

## Interval and regime

`EnerModulus` and `gevreyNormB_le_gevreyNormBAt_lam1` are on the forward half-line `Set.Ici 0`,
which is where `lam P t < P.lam1` holds and the only regime P14 uses. `gevreyNormBAt` and
`gevreyNormBAt_mono_lam` are at an arbitrary real radius.

## Main declarations

* `gevreyNormBAt`, `gevreyNormBAt_nonneg`, `gevreyNormB_eq_gevreyNormBAt` -- the radius-free form.
* `gevreyNormBAt_mono_lam` -- monotonicity in the radius, with the finiteness guard on the
  dominating side.
* `gevreyNormB_le_gevreyNormBAt_lam1` -- domination by the fixed radius `λ₁`, for `0 ≤ t`.
* `EnerModulus` -- the modulus-of-continuity hypothesis itself.
* `enerModulus_mono` -- restriction to a smaller multi-index degree.
-/

namespace LandauDamping

open CylinderFourier MeasureTheory MultiIndex

open scoped ENNReal

variable {d : ℕ}

/-! ## The fixed-radius surrogate norm -/

/-- **`gevreyNormB` with the Gevrey radius a free argument.**

`√(𝓜(W_{σ+1,λ,s}, a))`, i.e. `gevreyNormB` before the radius is specialized to `lam P t`. The
point of the extra argument is the *fixed* radius `P.lam1`, at which the quantity is a genuine
time-independent norm and "the curve is continuous into a Gevrey space" is a statement about a
norm rather than about a moving target. -/
noncomputable def gevreyNormBAt (P : LDParameters d) (lam : ℝ) (a : CoeffIndex d d → ℂ) : ℝ :=
  Real.sqrt (weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) lam P.s) a).toReal

theorem gevreyNormBAt_def (P : LDParameters d) (lam : ℝ) (a : CoeffIndex d d → ℂ) :
    gevreyNormBAt P lam a
      = Real.sqrt (weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) lam P.s) a).toReal :=
  rfl

/-- Unconditional: it is a `Real.sqrt`. -/
theorem gevreyNormBAt_nonneg (P : LDParameters d) (lam : ℝ) (a : CoeffIndex d d → ℂ) :
    0 ≤ gevreyNormBAt P lam a :=
  Real.sqrt_nonneg _

/-- The landed `gevreyNormB` is `gevreyNormBAt` at the radius `lam P t`, definitionally. This
`rfl` is the reason a new definition costs nothing: no landed statement changes. -/
theorem gevreyNormB_eq_gevreyNormBAt (P : LDParameters d) (t : ℝ) (a : CoeffIndex d d → ℂ) :
    gevreyNormB P t a = gevreyNormBAt P (lam P t) a := rfl

/-- **Monotonicity in the Gevrey radius.**

`hfin` sits on the **dominating** side and is not optional: `ENNReal.toReal ⊤ = 0`, so without it
the right-hand side could read its junk value `0` while the left-hand side is positive, reversing
the inequality. This is the same shape as `Limit.sobolevNormQ_mono_exponent`. -/
theorem gevreyNormBAt_mono_lam (P : LDParameters d) {lam lam' : ℝ} (h : lam ≤ lam')
    (a : CoeffIndex d d → ℂ)
    (hfin : weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) lam' P.s) a ≠ ⊤) :
    gevreyNormBAt P lam a ≤ gevreyNormBAt P lam' a := by
  rw [gevreyNormBAt_def, gevreyNormBAt_def]
  refine Real.sqrt_le_sqrt (ENNReal.toReal_mono hfin ?_)
  exact weightedCoeffSq_mono_weight
    (fun k η => sobolevGevreyWeight_mono_lam h (P.sigma + 1) P.s k η) a

/-- **The time-dependent surrogate norm is dominated by the fixed-radius one at `λ₁`.**

`lam P t < P.lam1` for `0 ≤ t` is the landed `lam_lt_lam1`, so no new radius arithmetic is needed.
This one lemma is the whole legitimacy of proving the modulus of continuity in the fixed Gevrey
norm rather than in the moving one. -/
theorem gevreyNormB_le_gevreyNormBAt_lam1 (P : LDParameters d) {t : ℝ} (ht : 0 ≤ t)
    (a : CoeffIndex d d → ℂ)
    (hfin : weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) P.lam1 P.s) a ≠ ⊤) :
    gevreyNormB P t a ≤ gevreyNormBAt P P.lam1 a := by
  rw [gevreyNormB_eq_gevreyNormBAt]
  exact gevreyNormBAt_mono_lam P (lam_lt_lam1 P ht).le a hfin

/-! ## The modulus of continuity -/

/-- **The hypothesis `lem:P14-pointwise-cont` consumes**, as one named predicate.

For every base point `t₀` of the forward half-line and every admissible multi-index `α`, the
`𝖡`-surrogate norm of the *increment* `fcoeff t α − fcoeff t₀ α` tends to `0` as `t → t₀` within
`[0, ∞)`. This is the source's term `I(t) → 0`, which the source states in prose and the landed
Lean stated through an `X_*` curve.

⚠ **The order of the difference is `fcoeff t α − fcoeff t₀ α`**, matching the superseded `hdiff`'s
`fcoeff t α − fcoeff u α` at `u := t₀` and `abs_gevreyNormB_sub_le`'s `a − b` slot at
`a := fcoeff t α`. A swap here is invisible to the type checker — `weightedCoeffSq_neg` makes both
versions true — but would misalign the `le_trans` in
`LandauDamping.continuousOn_gevreyNormB_curve`.

Named as a `def` (rather than inlined at four sites) so that the bundle field
`GlobalDataEner.hmod`, the two constructors and the three consumers all quote one predicate. -/
def EnerModulus (P : LDParameters d)
    (fcoeff : ℝ → (Fin d → ℕ) → CoeffIndex d d → ℂ) (q : ℕ) : Prop :=
  ∀ t₀ ∈ Set.Ici (0 : ℝ), ∀ α ∈ multiIndexLeDeg d q,
    Filter.Tendsto (fun t => gevreyNormB P t (fcoeff t α - fcoeff t₀ α))
      (nhdsWithin t₀ (Set.Ici (0 : ℝ))) (nhds 0)

/-- The modulus at a higher multi-index degree implies it at a lower one — `multiIndexLeDeg` is
monotone in the degree. Needed because the bundle and its consumers fix `q := ⌊P.m⌋` while the
pointwise statement is proved at general `q`, exactly as the landed pair did. -/
theorem enerModulus_mono {P : LDParameters d}
    {fcoeff : ℝ → (Fin d → ℕ) → CoeffIndex d d → ℂ} {q q' : ℕ} (h : q ≤ q')
    (hmod : EnerModulus P fcoeff q') : EnerModulus P fcoeff q := by
  intro t₀ ht₀ α hα
  refine hmod t₀ ht₀ α ?_
  rw [mem_multiIndexLeDeg] at hα ⊢
  exact le_trans hα h

end LandauDamping
