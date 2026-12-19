import LandauDamping.Limit.Existence.BudgetRec

/-!
# P20b Layer I4, part 1 — the graded data and the graded iterate class

Blueprint items 18–22. `run_acceleration.md` §1.1 again: *what class of data is closed under every
operation the packet applies?* — written down before the estimates that consume it. This file is the
graded twin of `Limit/Existence/Class.lean`, one order-indexed field per order-`0` field, plus the
one genuinely new field the hierarchy needs.

## The one new field, and why it is the whole point

`Limit.RegIterZero` carries `henv`, `hlip`, `hfib`. `Limit.RegIterHi` carries the graded `henv` and
`hlip` — the same two statements at every multi-index `β`, with the budget read at the **total**
order `∑ j, β j` (blueprint §0.3) — and prepends

    hsm : ∀ t ∈ [t0 − r, t0 + r], ∀ k, ContDiff ℝ ∞ (c t k ∘ xToEuclidean) ,

which is exactly the input `DEC-P20-moment-construction` identified as missing: without smoothness
of the velocity fibre there is no `∂_η^β` to bound, and `CoordSobolev.iteratedCoordDerivX`
silently returns its junk value. `hfib` is **not** a field here — it is derived from `hsm`
(`Limit.RegIterHi.hfib`), because a smooth fibre has continuous derivatives of every order. That
is one field fewer than the order-`0` class, not one more.

## Why the field order is character-for-character the landed class's

`Limit.RegIterHi.toRegIterZero` is a projection rather than a proof precisely because `henv`/`hlip`
are the landed `RegIterZero`'s statements with `S`/`L` graded: at `β = 0` the graded field *is* the
order-`0` field after `Limit.momentOf_zero` and `∑ j, (0 : Fin d → ℕ) j = 0`. Any reordering or
respelling of the window would make that bridge a rewrite chain instead.

## What the landed admissibility classes do **not** supply (GATE P20b-B)

`Limit.momentData_of_classes` exists to record this, beyond its use. Of `MomentData`'s eight
fields, `EquilibriumClass` + `InitialClass` supply exactly two outright (`hf0vel`, `hinvel`) and
one after a division (`hinsm`, from `InitialClass.hregin`'s `ContDiff` conjunct, dividing out the
smooth strictly positive Gevrey weight — `FieldTrace.contDiff_coeff_of_weightMul`). The remaining
five are hypotheses:

* `hf0env`, `hinenv` — **all-order pointwise** velocity-moment envelopes. `EquilibriumClass.hG0bd`
  bounds `f0hat` and `gradf0hat` only; `InitialClass.hL2in`/`hbddin` reach
  `α ∈ multiIndexLeDeg d ⌊P.m⌋` in `L²` but never pointwise. Blueprint §0.7, and this is the
  divergence disclosed on `MomentData`.
* `hf0sm` — smoothness of the equilibrium's velocity fibre. `InitialClass` carries the datum's
  through `hregin`; `EquilibriumClass` carries no analogue.
* `hf0mono`, `hinmono` — monotonicity of the two budgets, which is bookkeeping the collapse of
  `Limit/Existence/Budget.lean` consumes.

## Base time (GATE P20b-E branch (E-i))

Every window here is `Set.Icc (t0 - r) (t0 + r)` with `t0` the base time and `r` the **elapsed**
radius, exactly as `Limit.RegIterZero q0 S L t0 r c`. No absolute horizon `T` appears in this file:
`T` enters only inside the estimate constants, and consumers reach `|t| ≤ T` from window membership
through `Limit.abs_le_of_mem_window` at the call site (blueprint §2).

## Divergences from the blueprint's item text, disclosed

Item 21's `(0 ≤ q0)` hypothesis and item 22's are dropped: neither proof uses them
(`Limit.momentOf_zero` is unconditional and `FieldTrace.contDiff_iteratedCoordDerivX` needs no order
bound). Dropping an unused hypothesis strengthens the statement. Item 22's two conclusions are
landed as `Limit.RegIterHi.hfib` and `Limit.RegIterHi.aemeas`, as the blueprint asks, on top of a
named chart helper `Limit.continuous_momentOf_fibre` that carries the actual content.

## Interval and regime

Every `d`, every `q0`, every real base time `t0`, every real elapsed radius `r`. No `0 < ε` and no
`LDParameters` except in `Limit.momentData_of_classes`, which reads two classes stated at one.

## Source

`IntakeTex/P15_epsilon_limit_and_scattering_pedantic.tex`, `eq:reg-profile` — the class is a
construct of the existence proof and carries no source label. `MomentData` carries
`ass:P00-potential` (`eq:P00-equilibrium`) and `def:P00-Xast`; see its `alignment:` row.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ContDiff

noncomputable section

variable {d : ℕ}

/-! ## Chart helpers: from a smooth fibre on `X d` to statements on the velocity frequency -/

/-- **A fibre continuous in the `X d` chart is continuous on the velocity frequency.** The two
spaces are the same vector space under two norms, so this is one composition with `piLpCLE`.

Faithfulness: exact (helper). -/
theorem continuous_of_continuous_chart {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : Continuous (fun ζ : X d => f (xToEuclidean ζ))) : Continuous f := by
  have hcomp : Continuous
      (fun ξ : EuclideanSpace ℝ (Fin d) => f (xToEuclidean (euclideanToX ξ))) :=
    hf.comp (piLpCLE d).continuous
  have hfun : (fun ξ : EuclideanSpace ℝ (Fin d) => f (xToEuclidean (euclideanToX ξ))) = f := by
    funext ξ
    rw [xToEuclidean_euclideanToX]
  rwa [hfun] at hcomp

/-- **A fibre smooth in the `X d` chart is continuous on the velocity frequency.** The
`Continuous`-hypothesis form is `Limit.continuous_of_continuous_chart`; this is the shape that keeps
`MomentData`'s derived `hf0cont`/`hincont` projections one line each.

Faithfulness: exact (helper). -/
theorem continuous_of_contDiff_chart {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : ContDiff ℝ ∞ (fun ζ : X d => f (xToEuclidean ζ))) : Continuous f :=
  continuous_of_continuous_chart hf.continuous

/-- **A naming family's fibres are smooth at *every* multi-index as soon as they are at `0`.**

`IsVelocityMomentFamily` says `d_eta^beta` of the `alpha = 0` fibre *is* `i^{|beta|}` times the
`beta`-th fibre; `FieldTrace.contDiff_iteratedCoordDerivX` preserves `C^inf`, and the naming factor
is a nonzero constant, so it divides out.

This is what the graded closure table needs of the **equilibrium**: the background term at index
`beta` reads `gradVCoeff f0 beta`, which sees `f0 beta` and `f0 (beta - e_j)`, not only `f0 0`
(the landed order-`0` continuity lemma `Limit.continuousOn_regBg_time` is specialized to
`gradVCoeff f0 0` through `Limit.gradVCoeff_zero_apply` and has no general-`beta` counterpart —
blueprint risk R-A3).

Faithfulness: exact (helper). -/
theorem contDiff_of_isVelocityMomentFamily {a : (Fin d → ℕ) → MixedCoeffField d d}
    (hvel : IsVelocityMomentFamily a)
    (hsm : ∀ m : LatticeVec d, ContDiff ℝ ∞ (fun ζ : X d => a 0 m (xToEuclidean ζ)))
    (β : Fin d → ℕ) (m : LatticeVec d) :
    ContDiff ℝ ∞ (fun ζ : X d => a β m (xToEuclidean ζ)) := by
  have hX : ContDiff ℝ ∞
      (CoordSobolev.iteratedCoordDerivX β (fun ζ : X d => a 0 m (xToEuclidean ζ))) :=
    contDiff_iteratedCoordDerivX β (hsm m)
  rw [hvel β m] at hX
  have hI : (Complex.I ^ (∑ i, β i)) ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  have heq : (fun ζ : X d => a β m (xToEuclidean ζ))
      = fun ζ : X d => (Complex.I ^ (∑ i, β i))⁻¹
          * (Complex.I ^ (∑ i, β i) * a β m (xToEuclidean ζ)) := by
    funext ζ
    rw [← mul_assoc, inv_mul_cancel₀ hI, one_mul]
  rw [heq]
  exact contDiff_const.mul hX

/-- **Every moment fibre of a smooth field is continuous.**

`momentOf c t β k = (i^{|β|})⁻¹ · ∂_η^β (c t k)`, which on the `X d` chart is
`iteratedCoordDerivX β (c t k ∘ xToEuclidean)` (`Limit.euclidCoordDerivFamily_xToEuclidean`, by
`rfl`); `FieldTrace.contDiff_iteratedCoordDerivX` preserves `C^∞`, and a `C^∞` map is continuous.
The chart is crossed by composition, never by `rw` (`AGENTS.md`, the general-normed-space bullet).

This is the content of blueprint item 22; `Limit.RegIterHi.hfib` is its packaging.

Faithfulness: exact (helper). -/
theorem continuous_momentOf_fibre (c : ℝ → MixedCoeffField d d) (t : ℝ) (β : Fin d → ℕ)
    (k : LatticeVec d) (hsm : ContDiff ℝ ∞ (fun ζ : X d => c t k (xToEuclidean ζ))) :
    Continuous (momentOf c t β k) := by
  have hX : Continuous
      (CoordSobolev.iteratedCoordDerivX β (fun z : X d => c t k (xToEuclidean z))) :=
    (contDiff_iteratedCoordDerivX β hsm).continuous
  have hchart : (fun ξ : EuclideanSpace ℝ (Fin d) =>
        CoordSobolev.euclidCoordDerivFamily (fun ζ => c t k ζ) β ξ)
      = fun ξ : EuclideanSpace ℝ (Fin d) =>
          CoordSobolev.iteratedCoordDerivX β (fun z : X d => c t k (xToEuclidean z))
            (euclideanToX ξ) := by
    funext ξ
    have h := euclidCoordDerivFamily_xToEuclidean (fun ζ => c t k ζ) β (euclideanToX ξ)
    rw [xToEuclidean_euclideanToX] at h
    exact h
  have hfam : Continuous (fun ξ : EuclideanSpace ℝ (Fin d) =>
      CoordSobolev.euclidCoordDerivFamily (fun ζ => c t k ζ) β ξ) := by
    rw [hchart]
    exact hX.comp (piLpCLE d).continuous
  have heq : momentOf c t β k = fun η => (Complex.I ^ (∑ i, β i))⁻¹
      * CoordSobolev.euclidCoordDerivFamily (fun ζ => c t k ζ) β η := by
    funext η
    exact momentOf_apply c t β k η
  rw [heq]
  exact continuous_const.mul hfam

/-! ## Item 18 — the graded standing data -/

/-- **Blueprint item 18 — the standing data of the graded construction.**

Eight fields: for each of the equilibrium `f⁰` and the initial datum `f^in`, the naming predicate,
smoothness of the `α = 0` velocity fibre, an all-order pointwise envelope indexed by the **total**
order, and monotonicity of that envelope. See the module docstring for which two of the eight the
landed admissibility classes actually supply, and `Limit.momentData_of_classes` for the derivation
of the third.

The equilibrium's envelope sits at `q0 + 1`, one order above the solution's — the convention of the
landed `Limit.envBound_gradVCoeff_zero`, kept, because `gradVCoeff` spends exactly one order on the
factor `η_j` (blueprint §2).

Faithfulness: **weaker: the equilibrium's and the initial datum's all-order pointwise
velocity-moment envelopes are hypotheses of this development. The source states the equilibrium's as
the `L²` Gevrey bound `eq:P00-equilibrium`, for every velocity-moment order `N`, and the datum's as
membership in `X_*` (`def:P00-Xast`), which carries only the moments `|α| ≤ M`; the pointwise
all-order reading on the coefficient carrier is neither statement.** (GATE P20b-B.) -/
structure MomentData (d : ℕ) (q0 : ℝ) (Sf0 Sin : ℕ → ℝ)
    (f0 f_in : (Fin d → ℕ) → MixedCoeffField d d) : Prop where
  /-- `ass:P07-f0`: the equilibrium family names the velocity moments of `f̂⁰`. -/
  hf0vel : IsVelocityMomentFamily f0
  /-- Smoothness of the equilibrium's `α = 0` velocity fibre, in the `X d` chart. -/
  hf0sm : ∀ m : LatticeVec d, ContDiff ℝ ∞ (fun ζ : X d => f0 0 m (xToEuclidean ζ))
  /-- The equilibrium's all-order envelope, at `q0 + 1`, indexed by the total order. -/
  hf0env : ∀ α : Fin d → ℕ, EnvBound (q0 + 1) (Sf0 (∑ j, α j)) (f0 α)
  /-- Monotonicity of the equilibrium's budget. -/
  hf0mono : Monotone Sf0
  /-- `ass:P07-f0` for the initial datum. -/
  hinvel : IsVelocityMomentFamily f_in
  /-- Smoothness of the datum's `α = 0` velocity fibre, in the `X d` chart. -/
  hinsm : ∀ m : LatticeVec d, ContDiff ℝ ∞ (fun ζ : X d => f_in 0 m (xToEuclidean ζ))
  /-- The datum's all-order envelope, at `q0`, indexed by the total order. -/
  hinenv : ∀ α : Fin d → ℕ, EnvBound q0 (Sin (∑ j, α j)) (f_in α)
  /-- Monotonicity of the datum's budget. -/
  hinmono : Monotone Sin

namespace MomentData

variable {q0 : ℝ} {Sf0 Sin : ℕ → ℝ} {f0 f_in : (Fin d → ℕ) → MixedCoeffField d d}

/-- `∑ j, (0 : Fin d → ℕ) j = 0`, named because the four projections below all spend it. -/
theorem sum_zero_multiIndex (d : ℕ) : (∑ j, (0 : Fin d → ℕ) j) = 0 := by simp

/-- The equilibrium's envelope at order `0` — the field the landed `Limit.PicardSetup` asks for. -/
theorem hf0envZero (D : MomentData d q0 Sf0 Sin f0 f_in) : EnvBound (q0 + 1) (Sf0 0) (f0 0) := by
  have h := D.hf0env 0
  rwa [sum_zero_multiIndex d] at h

/-- The datum's envelope at order `0`. -/
theorem hinenvZero (D : MomentData d q0 Sf0 Sin f0 f_in) : EnvBound q0 (Sin 0) (f_in 0) := by
  have h := D.hinenv 0
  rwa [sum_zero_multiIndex d] at h

/-- **The equilibrium's budget is nonnegative at every order.**

Note the route: `hf0env` gives nonnegativity only at orders of the form `∑ j, α j`, which at `d = 0`
is *only* `0`. Monotonicity off the order-`0` value is what makes the statement hold at every `n` in
every dimension — the degenerate-parameter check of `run_acceleration.md` §8.4, at `d = 0`. -/
theorem sf0_nonneg (D : MomentData d q0 Sf0 Sin f0 f_in) (n : ℕ) : 0 ≤ Sf0 n :=
  le_trans D.hf0envZero.nonneg (D.hf0mono (Nat.zero_le n))

/-- The datum's budget is nonnegative at every order; see `Limit.MomentData.sf0_nonneg` for why
this goes through monotonicity rather than through `hinenv` directly. -/
theorem sin_nonneg (D : MomentData d q0 Sf0 Sin f0 f_in) (n : ℕ) : 0 ≤ Sin n :=
  le_trans D.hinenvZero.nonneg (D.hinmono (Nat.zero_le n))

/-- Continuity of the equilibrium's velocity fibres, from smoothness through the chart. -/
theorem hf0cont (D : MomentData d q0 Sf0 Sin f0 f_in) (m : LatticeVec d) :
    Continuous (f0 0 m) := continuous_of_contDiff_chart (D.hf0sm m)

/-- Continuity of the datum's velocity fibres, from smoothness through the chart. -/
theorem hincont (D : MomentData d q0 Sf0 Sin f0 f_in) (m : LatticeVec d) :
    Continuous (f_in 0 m) := continuous_of_contDiff_chart (D.hinsm m)

/-- **Smoothness of the equilibrium's fibre at *every* multi-index**, not only at `0`, from the
naming predicate. What the graded background term needs: `gradVCoeff f0 beta` reads `f0 beta` and
`f0 (beta - e_j)`. -/
theorem hf0smAll (D : MomentData d q0 Sf0 Sin f0 f_in) (β : Fin d → ℕ) (m : LatticeVec d) :
    ContDiff ℝ ∞ (fun ζ : X d => f0 β m (xToEuclidean ζ)) :=
  contDiff_of_isVelocityMomentFamily D.hf0vel D.hf0sm β m

/-- Smoothness of the datum's fibre at every multi-index; what the graded Duhamel identity needs of
the datum's own moments. -/
theorem hinsmAll (D : MomentData d q0 Sf0 Sin f0 f_in) (β : Fin d → ℕ) (m : LatticeVec d) :
    ContDiff ℝ ∞ (fun ζ : X d => f_in β m (xToEuclidean ζ)) :=
  contDiff_of_isVelocityMomentFamily D.hinvel D.hinsm β m

/-- Continuity of the equilibrium's fibre at every multi-index. -/
theorem hf0contAll (D : MomentData d q0 Sf0 Sin f0 f_in) (β : Fin d → ℕ) (m : LatticeVec d) :
    Continuous (f0 β m) := continuous_of_contDiff_chart (D.hf0smAll β m)

/-- Continuity of the datum's fibre at every multi-index. -/
theorem hincontAll (D : MomentData d q0 Sf0 Sin f0 f_in) (β : Fin d → ℕ) (m : LatticeVec d) :
    Continuous (f_in β m) := continuous_of_contDiff_chart (D.hinsmAll β m)

end MomentData

/-! ## Item 19 — what the landed classes supply, and what they do not -/

/-- **Blueprint item 19.** The landed admissibility classes plus the five hypotheses of GATE P20b-B
assemble `Limit.MomentData`. The only content is `hinsm`: `InitialClass.hregin` gives `ContDiff ℝ ∞`
of the datum's fibre **multiplied by the Gevrey weight**, and the weight is smooth
(`FieldTrace.contDiff_sobolevGevreyWeight`) and strictly positive
(`CylinderFourier.sobolevGevreyWeight_pos`), so it divides out —
`FieldTrace.contDiff_coeff_of_weightMul`.

**The item's purpose is as much documentary as constructive:** its hypothesis list is exactly the
set of facts the landed classes do *not* give, and the module docstring itemizes them.

Faithfulness: exact, given `Limit.MomentData`'s disclosed divergence. -/
theorem momentData_of_classes {P : LDParameters d} {W : LatticeVec d → ℂ} {C_W q0 : ℝ}
    {Sf0 Sin : ℕ → ℝ} {f0 f_in : (Fin d → ℕ) → MixedCoeffField d d}
    (EC : EquilibriumClass P W C_W f0) {lam' : ℝ} (IC : InitialClassAt P lam' f_in)
    (hf0env : ∀ α : Fin d → ℕ, EnvBound (q0 + 1) (Sf0 (∑ j, α j)) (f0 α))
    (hinenv : ∀ α : Fin d → ℕ, EnvBound q0 (Sin (∑ j, α j)) (f_in α))
    (hf0sm : ∀ m : LatticeVec d, ContDiff ℝ ∞ (fun ζ : X d => f0 0 m (xToEuclidean ζ)))
    (hf0mono : Monotone Sf0) (hinmono : Monotone Sin) :
    MomentData d q0 Sf0 Sin f0 f_in where
  hf0vel := EC.hf0vel
  hf0sm := hf0sm
  hf0env := hf0env
  hf0mono := hf0mono
  hinvel := IC.hvelin
  hinsm := IC.hsmin
  hinenv := hinenv
  hinmono := hinmono

/-! ## Items 20–22 — the graded iterate class -/

/-- **Blueprint item 20 — the graded iterate class, on the window `[t0 − r, t0 + r]`.**

The landed `Limit.RegIterZero`'s three window spellings, with `S` and `L` graded by the **total**
order and `hsm` prepended. `hfib` is absent as a field and derived as
`Limit.RegIterHi.hfib`; see the module docstring for why `hsm` is the field that makes the hierarchy
possible at all.

Faithfulness: exact (a definition; no source label). -/
structure RegIterHi (q0 : ℝ) (S L : ℕ → ℝ) (t0 r : ℝ) (c : ℝ → MixedCoeffField d d) : Prop where
  /-- **The new field.** Smoothness of every velocity fibre, at every time in the window — without
  it there is no `∂_η^β` of the fibre to bound. -/
  hsm : ∀ t ∈ Set.Icc (t0 - r) (t0 + r), ∀ k : LatticeVec d,
    ContDiff ℝ ∞ (fun ζ : X d => c t k (xToEuclidean ζ))
  /-- The pointwise weighted envelope of every moment, uniform on the window, at the budget read at
  the total order. -/
  henv : ∀ t ∈ Set.Icc (t0 - r) (t0 + r), ∀ β : Fin d → ℕ,
    EnvBound q0 (S (∑ j, β j)) (momentOf c t β)
  /-- Lipschitz continuity in time of every moment, uniform in the frequency. -/
  hlip : ∀ t ∈ Set.Icc (t0 - r) (t0 + r), ∀ t' ∈ Set.Icc (t0 - r) (t0 + r), ∀ β : Fin d → ℕ,
    EnvBound q0 (L (∑ j, β j) * |t - t'|)
      (fun k η => momentOf c t β k η - momentOf c t' β k η)

namespace RegIterHi

variable {q0 : ℝ} {S L : ℕ → ℝ} {t0 r : ℝ} {c : ℝ → MixedCoeffField d d}

/-- **Blueprint item 22 — `hfib`, derived rather than assumed.** A smooth fibre has continuous
derivatives of every order, so `hsm` already contains the order-`0` class's third field at every
index. -/
theorem hfib (h : RegIterHi q0 S L t0 r c) {t : ℝ} (ht : t ∈ Set.Icc (t0 - r) (t0 + r))
    (β : Fin d → ℕ) (k : LatticeVec d) : Continuous (momentOf c t β k) :=
  continuous_momentOf_fibre c t β k (h.hsm t ht k)

/-- Measurability of every moment fibre, from `Limit.RegIterHi.hfib`. This is all the measurability
the envelope calculus asks for. -/
theorem aemeas (h : RegIterHi q0 S L t0 r c) {t : ℝ} (ht : t ∈ Set.Icc (t0 - r) (t0 + r))
    (β : Fin d → ℕ) (k : LatticeVec d) :
    AEStronglyMeasurable (momentOf c t β k) (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  (h.hfib ht β k).aestronglyMeasurable

/-- The graded time-Lipschitz field, read pointwise — the index-`β` counterpart of
`Limit.RegIterZero.norm_sub_le`. -/
theorem norm_sub_le (h : RegIterHi q0 S L t0 r c) (hq0 : 0 ≤ q0) (β : Fin d → ℕ) {t t' : ℝ}
    (ht : t ∈ Set.Icc (t0 - r) (t0 + r)) (ht' : t' ∈ Set.Icc (t0 - r) (t0 + r))
    (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    ‖momentOf c t β k η - momentOf c t' β k η‖ ≤ L (∑ j, β j) * |t - t'| :=
  (h.hlip t ht t' ht' β).norm_le hq0 k η

/-- **The graded joint-continuity decomposition** — `Limit.RegIterZero.continuousOn_comp` at index
`β`, verbatim. `hlip` plus the derived `hfib` make `s ↦ (momentOf c s β) (k, φ(s))` continuous on
the window for **any** continuous frequency path `φ`, which is exactly the shape the shear's shifted
argument `η − s·ℓ` and the density trace's argument `s·ℓ` present.

This is the reason `hlip` is a field of `Limit.RegIterHi`: it is the input to the per-order
time-continuity of the Duhamel integrand (blueprint item 23, risk R-A3), where the order-`0`
development spends `RegIterZero.continuousOn_comp`.

Faithfulness: exact. -/
theorem continuousOn_comp (h : RegIterHi q0 S L t0 r c) (hq0 : 0 ≤ q0) (β : Fin d → ℕ)
    (k : LatticeVec d) {φ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hφ : ContinuousOn φ (Set.Icc (t0 - r) (t0 + r))) :
    ContinuousOn (fun s => momentOf c s β k (φ s)) (Set.Icc (t0 - r) (t0 + r)) := by
  intro s₀ hs₀
  have hbase : Filter.Tendsto (fun s => momentOf c s₀ β k (φ s))
      (nhdsWithin s₀ (Set.Icc (t0 - r) (t0 + r))) (nhds (momentOf c s₀ β k (φ s₀))) :=
    ((h.hfib hs₀ β k).continuousAt).tendsto.comp (hφ s₀ hs₀)
  have hdiffb : ∀ᶠ s in nhdsWithin s₀ (Set.Icc (t0 - r) (t0 + r)),
      ‖momentOf c s β k (φ s) - momentOf c s₀ β k (φ s)‖ ≤ L (∑ j, β j) * |s - s₀| := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact h.norm_sub_le hq0 β hs hs₀ k (φ s)
  have hzero : Filter.Tendsto (fun s : ℝ => L (∑ j, β j) * |s - s₀|)
      (nhdsWithin s₀ (Set.Icc (t0 - r) (t0 + r))) (nhds 0) := by
    have hcont : Filter.Tendsto (fun s : ℝ => L (∑ j, β j) * |s - s₀|) (nhds s₀)
        (nhds (L (∑ j, β j) * |s₀ - s₀|)) :=
      (continuous_const.mul ((continuous_id.sub continuous_const).abs)).continuousAt
    simpa using hcont.mono_left nhdsWithin_le_nhds
  have hdiff : Filter.Tendsto (fun s => momentOf c s β k (φ s) - momentOf c s₀ β k (φ s))
      (nhdsWithin s₀ (Set.Icc (t0 - r) (t0 + r))) (nhds 0) :=
    squeeze_zero_norm' hdiffb hzero
  have hsum := hdiff.add hbase
  rw [zero_add] at hsum
  refine (hsum.congr ?_)
  intro s
  ring

/-- **Blueprint item 21 — the graded class restricts to the landed order-`0` class.**

A projection, not a proof: at `β = 0` the graded `henv`/`hlip` are the order-`0` fields after
`Limit.momentOf_zero` and `∑ j, (0 : Fin d → ℕ) j = 0`, and `hfib` is item 22 at `β = 0`. This is
what lets every landed order-`0` result be applied to a graded iterate without restating it.

Faithfulness: exact. -/
theorem toRegIterZero (h : RegIterHi q0 S L t0 r c) : RegIterZero q0 (S 0) (L 0) t0 r c := by
  refine ⟨fun t ht => ?_, fun t ht t' ht' => ?_, fun t ht k => ?_⟩
  · have henv := h.henv t ht 0
    rw [MomentData.sum_zero_multiIndex d, momentOf_zero] at henv
    exact henv
  · have hlip := h.hlip t ht t' ht' 0
    rw [MomentData.sum_zero_multiIndex d] at hlip
    intro k η
    have hval : (c t - c t') k η = momentOf c t 0 k η - momentOf c t' 0 k η := by
      rw [momentOf_zero, momentOf_zero]
      rfl
    rw [hval]
    exact hlip k η
  · have hcont := h.hfib ht 0 k
    rwa [momentOf_zero] at hcont

end RegIterHi

end

end Limit

end LandauDamping
