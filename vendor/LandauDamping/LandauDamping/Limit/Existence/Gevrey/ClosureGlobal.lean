import LandauDamping.Limit.Existence.Gevrey.FieldsGlobal
import LandauDamping.Limit.Existence.ContinuationHi

/-!
# P20b Tier 3 — the Gevrey envelope of the graded exhausting family

Blueprint items T3-1 through T3-6 of
`_formalization/p20b_gevrey_exhausting_family.blueprint.md`. This file is the unconditional sibling
of `Gevrey/Closure.lean`: it re-states that file's two a-posteriori Gevrey estimates at **flat**
hypotheses instead of at a `Limit.PicardSetupHi`, and then runs them on the graded exhausting family
that `Limit.exists_family_regProfileHiSolution` constructs, all the way to the glued global field.

## The structural point: there is no stitch and no induction here

Tier 2 (`Limit/Existence/ExtendHi.lean`, `ContinuationHi.lean`) had to build the family step by
step, because the *polynomial* class is produced by a Picard contraction that only closes on a
window of radius `r ≤ 1`. **The Gevrey envelope is not produced by a contraction at all.**
`Limit.gevBound_regProfileRhs` (`Gevrey/Terms.lean`) takes the solution only through *polynomial*
envelopes; its single Gevrey input is the **equilibrium** gradient's, which is fixed data. So the
estimate is an affine triangle-inequality read-off along the Duhamel identity,

    Gev_{λ'}(a_α(t)) ≤ Gev_{λ'}(g^in_α) + |t − t0| · sup_{u ∈ Ι(t0,t)} Gev_{λ'}(RHS(u)) ,

valid on **whatever interval the Duhamel identity is given on**. Tier 2's family already carries a
Duhamel identity based at `0` on the whole of `[−n, n]` (`ContinuationHi.lean`'s fifth conjunct),
not on a radius-`r` window, so the estimate applies in one shot at `t0 := 0`, `T := n`, per family
member. Nothing in this file re-glues a Gevrey bound, and nothing needs a Gevrey restart datum at a
junction.

## What each item is

* `Limit.gevBound_regProfileRhs_of_envBound` (T3-1) — the landed
  `Limit.gevBound_regProfileRhs_momentOf` with its `PicardSetupHi` replaced by the flat data
  `hε/hq0/hCW/hgam/hW`, a budget `B` with `Monotone B` and `0 ≤ B n`, a free polynomial envelope
  `hb`, and `|u| ≤ T` supplied directly rather than read off a window.
* `Limit.gevBound_momentOf_of_duhamel` (T3-2) — the landed
  `Limit.gevBound_momentOf_picardLimitZero` with the datum's Gevrey envelope and the Duhamel
  identity freed into hypotheses, and its window replaced by an arbitrary `Set.OrdConnected`
  interval `J` containing the base point. The abstraction is what lets one statement serve both the
  local window `[t0 − r, t0 + r]` and the family window `[−n, n]`.
* `Limit.gevBound_momentOf_family` (T3-3) — T3-2 at `J := Set.Icc (-(n:ℝ)) n`, `t0 := 0`,
  `T := (n:ℝ)`, on Tier 2's family.
* `Limit.gevFamilyConst` / `gevFamilyConst_nonneg` (T3-4) — the order-uniform constant, a
  `Finset.sum` of nonnegatives over the truncated range.
* `Limit.gevBound_momentOf_family_uniform` (T3-5) — T3-3 with the order-graded constant replaced by
  T3-4's sum, because `Limit.S3RegX_gevrey_of_gevBound` needs **one** constant for all
  `α ∈ multiIndexLeDeg d ⌊Pp.m⌋` (its own constant carries a cardinality factor over that range).
  The other two consumers, `Limit.integrable_gevrey_of_gevBound` and
  `Limit.weightedCoeffSq_gevrey_of_gevBound_ne_top`, do not — that asymmetry is documented at
  `Gevrey/Fields.lean` and is inherited, not introduced.
* `Limit.gevBound_momentOf_glue` (T3-6) — the same bound at the glued global field, at the radius
  `Limit.gevUpgradeRadius Pp tau` the three consumers actually use. Three lines, because
  `Limit.momentOf_glue` is definitional.

## Constants, and what they are uniform in

The constant delivered by T3-5/T3-6 is an explicit **function of time** (and, through `T := (n:ℝ)`,
of the horizon), bound outside the three things it must be uniform in: the order `α`, the mode `k`
and the frequency `η`. There is no `∀ x, ∃ C` anywhere in this file. Growth in `|t|` and in the
absolute horizon is what the mathematics says — this is a regularity-**propagation** statement, not
a decay statement — and it is what the consumers accept, since each binds its constant implicitly
and is invoked at a single fixed time.

## The radius

Every statement here is proved at **every** `0 ≤ lam' < Pp.lam1` and committed to none, exactly as
`Gevrey/Closure.lean` does; only T3-6 instantiates, at `Limit.gevUpgradeRadius Pp tau =
(3·Pp.lam1 + lam Pp tau)/4`. The full radius `Pp.lam1` is **unattainable**: the background term
needs the equilibrium gradient's Gevrey envelope, and `Limit.gradVCoeff` carries a degree-one factor
`η_j` that a `Limit.GevBound` has no polynomial order to spend on, so it is paid for with radius at
the explicit cost `((1/s)/(λ₁ − λ'))^{1/s}e^{−1/s}` (`Limit.gevGradConst`, junk at `λ' = λ₁`). This
narrowing is pre-approved and recorded on `DEC-P20b-gevrey-gradient-radius`; §1.3 of the Tier-3
blueprint establishes that `gevUpgradeRadius Pp tau` is exactly the radius every consumer uses, so
it costs nothing downstream.

## Interval and regime

Every `d`; every `0 < ε`, `0 ≤ q0`, `C_W > 0`, `γ ≥ 1`; the truncated multi-index range
`multiIndexLeDeg d ⌊Pp.m⌋` on which `Limit.GevData` states the data's envelopes; the Gevrey exponent
is `Pp.s`, which `LDParameters` pins to `(1/3, 1]`. T3-1 and T3-2 carry no base time and no
window — an arbitrary `T` with `|u| ≤ T`, and an arbitrary `Set.OrdConnected` set. T3-3/T3-5 are on
each family member's own horizon `Set.Icc (-(n:ℝ)) n`; T3-6 is at every `tau ≥ 0`, where
`LandauDamping.lam_lt_lam1` holds.

## Inherited conditionality

`Limit.GevData d Pp Gf0 Gin f0 f_in` is an input here, exactly as it is to every landed Part-B
theorem. Its own disclosed narrowing — the datum's Gevrey envelope is assumed **mode-uniform**,
while `Limit.InitialClass.hbddin` supplies it only mode by mode (`Gevrey/Envelope.lean`, item 44) —
transfers verbatim to everything in this file. It is a statement about the equilibrium and the
datum, not about the constructed solution.

## Source

`IntakeTex/P15_epsilon_limit_and_scattering_pedantic.tex`, `eq:reg-profile` / `def:P15-eqn`, at
every truncated velocity moment; `IntakeTex/P10_density_volterra_reduction_pedantic.tex`,
`eq:P10-D-duhamel`, for the Duhamel identity Tier 2's family carries.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

noncomputable section

variable {d : ℕ}

/-! ## T3-1 — the Duhamel integrand's Gevrey envelope, off flat polynomial envelopes -/

/-- **T3-1 — the Duhamel integrand's Gevrey envelope at order `α`, off flat data.**

The de-bundled form of the landed `Limit.gevBound_regProfileRhs_momentOf`: same proposition,
strictly weaker hypotheses. The `Limit.PicardSetupHi` disappears entirely, its five uses becoming
the flat
`hε`/`hq0`/`hCW`/`hgam`/`hW`, the budget's `Monotone`/nonnegativity/`B 0` facts becoming `hBmono`,
`hBnn` and `hb` at the zero multi-index, and window membership becoming the direct `|u| ≤ T`.

**The solution's own Gevrey envelope is not an input.** `b` enters only through the *polynomial*
envelope `hb`; the only Gevrey input is `hg`, the equilibrium gradient's, supplied by
`Limit.gevBound_gradVCoeff_total` off `GD.hf0gev` — the fixed equilibrium, never the solution. That
is what makes the whole Tier-3 chain affine rather than a fixed point.

Interval and regime: every `d`, every `0 ≤ lam' < Pp.lam1`, every `u` with `|u| ≤ T` (no base time,
no window), the truncated range `multiIndexLeDeg d ⌊Pp.m⌋`.

Faithfulness: exact (helper — the de-bundled form of the landed
`Limit.gevBound_regProfileRhs_momentOf`; same proposition, weaker hypotheses). -/
theorem gevBound_regProfileRhs_of_envBound {ε q0 T C_W gamma : ℝ} {B : ℕ → ℝ}
    {W : LatticeVec d → ℂ} {f0 : (Fin d → ℕ) → MixedCoeffField d d}
    {Pp : LDParameters d} {Gf0 Gin : ℝ} {f_in : (Fin d → ℕ) → MixedCoeffField d d}
    (hε : 0 < ε) (hq0 : 0 ≤ q0) (hCW : 0 < C_W) (hgam : 1 ≤ gamma)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (GD : GevData d Pp Gf0 Gin f0 f_in)
    (hBmono : Monotone B) (hBnn : ∀ n : ℕ, 0 ≤ B n)
    {lam' : ℝ} (hlam0 : 0 ≤ lam') (hlt : lam' < Pp.lam1)
    {b : (Fin d → ℕ) → MixedCoeffField d d}
    (hb : ∀ β : Fin d → ℕ, EnvBound q0 (B (∑ i, β i)) (b β))
    {u : ℝ} (huT : |u| ≤ T) {α : Fin d → ℕ}
    (hα : α ∈ multiIndexLeDeg d (Nat.floor Pp.m)) :
    GevBound lam' Pp.s
      (gevRhsConst d hε lam' Pp.s T C_W (B 0)
        (gevGradConst Pp.s Pp.lam1 lam' (∑ i, α i) Gf0) B α)
      (regProfileRhs ε W f0 u b α) := by
  have hs0 : (0 : ℝ) < Pp.s := by
    have h1 := Pp.hs_lo
    have h2 := Pp.hs
    linarith
  have hb0 : EnvBound q0 (B 0) (b 0) := by
    have h := hb 0
    rw [MomentData.sum_zero_multiIndex d] at h
    exact h
  have hR0 : ∀ γ : Fin d → ℕ,
      0 ≤ Nonlinear.GammaConst d (∑ j, γ j) * B ((∑ j, γ j) - 1) := fun γ =>
    mul_nonneg (le_trans zero_le_one (Nonlinear.one_le_GammaConst d _)) (hBnn _)
  have hR : ∀ (γ : Fin d → ℕ) (i : Fin d), γ i ≠ 0 →
      sepsMomentEnv d (γ - Pi.single i 1) (fun δ => B (∑ j, δ j))
        ≤ Nonlinear.GammaConst d (∑ j, γ j) * B ((∑ j, γ j) - 1) := fun γ i hi =>
    sepsMomentEnv_sub_single_le d hBmono hBnn γ i hi
  have hg : ∀ j : Fin d,
      GevBound lam' Pp.s (gevGradConst Pp.s Pp.lam1 lam' (∑ i, α i) Gf0)
        (gradVCoeff f0 α j) := fun j => gevBound_gradVCoeff_total GD hlt hα j
  have hmain := gevBound_regProfileRhs (d := d) (ε := ε) (lam := lam') (s := Pp.s) (q0 := q0)
    (S0 := B 0) (G := gevGradConst Pp.s Pp.lam1 lam' (∑ i, α i) Gf0) (C_W := C_W)
    (gamma := gamma) (t := u) (T := T) hε hs0 (s_le_one Pp) hlam0 hq0 huT hCW hgam W hW
    (S := fun δ => B (∑ j, δ j))
    (R := fun γ => Nonlinear.GammaConst d (∑ j, γ j) * B ((∑ j, γ j) - 1))
    (b := b) hb hb0 hR0 hR α hg
  rw [gevRhsConst]
  exact hmain

/-! ## T3-2 — the a-posteriori upgrade at a free base time and a free interval -/

/-- **T3-2 — the Gevrey read-off of a hypothesized Duhamel identity**, at an arbitrary base time
`t0` and on an arbitrary order-connected set `J`:

    e^{λ'⟨k,η⟩^{s}}‖a_α(t,k,η)‖ ≤ G_d + |t − t0|·C_gev(T, α) .

The landed `Limit.gevBound_momentOf_picardLimitZero` with two hypotheses freed: the datum's Gevrey
envelope is `hin` rather than `GD.hingev` dropped to the working radius, and the Duhamel identity is
`hduh` rather than `Limit.momentOf_picardLimitZero_duhamel`. `J` replaces that theorem's window
`Set.Icc (t0 − r) (t0 + r)` so that one statement serves both it and Tier 2's family window
`Set.Icc (-(n:ℝ)) n`; `Set.OrdConnected.uIoc_subset` is what turns `t0, t ∈ J` into
`Set.uIoc t0 t ⊆ J`.

**Affine in the elapsed time, no fixed point, no smallness.** `C_gev` is an absolute-horizon
constant and the factor multiplying it is the elapsed `|t − t0|`, not the absolute `|t|`; coarsening
the two would still be true and would make a restart at a far base time inherit a constant growing
with the absolute horizon rather than with its own window.

⚠ **Radius: `lam'`, not `Pp.lam1`** — quantified over every `0 ≤ lam' < Pp.lam1` rather than
committed to one value, exactly as the landed original. See the module docstring and
`DEC-P20b-gevrey-gradient-radius`.

Interval and regime: every `d`, every base time `t0 ∈ J`, every `J` with `Set.OrdConnected J` and
`|u| ≤ T` on `J`, every `0 ≤ lam' < Pp.lam1`, the truncated range `multiIndexLeDeg d ⌊Pp.m⌋`.

Faithfulness: exact — `eq:P10-D-duhamel`'s Gevrey read-off at order `α`, on the interval the Duhamel
identity is given on; the same proposition as the landed
`Limit.gevBound_momentOf_picardLimitZero`, at a free field rather than at `picardLimitZero`. -/
theorem gevBound_momentOf_of_duhamel {ε q0 t0 T C_W gamma Gd : ℝ} {B : ℕ → ℝ}
    {W : LatticeVec d → ℂ} {f0 g_in : (Fin d → ℕ) → MixedCoeffField d d}
    {Pp : LDParameters d} {Gf0 Gin : ℝ} {f_in : (Fin d → ℕ) → MixedCoeffField d d}
    (hε : 0 < ε) (hq0 : 0 ≤ q0) (hCW : 0 < C_W) (hgam : 1 ≤ gamma)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (GD : GevData d Pp Gf0 Gin f0 f_in)
    (hBmono : Monotone B) (hBnn : ∀ n : ℕ, 0 ≤ B n)
    {lam' : ℝ} (hlam0 : 0 ≤ lam') (hlt : lam' < Pp.lam1)
    {J : Set ℝ} (hJT : ∀ u ∈ J, |u| ≤ T) (ht0J : t0 ∈ J) (hJconv : J.OrdConnected)
    {c : ℝ → MixedCoeffField d d}
    (henv : ∀ u ∈ J, ∀ β : Fin d → ℕ, EnvBound q0 (B (∑ i, β i)) (momentOf c u β))
    {α : Fin d → ℕ} (hα : α ∈ multiIndexLeDeg d (Nat.floor Pp.m))
    (hin : GevBound lam' Pp.s Gd (g_in α))
    {t : ℝ} (htJ : t ∈ J)
    (hduh : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      momentOf c t α k η
        = g_in α k η + ∫ u in t0..t, regProfileRhs ε W f0 u (momentOf c u) α k η) :
    GevBound lam' Pp.s
      (Gd + |t - t0| * gevRhsConst d hε lam' Pp.s T C_W (B 0)
        (gevGradConst Pp.s Pp.lam1 lam' (∑ i, α i) Gf0) B α)
      (momentOf c t α) := by
  -- the integrand's Gevrey envelope, uniform on the integration range
  have hbound : ∀ u ∈ Set.uIoc t0 t,
      GevBound lam' Pp.s
        (gevRhsConst d hε lam' Pp.s T C_W (B 0)
          (gevGradConst Pp.s Pp.lam1 lam' (∑ i, α i) Gf0) B α)
        (regProfileRhs ε W f0 u (momentOf c u) α) := by
    intro u hu
    have huJ : u ∈ J := hJconv.uIoc_subset ht0J htJ hu
    exact gevBound_regProfileRhs_of_envBound hε hq0 hCW hgam hW GD hBmono hBnn hlam0 hlt
      (henv u huJ) (hJT u huJ) hα
  intro k η
  have hI := gevBound_intervalIntegral
    (F := fun u => regProfileRhs ε W f0 u (momentOf c u) α) hbound k η
  have hw0 : (0 : ℝ) ≤ Real.exp (lam' * mixedBracket k η ^ Pp.s) := (Real.exp_pos _).le
  rw [hduh k η]
  calc Real.exp (lam' * mixedBracket k η ^ Pp.s)
        * ‖g_in α k η + ∫ u in t0..t, regProfileRhs ε W f0 u (momentOf c u) α k η‖
      ≤ Real.exp (lam' * mixedBracket k η ^ Pp.s) * ‖g_in α k η‖
          + Real.exp (lam' * mixedBracket k η ^ Pp.s)
            * ‖∫ u in t0..t, regProfileRhs ε W f0 u (momentOf c u) α k η‖ := by
        have hnorm := norm_add_le (g_in α k η)
          (∫ u in t0..t, regProfileRhs ε W f0 u (momentOf c u) α k η)
        nlinarith [hw0, hnorm]
    _ ≤ Gd + |t - t0| * gevRhsConst d hε lam' Pp.s T C_W (B 0)
          (gevGradConst Pp.s Pp.lam1 lam' (∑ i, α i) Gf0) B α := by
        have h2 : Real.exp (lam' * mixedBracket k η ^ Pp.s)
            * ‖∫ u in t0..t, regProfileRhs ε W f0 u (momentOf c u) α k η‖
            ≤ |t - t0| * gevRhsConst d hε lam' Pp.s T C_W (B 0)
                (gevGradConst Pp.s Pp.lam1 lam' (∑ i, α i) Gf0) B α := by
          linarith [hI]
        have h1 := hin k η
        linarith

/-! ## T3-3 — the exhausting family's Gevrey envelope -/

/-- **T3-3 — every member of the graded exhausting family carries a Gevrey envelope on its own
horizon, at every truncated order.**

T3-2 at `J := Set.Icc (-(n:ℝ)) n`, `t0 := 0`, `T := (n:ℝ)`, `g_in := f_in`, `Gd := Gin`. The two
hypotheses `hfenv` and `hfduh` are the second and fifth conjuncts of
`Limit.exists_family_regProfileHiSolution`, verbatim — the decisive one being that the family's
Duhamel identity is based at `0` and holds on **all** of `[−n, n]`, not on a radius-`r` window,
which is what removes the entire Tier-2 construction pattern from this layer.

The datum's Gevrey envelope enters as `GD.hingev` dropped from `Pp.lam1` to the working radius by
`Limit.GevBound.mono_radius`, which is the same step the landed
`Limit.gevBound_momentOf_picardLimitZero` performs.

Interval and regime: every horizon `n : ℕ` and every `t ∈ Set.Icc (-(n:ℝ)) n`; every
`0 ≤ lam' < Pp.lam1`; the truncated range `multiIndexLeDeg d ⌊Pp.m⌋`.

Faithfulness: exact — `eq:P10-D-duhamel`'s Gevrey read-off at every truncated order, on each family
member's own horizon. -/
theorem gevBound_momentOf_family {ε q0 C_W gamma : ℝ} {B Sf0 : ℕ → ℝ}
    {W : LatticeVec d → ℂ} {f0 f_in : (Fin d → ℕ) → MixedCoeffField d d}
    {Pp : LDParameters d} {Gf0 Gin : ℝ}
    (hε : 0 < ε) (hq0 : 0 ≤ q0) (hCW : 0 < C_W) (hgam : 1 ≤ gamma)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (D : MomentData d q0 Sf0 B f0 f_in) (GD : GevData d Pp Gf0 Gin f0 f_in)
    {lam' : ℝ} (hlam0 : 0 ≤ lam') (hlt : lam' < Pp.lam1)
    {c : ℕ → ℝ → MixedCoeffField d d}
    (hfenv : ∀ n : ℕ, ∀ t ∈ Set.Icc (-(n : ℝ)) (n : ℝ), ∀ β : Fin d → ℕ,
      EnvBound q0 (B (∑ i, β i)) (momentOf (c n) t β))
    (hfduh : ∀ n : ℕ, ∀ t ∈ Set.Icc (-(n : ℝ)) (n : ℝ), ∀ β : Fin d → ℕ, ∀ (k : LatticeVec d)
        (η : EuclideanSpace ℝ (Fin d)),
      momentOf (c n) t β k η
        = f_in β k η + ∫ s in (0 : ℝ)..t, regProfileRhs ε W f0 s (momentOf (c n) s) β k η)
    (n : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (-(n : ℝ)) (n : ℝ)) {α : Fin d → ℕ}
    (hα : α ∈ multiIndexLeDeg d (Nat.floor Pp.m)) :
    GevBound lam' Pp.s
      (Gin + |t| * gevRhsConst d hε lam' Pp.s (n : ℝ) C_W (B 0)
        (gevGradConst Pp.s Pp.lam1 lam' (∑ i, α i) Gf0) B α)
      (momentOf (c n) t α) := by
  have hs0 : (0 : ℝ) < Pp.s := by
    have h1 := Pp.hs_lo
    have h2 := Pp.hs
    linarith
  -- the datum's Gevrey envelope, dropped from `λ₁` to the working radius
  have hin : GevBound lam' Pp.s Gin (f_in α) :=
    (GD.hingev α hα).mono_radius hlt.le hs0.le
  have ht0J : (0 : ℝ) ∈ Set.Icc (-(n : ℝ)) (n : ℝ) :=
    ⟨neg_nonpos.mpr (Nat.cast_nonneg n), Nat.cast_nonneg n⟩
  have hJT : ∀ u ∈ Set.Icc (-(n : ℝ)) (n : ℝ), |u| ≤ (n : ℝ) := fun u hu => abs_le.mpr hu
  have hmain := gevBound_momentOf_of_duhamel (t0 := 0) (T := (n : ℝ)) (Gd := Gin) (g_in := f_in)
    (c := c n) hε hq0 hCW hgam hW GD D.hinmono D.sin_nonneg hlam0 hlt hJT ht0J
    Set.ordConnected_Icc (hfenv n) hα hin ht (hfduh n t ht α)
  rw [sub_zero] at hmain
  exact hmain

/-! ## T3-4 — the order-uniform constant -/

/-- **The order-uniform Gevrey constant of the exhausting family**, at radius `lam'`, absolute
horizon `T` and time `t`:

    Ĝ(t) = Σ_{|α| ≤ ⌊m⌋} (G_in + |t|·C_gev(T, α)) .

`Limit.S3RegX_gevrey_of_gevBound` needs **one** constant for every `α` in the truncated range,
because its own constant carries a `#{|α| ≤ ⌊m⌋}` factor; the range is a `Finset`, so a sum of
nonnegatives dominates each summand and uniformizing is bookkeeping rather than analysis.

The constant is a function of `t` (and of `T`), bound outside `α`, `k` and `η` — the three things it
must be uniform in. -/
def gevFamilyConst (d : ℕ) {ε : ℝ} (hε : 0 < ε) (Pp : LDParameters d)
    (lam' T C_W S0 Gf0 Gin t : ℝ) (B : ℕ → ℝ) : ℝ :=
  ∑ α ∈ multiIndexLeDeg d (Nat.floor Pp.m),
    (Gin + |t| * gevRhsConst d hε lam' Pp.s T C_W S0
      (gevGradConst Pp.s Pp.lam1 lam' (∑ i, α i) Gf0) B α)

theorem gevFamilyConst_nonneg (d : ℕ) {ε : ℝ} (hε : 0 < ε) {Pp : LDParameters d}
    {lam' T C_W S0 Gf0 Gin t : ℝ} {B : ℕ → ℝ} (hT : 0 ≤ T) (hCW : 0 ≤ C_W) (hS0 : 0 ≤ S0)
    (hGf0 : 0 ≤ Gf0) (hGin : 0 ≤ Gin) (hs : 0 < Pp.s) (hlt : lam' < Pp.lam1)
    (hB : ∀ n, 0 ≤ B n) : 0 ≤ gevFamilyConst d hε Pp lam' T C_W S0 Gf0 Gin t B := by
  rw [gevFamilyConst]
  refine Finset.sum_nonneg fun α _ => ?_
  have hgrad : (0 : ℝ) ≤ gevGradConst Pp.s Pp.lam1 lam' (∑ i, α i) Gf0 :=
    gevGradConst_nonneg hs hlt hGf0 _
  have hrhs : (0 : ℝ) ≤ gevRhsConst d hε lam' Pp.s T C_W S0
      (gevGradConst Pp.s Pp.lam1 lam' (∑ i, α i) Gf0) B α :=
    gevRhsConst_nonneg d hε hT hCW hS0 hgrad hB α
  have habs : (0 : ℝ) ≤ |t| := abs_nonneg t
  have := mul_nonneg habs hrhs
  linarith

/-! ## T3-5 — the family's Gevrey envelope, uniform in the order -/

/-- **T3-5 — T3-3 with one constant for every truncated order.**

T3-3 at `α`, then `Limit.GevBound.mono` against `Finset.single_le_sum`: every summand of
`Limit.gevFamilyConst` is nonnegative, so the `α`-th one is at most the sum.

Only `Limit.S3RegX_gevrey_of_gevBound` needs this uniformization;
`Limit.integrable_gevrey_of_gevBound` and `Limit.weightedCoeffSq_gevrey_of_gevBound_ne_top` are
happy with T3-3's order-graded constant. The asymmetry is documented at `Gevrey/Fields.lean` and is
inherited from item 50's constant being `α`-graded, not introduced here.

Faithfulness: exact (helper). -/
theorem gevBound_momentOf_family_uniform {ε q0 C_W gamma : ℝ} {B Sf0 : ℕ → ℝ}
    {W : LatticeVec d → ℂ} {f0 f_in : (Fin d → ℕ) → MixedCoeffField d d}
    {Pp : LDParameters d} {Gf0 Gin : ℝ}
    (hε : 0 < ε) (hq0 : 0 ≤ q0) (hCW : 0 < C_W) (hgam : 1 ≤ gamma)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (D : MomentData d q0 Sf0 B f0 f_in) (GD : GevData d Pp Gf0 Gin f0 f_in)
    {lam' : ℝ} (hlam0 : 0 ≤ lam') (hlt : lam' < Pp.lam1)
    {c : ℕ → ℝ → MixedCoeffField d d}
    (hfenv : ∀ n : ℕ, ∀ t ∈ Set.Icc (-(n : ℝ)) (n : ℝ), ∀ β : Fin d → ℕ,
      EnvBound q0 (B (∑ i, β i)) (momentOf (c n) t β))
    (hfduh : ∀ n : ℕ, ∀ t ∈ Set.Icc (-(n : ℝ)) (n : ℝ), ∀ β : Fin d → ℕ, ∀ (k : LatticeVec d)
        (η : EuclideanSpace ℝ (Fin d)),
      momentOf (c n) t β k η
        = f_in β k η + ∫ s in (0 : ℝ)..t, regProfileRhs ε W f0 s (momentOf (c n) s) β k η)
    (n : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (-(n : ℝ)) (n : ℝ)) {α : Fin d → ℕ}
    (hα : α ∈ multiIndexLeDeg d (Nat.floor Pp.m)) :
    GevBound lam' Pp.s
      (gevFamilyConst d hε Pp lam' (n : ℝ) C_W (B 0) Gf0 Gin t B)
      (momentOf (c n) t α) := by
  have hs0 : (0 : ℝ) < Pp.s := by
    have h1 := Pp.hs_lo
    have h2 := Pp.hs
    linarith
  have hbase := gevBound_momentOf_family hε hq0 hCW hgam hW D GD hlam0 hlt hfenv hfduh n ht hα
  refine hbase.mono ?_
  rw [gevFamilyConst]
  refine Finset.single_le_sum
    (f := fun β : Fin d → ℕ => Gin + |t| * gevRhsConst d hε lam' Pp.s (n : ℝ) C_W (B 0)
      (gevGradConst Pp.s Pp.lam1 lam' (∑ i, β i) Gf0) B β) (fun β _ => ?_) hα
  have hgrad : (0 : ℝ) ≤ gevGradConst Pp.s Pp.lam1 lam' (∑ i, β i) Gf0 :=
    gevGradConst_nonneg hs0 hlt GD.Gf0_nonneg _
  have hrhs : (0 : ℝ) ≤ gevRhsConst d hε lam' Pp.s (n : ℝ) C_W (B 0)
      (gevGradConst Pp.s Pp.lam1 lam' (∑ i, β i) Gf0) B β :=
    gevRhsConst_nonneg d hε (Nat.cast_nonneg n) hCW.le (D.sin_nonneg 0) hgrad D.sin_nonneg β
  have hGin : (0 : ℝ) ≤ Gin := GD.Gin_nonneg
  have := mul_nonneg (abs_nonneg t) hrhs
  linarith

/-! ## T3-6 — the glued global field -/

/-- **T3-6 — the glued global field's velocity moments carry a Gevrey envelope at every `tau ≥ 0`,
at the radius the three `GlobalData13` consumers use.**

`Limit.momentOf_glue` is a *definitional* equality — `Limit.glue c tau = c (glueIndex tau) tau` and
`Limit.momentOf` reads its field at one time only — so this needs no coherence hypothesis and no
uniqueness theory: rewrite, then apply T3-5 at the covering horizon `n := glueIndex tau`. The two
radius hypotheses come free from `Limit.gevUpgradeRadius_nonneg` and
`Limit.gevUpgradeRadius_lt_lam1`, and `tau ∈ Set.Icc (-(glueIndex tau)) (glueIndex tau)` from
`Limit.abs_le_glueIndex`.

The constant is `Limit.gevFamilyConst … tau …` — a function of `tau`, through both the explicit time
slot and the horizon `glueIndex tau`. It is **not** uniform in `tau`, and it should not be: this is
a propagation statement, and each consumer binds its constant implicitly and is invoked at a single
fixed `tau`.

Faithfulness: exact (helper). -/
theorem gevBound_momentOf_glue {ε q0 C_W gamma : ℝ} {B Sf0 : ℕ → ℝ}
    {W : LatticeVec d → ℂ} {f0 f_in : (Fin d → ℕ) → MixedCoeffField d d}
    {Pp : LDParameters d} {Gf0 Gin : ℝ}
    (hε : 0 < ε) (hq0 : 0 ≤ q0) (hCW : 0 < C_W) (hgam : 1 ≤ gamma)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (D : MomentData d q0 Sf0 B f0 f_in) (GD : GevData d Pp Gf0 Gin f0 f_in)
    {c : ℕ → ℝ → MixedCoeffField d d}
    (hfenv : ∀ n : ℕ, ∀ t ∈ Set.Icc (-(n : ℝ)) (n : ℝ), ∀ β : Fin d → ℕ,
      EnvBound q0 (B (∑ i, β i)) (momentOf (c n) t β))
    (hfduh : ∀ n : ℕ, ∀ t ∈ Set.Icc (-(n : ℝ)) (n : ℝ), ∀ β : Fin d → ℕ, ∀ (k : LatticeVec d)
        (η : EuclideanSpace ℝ (Fin d)),
      momentOf (c n) t β k η
        = f_in β k η + ∫ s in (0 : ℝ)..t, regProfileRhs ε W f0 s (momentOf (c n) s) β k η)
    {tau : ℝ} (htau : 0 ≤ tau) {α : Fin d → ℕ}
    (hα : α ∈ multiIndexLeDeg d (Nat.floor Pp.m)) :
    GevBound (gevUpgradeRadius Pp tau) Pp.s
      (gevFamilyConst d hε Pp (gevUpgradeRadius Pp tau) ((glueIndex tau : ℕ) : ℝ) C_W (B 0)
        Gf0 Gin tau B)
      (momentOf (glue c) tau α) := by
  rw [momentOf_glue]
  exact gevBound_momentOf_family_uniform hε hq0 hCW hgam hW D GD
    (gevUpgradeRadius_nonneg Pp tau) (gevUpgradeRadius_lt_lam1 htau) hfenv hfduh
    (glueIndex tau) (abs_le.mp (abs_le_glueIndex tau)) hα

end

end Limit

end LandauDamping
