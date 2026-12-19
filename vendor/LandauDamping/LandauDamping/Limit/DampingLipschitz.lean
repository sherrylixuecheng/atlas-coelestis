import LandauDamping.Limit.Damping

/-!
# `hlip` as a theorem — `t ↦ ‖ρ(t)‖_{H^q_x}` is Lipschitz, with `lem:P15-current-bound`'s constant

`Limit.damping` (`Limit/Damping.lean`) carries the Lipschitz bound on `t ↦ ‖ρ(t)‖_{H^q_x}` as an
explicit hypothesis `hlip`, whose right-hand side is exactly `current_bound`'s. This module proves
it and hands `damping` a version with that hypothesis discharged.

## The route, and what it does *not* need

The obvious route — the fundamental theorem of calculus in `H^q_x`, i.e. integrate the pointwise
bound on `∂_tρ` in time — is not available at the coefficient carrier, and it is not needed:

1. For a **finite** mode set `S`, the tuple `t ↦ (⟨k⟩^q ρ̂(t,k))_{k ∈ S}` is a curve in the
   finite-dimensional Hilbert space `EuclideanSpace ℂ ↥S`, differentiable at every `t ≥ 0` with
   derivative `(⟨k⟩^q ∂_tρ̂(t,k))_{k ∈ S}` (the bundle field `hdtTrace`, componentwise, assembled
   by `hasDerivAt_pi` and transported across `PiLp`).
2. Its derivative has norm `≤ C₁·2K_Eε₀` at every `t ≥ 0`, because a finite partial sum of a
   nonnegative family is below the whole sum, and the whole sum is what `current_bound` bounds.
   This is the one step that needs the summability that `current_bound` alone does **not** give
   (`tsum` is junk off the summable set), which is why `Limit.summable_dtTrace_bracket_sq` exists.
3. The mean-value inequality on the convex set `[0,∞)` then makes `t ↦ ‖u(t)‖` — i.e.
   `partialDensityHNorm q · · S` — Lipschitz with that same constant, uniformly in `S`.
4. The full norm is the **supremum over finite `S`** of the partial ones
   (`bareDensityHNorm_eq_iSup_partial`), and a supremum of functions each Lipschitz with the
   *same* modulus is Lipschitz with that modulus.

**No Minkowski integral inequality and no integrability of `dtTrace` in time appear anywhere.**
The only Minkowski inequality in either repository
(`AnalysisBase`'s `eLpNorm_integral_le_lintegral_eLpNorm`) is hard-wired to `volume` on `ℝ` for
the outer variable and would not apply with a countable outer index in any case.

## Interval and regime

The forward half-line `[0,∞)` throughout: the Lipschitz bounds are asserted for pairs of
nonnegative times, since that is where the bundle's `hdtTrace` and `current_bound` live, and
`Set.Ici 0` is the convex set the mean-value inequality is run on. Nothing is claimed at negative
times.

## Divergences, disclosed

None in the statements. `damping_of_scatteringData` is `thm:P15-damping` (`eq:P15-damping-concl`)
with one hypothesis fewer than the landed `damping`, at the same constant and the same rate; every
divergence of `thm:P15-damping` recorded on `Limit/Damping.lean`'s page except the `hlip` one is
inherited unchanged, and the `hlip` one is what this module removes.

**No overclaim.** This does not make `thm:P15-damping` unconditional: it is still stated for an
arbitrary `ScatteringData` bundle, whose only inhabitant today is `scatteringData_zero`.
-/

namespace LandauDamping

namespace Limit

open CoordSobolev CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex
open PeriodicBox
open scoped ENNReal

variable {d : ℕ} {P : LDParameters d} {W : LatticeVec d → ℂ}
variable {C_W gamma : ℝ} {Nscat mrange qtr : ℕ} {KRho KEner eps0 CDuh : ℝ}

/-! ## The partial density norms, and `bareDensityHNorm` as their supremum -/

/-- **`‖ρ(t)‖_{H^q_x}` truncated to a finite mode set `S`.**

    partialDensityHNorm q b t S = (∑_{k ∈ S} ⟨k⟩^{2q}‖ρ̂(t,k)‖²)^{1/2} .

The index type is the **punctured** lattice `{k ≠ 0}`, matching `bareDensityHNorm`; `S` ranges
over finite subsets of it. This is the quantity the mean-value inequality is applied to, because
it is the norm of a curve in a *finite-dimensional* Hilbert space. -/
noncomputable def partialDensityHNorm (q : ℝ) (b : MixedCoeffField d d) (t : ℝ)
    (S : Finset {k : LatticeVec d // k ≠ 0}) : ℝ :=
  Real.sqrt (∑ k ∈ S, (latticeBracket k.1 ^ q * ‖bareTrace b t k.1‖) ^ 2)

theorem partialDensityHNorm_nonneg (q : ℝ) (b : MixedCoeffField d d) (t : ℝ)
    (S : Finset {k : LatticeVec d // k ≠ 0}) : 0 ≤ partialDensityHNorm q b t S :=
  Real.sqrt_nonneg _

/-- A partial density norm is below the full one, at the same time. Needs the summability
hypothesis: without it the `tsum` is the junk value `0` and the inequality is false. -/
theorem partialDensityHNorm_le_bareDensityHNorm (q : ℝ) (b : MixedCoeffField d d) (t : ℝ)
    (hsum : Summable fun k : {k : LatticeVec d // k ≠ 0} =>
      (latticeBracket k.1 ^ q * ‖bareTrace b t k.1‖) ^ 2)
    (S : Finset {k : LatticeVec d // k ≠ 0}) :
    partialDensityHNorm q b t S ≤ bareDensityHNorm q b t := by
  rw [partialDensityHNorm, bareDensityHNorm]
  exact Real.sqrt_le_sqrt (hsum.sum_le_tsum S fun k _ => sq_nonneg _)

/-- **`‖ρ(t)‖_{H^q_x}` is the supremum of its finite truncations.**

    bareDensityHNorm q b t = ⨆ S, partialDensityHNorm q b t S .

For a nonnegative summable family the `tsum` is the least upper bound of the finite partial sums
(`isLUB_hasSum`), and `Real.sqrt` is monotone and continuous, so it commutes with that supremum
(`Monotone.map_ciSup_of_continuousAt`). This is an **equation**, not an inequality: the Lipschitz
transfer below needs both directions — the `≤` to bound the full norm by the partial ones and the
`≥` to bound each partial one by the full one. -/
theorem bareDensityHNorm_eq_iSup_partial (q : ℝ) (b : MixedCoeffField d d) (t : ℝ)
    (hsum : Summable fun k : {k : LatticeVec d // k ≠ 0} =>
      (latticeBracket k.1 ^ q * ‖bareTrace b t k.1‖) ^ 2) :
    bareDensityHNorm q b t
      = ⨆ S : Finset {k : LatticeVec d // k ≠ 0}, partialDensityHNorm q b t S := by
  classical
  have hf0 : ∀ k : {k : LatticeVec d // k ≠ 0},
      0 ≤ (latticeBracket k.1 ^ q * ‖bareTrace b t k.1‖) ^ 2 := fun k => sq_nonneg _
  have hlub : IsLUB (Set.range fun S : Finset {k : LatticeVec d // k ≠ 0} =>
        ∑ k ∈ S, (latticeBracket k.1 ^ q * ‖bareTrace b t k.1‖) ^ 2)
      (∑' k : {k : LatticeVec d // k ≠ 0},
        (latticeBracket k.1 ^ q * ‖bareTrace b t k.1‖) ^ 2) :=
    isLUB_hasSum hf0 hsum.hasSum
  have hbdd : BddAbove (Set.range fun S : Finset {k : LatticeVec d // k ≠ 0} =>
      ∑ k ∈ S, (latticeBracket k.1 ^ q * ‖bareTrace b t k.1‖) ^ 2) := ⟨_, hlub.1⟩
  have hsup : (⨆ S : Finset {k : LatticeVec d // k ≠ 0},
        ∑ k ∈ S, (latticeBracket k.1 ^ q * ‖bareTrace b t k.1‖) ^ 2)
      = ∑' k : {k : LatticeVec d // k ≠ 0},
          (latticeBracket k.1 ^ q * ‖bareTrace b t k.1‖) ^ 2 :=
    hlub.csSup_eq (Set.range_nonempty _)
  have hmono : Monotone Real.sqrt := fun a c hac => Real.sqrt_le_sqrt hac
  have hkey := hmono.map_ciSup_of_continuousAt Real.continuous_sqrt.continuousAt hbdd
  rw [bareDensityHNorm, ← hsup, hkey]
  rfl

/-! ## The finite-dimensional mean-value step -/

/-- **Each finite truncation is Lipschitz, with `lem:P15-current-bound`'s constant.**

    |partialDensityHNorm q (f t) t S − partialDensityHNorm q (f t') t' S| ≤ C₁·2K_Eε₀·|t − t'|

for all `t, t' ≥ 0` and **every** finite mode set `S`, with a constant that does not depend on
`S`. The uniformity in `S` is the whole point: it is what lets the supremum over `S` inherit the
modulus.

⚠ **`hdt0` added 2026-09-11** (R11 GATE S-i; register `MATH-R11-dttrace-endpoint`).
`Limit.ScatteringData.hdtTrace` is now asked at `0 < t` only, because at an `eps`-limit carrier
the two-sided derivative at the origin is FALSE: the family vanishes at negative times by
construction, so the left derivative there is `0` while the right one is the trace derivative.
The mean-value step still runs on `Set.Ici 0` and the conclusion is unchanged; what it needs at
the endpoint is the **one-sided** derivative, which is exactly `hdt0`.

The curve is `u(s) = (⟨k⟩^q ρ̂(s,k))_{k ∈ S}` in `EuclideanSpace ℂ ↥S`, whose derivative at
`s ≥ 0` is `(⟨k⟩^q ∂_tρ̂(s,k))_{k ∈ S}` by `hdtTrace` componentwise; the norm of that derivative is
a finite partial sum of the family `current_bound` controls, hence `≤ C₁·2K_Eε₀`
(`summable_dtTrace_bracket_sq` is what makes "partial sum ≤ whole sum" available); and
`Convex.norm_image_sub_le_of_norm_hasDerivWithin_le` on `Set.Ici 0` finishes.

Stated for an arbitrary finite `S` rather than only for the full sum because
`Limit.damping_modewise` uses it at the **singleton** `S = {k}`. -/
theorem lipschitz_partialDensityHNorm
    (SD : ScatteringData P W C_W gamma Nscat mrange qtr KRho KEner eps0 CDuh) {q : ℝ}
    (hq : qAdmissible P q) {qsup : ℕ} (hqsup : d < 2 * qsup)
    (hqm : qsup + 1 ≤ mrange)
    (hdt0 : ∀ k : LatticeVec d, HasDerivWithinAt (fun s => bareTrace (SD.f s 0) s k)
      (SD.dtTrace 0 k) (Set.Ici (0 : ℝ)) 0)
    (S : Finset {k : LatticeVec d // k ≠ 0}) {t t' : ℝ} (ht : 0 ≤ t) (ht' : 0 ≤ t') :
    |partialDensityHNorm q (SD.f t 0) t S - partialDensityHNorm q (SD.f t' 0) t' S|
      ≤ (currentSupConst d qsup * (2 * KEner * eps0)) * |t - t'| := by
  classical
  set M : ℝ := currentSupConst d qsup * (2 * KEner * eps0) with hMdef
  -- the real Sobolev weight of mode `k`, viewed in `ℂ`
  set c : ↥S → ℂ := fun k => ((latticeBracket k.1.1 ^ q : ℝ) : ℂ) with hcdef
  have hcnorm : ∀ k : ↥S, ‖c k‖ = latticeBracket k.1.1 ^ q := by
    intro k
    rw [hcdef]
    simp only [Complex.norm_real, Real.norm_eq_abs]
    exact abs_of_nonneg (Real.rpow_nonneg (latticeBracket_nonneg _) _)
  -- the curve in `ℓ²(S)` and its derivative
  set u : ℝ → EuclideanSpace ℂ (↥S) :=
    fun s => WithLp.toLp 2 (fun k : ↥S => c k * bareTrace (SD.f s 0) s k.1.1) with hudef
  set u' : ℝ → EuclideanSpace ℂ (↥S) :=
    fun s => WithLp.toLp 2 (fun k : ↥S => c k * SD.dtTrace s k.1.1) with hu'def
  have hcomp : ∀ s : ℝ, 0 ≤ s → ∀ k : ↥S,
      HasDerivWithinAt (fun r : ℝ => bareTrace (SD.f r 0) r k.1.1) (SD.dtTrace s k.1.1)
        (Set.Ici (0 : ℝ)) s := by
    intro s hs k
    rcases eq_or_lt_of_le hs with h0 | hpos
    · rw [← h0]
      exact hdt0 k.1.1
    · exact (SD.hdtTrace s hpos k.1.1).hasDerivWithinAt
  have hderiv : ∀ s : ℝ, 0 ≤ s → HasDerivWithinAt u (u' s) (Set.Ici (0 : ℝ)) s := by
    intro s hs
    have hpi : HasDerivWithinAt
        (fun r : ℝ => (fun k : ↥S => c k * bareTrace (SD.f r 0) r k.1.1))
        (fun k : ↥S => c k * SD.dtTrace s k.1.1) (Set.Ici (0 : ℝ)) s := by
      rw [hasDerivWithinAt_pi]
      intro k
      exact (hcomp s hs k).const_mul (c k)
    rw [hudef, hu'def]
    exact (PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 _).comp_hasDerivWithinAt s hpi
  -- the two norm identifications
  have hnormu : ∀ s : ℝ, ‖u s‖ = partialDensityHNorm q (SD.f s 0) s S := by
    intro s
    have hstep : ∀ k : ↥S,
        ‖(u s) k‖ ^ 2 = (latticeBracket k.1.1 ^ q * ‖bareTrace (SD.f s 0) s k.1.1‖) ^ 2 := by
      intro k
      simp only [hudef, PiLp.toLp_apply, norm_mul, hcnorm k]
    rw [EuclideanSpace.norm_eq, partialDensityHNorm]
    congr 1
    calc ∑ k : ↥S, ‖(u s) k‖ ^ 2
        = ∑ k : ↥S, (latticeBracket (k : {k : LatticeVec d // k ≠ 0}).1 ^ q
              * ‖bareTrace (SD.f s 0) s (k : {k : LatticeVec d // k ≠ 0}).1‖) ^ 2 :=
          Finset.sum_congr rfl fun k _ => hstep k
      _ = ∑ k ∈ S, (latticeBracket k.1 ^ q * ‖bareTrace (SD.f s 0) s k.1‖) ^ 2 :=
          Finset.sum_coe_sort S (fun k : {k : LatticeVec d // k ≠ 0} =>
            (latticeBracket k.1 ^ q * ‖bareTrace (SD.f s 0) s k.1‖) ^ 2)
  have hnormu' : ∀ s : ℝ,
      ‖u' s‖ = Real.sqrt (∑ k ∈ S, (latticeBracket k.1 ^ q * ‖SD.dtTrace s k.1‖) ^ 2) := by
    intro s
    have hstep : ∀ k : ↥S,
        ‖(u' s) k‖ ^ 2 = (latticeBracket k.1.1 ^ q * ‖SD.dtTrace s k.1.1‖) ^ 2 := by
      intro k
      simp only [hu'def, PiLp.toLp_apply, norm_mul, hcnorm k]
    rw [EuclideanSpace.norm_eq]
    congr 1
    calc ∑ k : ↥S, ‖(u' s) k‖ ^ 2
        = ∑ k : ↥S, (latticeBracket (k : {k : LatticeVec d // k ≠ 0}).1 ^ q
              * ‖SD.dtTrace s (k : {k : LatticeVec d // k ≠ 0}).1‖) ^ 2 :=
          Finset.sum_congr rfl fun k _ => hstep k
      _ = ∑ k ∈ S, (latticeBracket k.1 ^ q * ‖SD.dtTrace s k.1‖) ^ 2 :=
          Finset.sum_coe_sort S (fun k : {k : LatticeVec d // k ≠ 0} =>
            (latticeBracket k.1 ^ q * ‖SD.dtTrace s k.1‖) ^ 2)
  -- the derivative bound: a finite partial sum is below the `tsum` `current_bound` controls
  have hbound : ∀ s : ℝ, 0 ≤ s → ‖u' s‖ ≤ M := by
    intro s hs
    have hsummsub : Summable fun k : {k : LatticeVec d // k ≠ 0} =>
        (latticeBracket k.1 ^ q * ‖SD.dtTrace s k.1‖) ^ 2 :=
      (summable_dtTrace_bracket_sq SD hq hqsup hqm hs).subtype (fun k => k ≠ 0)
    have hfin : ∑ k ∈ S, (latticeBracket k.1 ^ q * ‖SD.dtTrace s k.1‖) ^ 2
        ≤ ∑' k : {k : LatticeVec d // k ≠ 0},
            (latticeBracket k.1 ^ q * ‖SD.dtTrace s k.1‖) ^ 2 :=
      hsummsub.sum_le_tsum S fun k _ => sq_nonneg _
    rw [hnormu' s, hMdef]
    exact le_trans (Real.sqrt_le_sqrt hfin) (current_bound SD hq hqsup hqm hs)
  -- the mean-value inequality on `[0,∞)`
  have hmvt : ‖u t - u t'‖ ≤ M * ‖t - t'‖ :=
    (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs => hderiv s hs) (fun s hs => hbound s hs) ht' ht
  calc |partialDensityHNorm q (SD.f t 0) t S - partialDensityHNorm q (SD.f t' 0) t' S|
      = |‖u t‖ - ‖u t'‖| := by rw [hnormu t, hnormu t']
    _ ≤ ‖u t - u t'‖ := abs_norm_sub_norm_le _ _
    _ ≤ M * ‖t - t'‖ := hmvt
    _ = M * |t - t'| := by rw [Real.norm_eq_abs]

/-! ## `hlip`, and `thm:P15-damping` with it discharged -/

/-- **`lem:P15-current-bound`'s Lipschitz consequence — this is `damping`'s hypothesis `hlip`.**

    |‖ρ(t)‖_{H^q_x} − ‖ρ(t')‖_{H^q_x}| ≤ 2C₁K_Eε₀·|t − t'|     for t, t' ≥ 0 ,

with `current_bound`'s constant and **no slack**. A supremum of functions each Lipschitz with the
same modulus is Lipschitz with that modulus: rewrite both norms by
`bareDensityHNorm_eq_iSup_partial`, bound each truncation at `t` by its value at `t'` plus
`M|t−t'|` (`lipschitz_partialDensityHNorm`) and then by the full norm at `t'`
(`partialDensityHNorm_le_bareDensityHNorm`), and take `ciSup_le`; then symmetrize. -/
theorem lipschitz_bareDensityHNorm
    (SD : ScatteringData P W C_W gamma Nscat mrange qtr KRho KEner eps0 CDuh) {q : ℝ}
    (hq : qAdmissible P q) {qsup : ℕ} (hqsup : d < 2 * qsup)
    (hqm : qsup + 1 ≤ mrange)
    (hdt0 : ∀ k : LatticeVec d, HasDerivWithinAt (fun s => bareTrace (SD.f s 0) s k)
      (SD.dtTrace 0 k) (Set.Ici (0 : ℝ)) 0)
    (hsum : ∀ s : ℝ, Summable fun k : {k : LatticeVec d // k ≠ 0} =>
      (latticeBracket k.1 ^ q * ‖bareTrace (SD.f s 0) s k.1‖) ^ 2)
    (t t' : ℝ) (ht : 0 ≤ t) (ht' : 0 ≤ t') :
    |bareDensityHNorm q (SD.f t 0) t - bareDensityHNorm q (SD.f t' 0) t'|
      ≤ (2 * currentSupConst d qsup * KEner * eps0) * |t - t'| := by
  classical
  set M : ℝ := currentSupConst d qsup * (2 * KEner * eps0) with hMdef
  have hMeq : M = 2 * currentSupConst d qsup * KEner * eps0 := by rw [hMdef]; ring
  have hstep : ∀ s s' : ℝ, 0 ≤ s → 0 ≤ s' →
      bareDensityHNorm q (SD.f s 0) s ≤ bareDensityHNorm q (SD.f s' 0) s' + M * |s - s'| := by
    intro s s' hs hs'
    rw [bareDensityHNorm_eq_iSup_partial q (SD.f s 0) s (hsum s)]
    refine ciSup_le fun S => ?_
    have h1 := lipschitz_partialDensityHNorm SD hq hqsup hqm hdt0 S hs hs'
    have h2 := partialDensityHNorm_le_bareDensityHNorm q (SD.f s' 0) s' (hsum s') S
    have h3 := (abs_le.mp h1).2
    rw [← hMdef] at h3
    linarith
  have hcomm : |t' - t| = |t - t'| := abs_sub_comm t' t
  rw [abs_sub_le_iff, ← hMeq]
  refine ⟨?_, ?_⟩
  · linarith [hstep t t' ht ht']
  · have := hstep t' t ht' ht
    rw [hcomm] at this
    linarith

/-- **`thm:P15-damping`, `eq:P15-damping-concl`, with the constant's nonnegativity discharged.**

    ‖ρ(t)‖_{H^q_x} + ‖E(t)‖_{H^{q+1}_x} ≤ C_damp · ε₀ · ⟨t⟩^{-2b/3}     for every t ≥ 0 .

⚠ `hdt0`, the **one-sided** derivative of the density trace at the origin, is carried from
`lipschitz_partialDensityHNorm`; see that theorem's note and `MATH-R11-dttrace-endpoint`.

`Limit.damping` itself is unchanged and stays: a consumer holding a Lipschitz bound from some
other source should still be able to use it. -/
theorem damping_of_scatteringData
    (SD : ScatteringData P W C_W gamma Nscat mrange qtr KRho KEner eps0 CDuh) {q : ℝ}
    (hq : qAdmissible P q) {qsup : ℕ} (hqsup : d < 2 * qsup)
    (hqm : qsup + 1 ≤ mrange)
    (hdt0 : ∀ k : LatticeVec d, HasDerivWithinAt (fun s => bareTrace (SD.f s 0) s k)
      (SD.dtTrace 0 k) (Set.Ici (0 : ℝ)) 0)
    (hsum : ∀ s : ℝ, Summable fun k : {k : LatticeVec d // k ≠ 0} =>
      (latticeBracket k.1 ^ q * ‖bareTrace (SD.f s 0) s k.1‖) ^ 2)
    {t : ℝ} (ht : 0 ≤ t) :
    bareDensityHNorm q (SD.f t 0) t + bareFieldHNorm q W (SD.f t 0) t
      ≤ dampConst d qsup C_W gamma KRho KEner * eps0 * jbr t ^ (-2 * P.b / 3) := by
  have hC1 : (0 : ℝ) ≤ currentSupConst d qsup := currentSupConst_nonneg d qsup
  have hKE : (0 : ℝ) ≤ KEner := SD.hKEner
  have he0 : (0 : ℝ) ≤ eps0 := SD.heps0
  have hM0 : (0 : ℝ) ≤ 2 * currentSupConst d qsup * KEner * eps0 := by positivity
  exact damping SD hq hM0
    (fun s s' hs hs' => lipschitz_bareDensityHNorm SD hq hqsup hqm hdt0 hsum s s' hs hs') hsum ht

end Limit

end LandauDamping
