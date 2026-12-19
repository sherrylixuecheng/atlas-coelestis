import LandauDamping.Limit.Domination
import LandauDamping.Limit.GlobalData.Solution
import LandauDamping.Limit.MomentShift

/-!
# The constructed solution's `GlobalData13` clauses, one velocity moment higher

`_formalization/deferrals.yaml#MATH-R8-epsilonlimitsetup-uniform-regclass` names three obstructions
between the landed theory and the epsilon-uniform `Limit.RegClass` field of the epsilon-limit
bundle, and calls the second of them *"the one that blocks the obvious route"*:

> P14's budget sums over `multiIndexLeDeg d ⌊P.m⌋`; `RegClass.henerTop`, `RegClass.hL2Top` and
> `RegClass.hfinTop` ask for it through `multiIndexLeDeg d (⌊P.m⌋ + 1)`.

This module settles the **qualitative half** of that obstruction, and the answer is that it is an
indexing artefact rather than a missing estimate.

## Why the moment range was never the obstruction

`Limit.exists_regProfileSolution_globalData13_unconditional` reads its three `GlobalData13` clauses
off `Limit.exists_globalData13_solution_fields_glued_of_barrierHi_gev_unconditional`, whose last
conjunct is quantified over **an arbitrary parameter set**:

    ∀ (Pp : LDParameters d) (Gf0 Gin : ℝ), GevData d Pp Gf0 Gin f0 f_in → …

and the only thing those three clauses read off `Pp` is the pair (weight, moment range)
`(sobolevGevreyWeight (Pp.sigma + 1) (lam Pp τ) Pp.s, multiIndexLeDeg d ⌊Pp.m⌋)`.  The landed
deliverable instantiates that quantifier at `P` and discards the freedom.  Instantiating it a
second time at `Limit.extraMomentParameters P` — which moves `m` and **nothing else**, so the
weight is definitionally the same one — returns the same three clauses on
`multiIndexLeDeg d (⌊P.m⌋ + 1)`, at the *same* constructed solution.

The price is one hypothesis, and it is about the data and not about `f_ε`:
`Limit.GevData d (extraMomentParameters P) Gf0 Gin f0 f_in`, the equilibrium's and the datum's
Gevrey envelopes through `|α| ≤ ⌊P.m⌋ + 1`.  Nothing in the construction is re-run and no estimate
is strengthened; the barrier, the glue and the Picard chain are untouched.

## ⚠ What this does **not** close

`RegClass.hL2Top` and `RegClass.hfinTop` are qualitative (an `Integrable` and a `≠ ⊤`), so they are
in hand from this theorem's clauses 6 and 7.  `RegClass.henerTop` is **numerical** —
`∑_{|α| ≤ ⌊m⌋+1} gevreyNormB ≤ M` — and no clause here supplies a bound.

⚠ **That last sentence is still true of *this* theorem and no longer true of the tree.**  The
epsilon-free source named here — `Limit.global_bound_of_classes`' `Ener_ε ≤ 2K_Eε₀` run at
`extraMomentParameters P` — is landed:
`Limit.exists_regProfileSolution_numericalFields_of_classes`
(`Limit/RegLicence/Numerical.lean`) is exactly that run, and it supplies `henerTop` together with
`hener`, `hbound` and `hboundMid` at a constant in whose arguments `ε` does not occur.  It takes
the same route this module takes — the shift moves `m` and nothing else — but through
`Limit.RegProfileSolution.ofExtraMoment` rather than through the glue theorem's parameter
quantifier, so it does not reuse this theorem.  It inherits `global_bound_of_classes`' **three**
surviving analytic licences (`DEC-P23-headline-licences`).  Its fourth, the order-`0` reflection symmetry
`hcconj` — which is `Limit.RegClassResidual.hbconj` verbatim — used to be priced by
`MATH-P08-conjsym-open` as blocked on a missing Mathlib lemma, and no longer blocks anything: it is
clause 12 of this theorem and of its retained-range parent, propagated from the datum by ODE
uniqueness.  See the register entry for the full accounting.

## Interval and regime

As `Limit.exists_regProfileSolution_globalData13_unconditional`: all of `ℝ` for the datum pinning,
the bi-graded envelope, the smooth fibres, the full moment naming and the order-`0` equation;
`Set.Ici (0 : ℝ)` for the three `GlobalData13` clauses and the two Gevrey envelopes.  Every `d`,
every `0 < ε`, every `q₀ > d`, `0 < C_W`, `γ ≥ 1`.

## Source

`IntakeTex/P13_density_bootstrap_improvement_pedantic.tex`, hypotheses H34/H35/H36 of
`thm:P13-main`, as transcribed in `LandauDamping/Gevrey/GlobalClosure/Data.lean` — the same three
clauses the retained-range theorem carries, read one velocity moment higher.
-/

namespace LandauDamping

namespace Limit

open CoordSobolev CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ComplexConjugate ContDiff ENNReal

noncomputable section

variable {d : ℕ}

/-! ## Restricting the shifted data bundle -/

/-- The retained range sits inside the one-extra-moment range. -/
theorem mem_multiIndexLeDeg_extraMomentParameters (P : LDParameters d) {α : Fin d → ℕ}
    (hα : α ∈ multiIndexLeDeg d (Nat.floor P.m)) :
    α ∈ multiIndexLeDeg d (Nat.floor (extraMomentParameters P).m) := by
  rw [floor_extraMomentParameters]
  rw [mem_multiIndexLeDeg] at hα ⊢
  omega

/-- **`GevData` at the shifted parameters is strictly more data.**  Both fields are stated on a
larger index set at radii and exponents that the shift does not move, so the original bundle is a
restriction. -/
theorem GevData.of_extraMoment {P : LDParameters d} {Gf0 Gin : ℝ}
    {f0 f_in : (Fin d → ℕ) → MixedCoeffField d d}
    (GD : GevData d (extraMomentParameters P) Gf0 Gin f0 f_in) :
    GevData d P Gf0 Gin f0 f_in where
  hf0gev := fun α hα => GD.hf0gev α (mem_multiIndexLeDeg_extraMomentParameters P hα)
  hingev := fun α hα => GD.hingev α (mem_multiIndexLeDeg_extraMomentParameters P hα)

/-! ## The deliverable -/

/-- **The constructed regularized profile solution, with its three `GlobalData13` clauses on the
one-extra-moment range `|α| ≤ ⌊P.m⌋ + 1`.**

Every hypothesis of `Limit.exists_regProfileSolution_globalData13_unconditional` is unchanged
except that the Gevrey data bundle is asked at `Limit.extraMomentParameters P` — one more velocity
moment of `f⁰` and `f^in`, and nothing about the solution.  Twelve conclusions at one and the same
`S`, the first four and the last five exactly as in the retained-range theorem, and clauses 5–7 —
`S3RegX`, the fibrewise weighted `L²` integrability and the Gevrey finiteness — **one moment
higher**, at the *same* weight `sobolevGevreyWeight (P.sigma + 1) (lam P τ) P.s`.

Because `S3RegX` is monotone in its order and the two later clauses are stated over a larger index
set, this statement implies `Limit.exists_regProfileSolution_globalData13_unconditional`'s
conclusion at the same `S`; it is a strengthening, not a variant.

⚠ Clauses 5–7 remain on `Set.Ici (0 : ℝ)` and clause 3's constant remains horizon-graded: the shift
moves the moment range and nothing else.  In particular this closes obstruction (2) of
`MATH-R8-epsilonlimitsetup-uniform-regclass` for the two *qualitative* top-range fields
`RegClass.hL2Top` and `RegClass.hfinTop`, and does not touch the numerical `RegClass.henerTop` —
for which see `Limit.exists_regProfileSolution_numericalFields_of_classes`.

Interval and regime: as `Limit.exists_regProfileSolution_globalData13_unconditional`.

Faithfulness: **weaker** — inherits that theorem's disclosed departures verbatim (the
pointwise-envelope carrier `Limit.EnvBound` in place of `X_*` with a horizon-graded constant, the
two-sided window where the source states `[0,T]`, `MATH-P08-Wreal`'s three conjugate symmetries plus
the datum's `L²` size, `(d : ℝ) < q₀`, the order-`0` `max 1` clamp, and `Limit.GevData`'s
mode-uniform datum half), and adds one moment to the data bundle's own range. -/
theorem exists_regProfileSolution_globalData13_extraMoment (P : LDParameters d)
    {ε q0 C_W gamma Nin Gf0 Gin : ℝ} {Sf0 Sin : ℕ → ℝ}
    (hε : 0 < ε) (hd : (d : ℝ) < q0) (hCW : 0 < C_W) (hgam : 1 ≤ gamma)
    (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (hWconj : ∀ l : LatticeVec d, W (-l) = conj (W l))
    {f0 f_in : (Fin d → ℕ) → MixedCoeffField d d} (D : MomentData d q0 Sf0 Sin f0 f_in)
    (GD : GevData d (extraMomentParameters P) Gf0 Gin f0 f_in)
    (hf0hom : ∀ (α : Fin d → ℕ) (k : LatticeVec d), k ≠ 0 →
      ∀ η : EuclideanSpace ℝ (Fin d), f0 α k η = 0)
    (hf0conj : conjRefl (f0 0) = f0 0) (hinconj : conjRefl (f_in 0) = f_in 0)
    (hNin : mixedL2Norm (f_in 0) ≤ Nin) :
    ∃ S : RegProfileSolution P ε W,
      S.f0 = f0
        ∧ (∀ β : Fin d → ℕ, S.a 0 β = f_in β)
        ∧ (∀ (t : ℝ) (β : Fin d → ℕ),
            EnvBound q0 (barrierHi d hε q0 C_W gamma Nin Sf0 Sin (glueIndex t : ℝ) (∑ i, β i))
              (S.a t β))
        ∧ (∀ (t : ℝ) (k : LatticeVec d),
            ContDiff ℝ ∞ (fun ζ : X d => S.a t 0 k (xToEuclidean ζ)))
        ∧ (∀ tau ∈ Set.Ici (0 : ℝ), ∀ k : LatticeVec d,
            S3RegX (Nat.floor P.m + 1) (fun ζ : X d =>
              ((sobolevGevreyWeight (P.sigma + 1) (lam P tau) P.s k (xToEuclidean ζ) : ℝ) : ℂ)
                * S.a tau 0 k (xToEuclidean ζ)))
        ∧ (∀ tau ∈ Set.Ici (0 : ℝ), ∀ k : LatticeVec d,
            ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m + 1),
              Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
                (sobolevGevreyWeight (P.sigma + 1) (lam P tau) P.s k ξ
                  * ‖S.a tau α k ξ‖) ^ 2) volume)
        ∧ (∀ tau ∈ Set.Ici (0 : ℝ), ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m + 1),
            weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P tau) P.s)
              (mixedCoeffUncurry (S.a tau α)) ≠ ⊤)
        ∧ (∀ tau ∈ Set.Ici (0 : ℝ), ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
            GevBound (gevUpgradeRadius P tau) P.s
              (gevFamilyConst d hε P (gevUpgradeRadius P tau) ((glueIndex tau : ℕ) : ℝ) C_W
                (barrierHi d hε q0 C_W gamma Nin Sf0 Sin ((glueIndex tau : ℕ) : ℝ) 0) Gf0 Gin tau
                (barrierHi d hε q0 C_W gamma Nin Sf0 Sin ((glueIndex tau : ℕ) : ℝ)))
              (S.a tau α))
        ∧ (∀ t : ℝ, IsVelocityMomentFamily (S.a t))
        ∧ (∀ lam' : ℝ, 0 ≤ lam' → lam' < P.lam1 → ∀ tau ∈ Set.Ici (0 : ℝ),
            ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
              GevBound lam' P.s
                (gevFamilyConst d hε P lam' ((glueIndex tau : ℕ) : ℝ) C_W
                  (barrierHi d hε q0 C_W gamma Nin Sf0 Sin ((glueIndex tau : ℕ) : ℝ) 0) Gf0 Gin tau
                  (barrierHi d hε q0 C_W gamma Nin Sf0 Sin ((glueIndex tau : ℕ) : ℝ)))
                (S.a tau α))
        ∧ (∀ (t : ℝ) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
            HasDerivAt (fun s => S.a s 0 k η)
              (regProfileRhs ε W S.f0 t (S.a t) 0 k η) t)
        ∧ (∀ (t : ℝ) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
            S.a t 0 (-k) (-η) = conj (S.a t 0 k η)) := by
  obtain ⟨c, hfzero, hfenv, hfsm, hfint, hfduh, _hfeqn, hglue⟩ :=
    exists_globalData13_solution_fields_glued_of_barrierHi_gev_unconditional hε hd hCW hgam W hW
      hWconj D hf0conj hinconj hNin
  -- the retained-range instantiation, for the two Gevrey envelopes
  obtain ⟨⟨_g0, _genv, _gcont, _geqn, gheqn⟩, _gA, _gB, _gC, ggev, gat⟩ :=
    hglue P Gf0 Gin GD.of_extraMoment
  -- the ONE-EXTRA-MOMENT instantiation, at the very same glued family: this is the whole module
  obtain ⟨-, gAtop, gBtop, gCtop, -, -⟩ := hglue (extraMomentParameters P) Gf0 Gin GD
  have hmem : ∀ t : ℝ, t ∈ Set.Icc (-(glueIndex t : ℝ)) (glueIndex t : ℝ) :=
    fun t => abs_le.mp (abs_le_glueIndex t)
  have hsm : ∀ (t : ℝ) (k : LatticeVec d),
      ContDiff ℝ ∞ (fun ζ : X d => glue c t k (xToEuclidean ζ)) := by
    intro t k
    simpa only [glue_apply] using hfsm (glueIndex t) t (hmem t) k
  obtain ⟨S, hSa, hSf0⟩ := regProfileSolution_of_glue P D.hf0vel hf0hom hsm gheqn
  refine ⟨S, hSf0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hSa]
    intro β
    rw [momentOf_glue]
    exact hfzero (glueIndex 0) β
  · rw [hSa]
    intro t β
    rw [momentOf_glue]
    exact hfenv (glueIndex t) t (hmem t) β
  · rw [hSa]
    intro t k
    simpa only [momentOf_zero] using hsm t k
  · rw [hSa]
    simpa only [floor_extraMomentParameters, extraMomentParameters_sigma,
      extraMomentParameters_s, lam_extraMomentParameters] using gAtop
  · rw [hSa]
    simpa only [floor_extraMomentParameters, extraMomentParameters_sigma,
      extraMomentParameters_s, lam_extraMomentParameters] using gBtop
  · rw [hSa]
    simpa only [floor_extraMomentParameters, extraMomentParameters_sigma,
      extraMomentParameters_s, lam_extraMomentParameters] using gCtop
  · rw [hSa]; exact ggev
  · rw [hSa]
    exact fun t => isVelocityMomentFamily_momentOf (glue c) t
  · rw [hSa]; exact gat
  · rw [hSa, hSf0]
    exact fun t k η => gheqn t 0 k η
  · -- conjugate symmetry of the order-`0` field at every real time, exactly as in
    -- `Limit.exists_regProfileSolution_globalData13_unconditional`'s twelfth clause: the moment
    -- shift moves the `α`-range and nothing else, and this clause lives at `α = 0`.
    have hq0 : (0 : ℝ) ≤ q0 := le_trans (Nat.cast_nonneg d) hd.le
    have hrhs : ∀ (n : ℕ) (s : ℝ),
        regProfileRhs ε W f0 s (momentOf (c n) s) 0 = regProfileRhsZero ε W f0 s (c n s) := by
      intro n s
      rw [regProfileRhs_zero_eq, momentOf_zero]
    have hconj := conjSymmetric_glue_of_horizonFamily
      (B := fun n : ℕ => barrierHi d hε q0 C_W gamma Nin Sf0 Sin (n : ℝ) 0)
      (c_in := f_in 0)
      hε hq0 (D.sf0_nonneg 0) hCW hgam W hW hWconj D.hf0envZero D.hf0cont hf0conj hinconj
      (fun n t ht k => continuous_of_contDiff_chart (hfsm n t ht k))
      (fun n t ht k η => by simpa only [hrhs] using hfint n t ht 0 k η)
      (fun n t ht k η => by
        have h := hfduh n t ht 0 k η
        rw [momentOf_zero] at h
        simpa only [hrhs] using h)
      (fun n t ht => by
        have h := hfenv n t ht 0
        rwa [MomentData.sum_zero_multiIndex d, momentOf_zero] at h)
    rw [hSa]
    intro t k η
    rw [momentOf_zero]
    exact hconj t k η

/-! ## The two qualitative one-extra-moment `RegClass` fields, at the constructed solution -/

/-- **`Limit.RegClass.hL2Top` and `Limit.RegClass.hfinTop`, on the forward half-line, at the
constructed solution.**

`RegClass.hfinTop` asks for the Gevrey finiteness at exactly the weight
`sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s` that the construction supplies, so it is clause 7
of `Limit.exists_regProfileSolution_globalData13_extraMoment` verbatim.  `RegClass.hL2Top` asks for
the fibrewise `L²` integrability at the **bare Sobolev** weight `sobolevWeight (p_mid)`, and that is
the landed pointwise domination `Limit.sobolevWeight_le_sobolevGevreyWeight` — whose one hypothesis,
`p_mid ≤ σ + 1`, is exactly what the already-named `Limit.pmidAdmissible` records (and
`Limit.pmidAdmissible_dPlusOne` discharges at `q₀ = d + 1` in every dimension the source is about).
The statement is given at a general order `r ≤ σ + 1` so that the same lemma serves `hL2` at `p_mid`
and every descent below it.

⚠ **Two disclosed narrowings against `RegClass`'s own fields**, both of which the register entry
`MATH-R8-epsilonlimitsetup-uniform-regclass` measures as the shape of obstruction (3): the two
clauses are given on `Set.Ici (0 : ℝ)` -- which is now also `RegClass`'s own range -- and nothing here
supplies the *numerical* `RegClass.henerTop`.

Interval and regime: `0 ≤ t`; the one-extra-moment range `|α| ≤ ⌊P.m⌋ + 1`; every `r ≤ P.sigma + 1`;
otherwise as `Limit.exists_regProfileSolution_globalData13_extraMoment`.

Faithfulness: **weaker** — as
`Limit.exists_regProfileSolution_globalData13_extraMoment`, whose clauses 6 and 7 this is. -/
theorem exists_regProfileSolution_topMoment_L2_fin (P : LDParameters d)
    {ε q0 r C_W gamma Nin Gf0 Gin : ℝ} {Sf0 Sin : ℕ → ℝ}
    (hε : 0 < ε) (hd : (d : ℝ) < q0) (hCW : 0 < C_W) (hgam : 1 ≤ gamma)
    (hr : r ≤ P.sigma + 1)
    (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (hWconj : ∀ l : LatticeVec d, W (-l) = conj (W l))
    {f0 f_in : (Fin d → ℕ) → MixedCoeffField d d} (D : MomentData d q0 Sf0 Sin f0 f_in)
    (GD : GevData d (extraMomentParameters P) Gf0 Gin f0 f_in)
    (hf0hom : ∀ (α : Fin d → ℕ) (k : LatticeVec d), k ≠ 0 →
      ∀ η : EuclideanSpace ℝ (Fin d), f0 α k η = 0)
    (hf0conj : conjRefl (f0 0) = f0 0) (hinconj : conjRefl (f_in 0) = f_in 0)
    (hNin : mixedL2Norm (f_in 0) ≤ Nin) :
    ∃ S : RegProfileSolution P ε W,
      S.f0 = f0
        ∧ (∀ β : Fin d → ℕ, S.a 0 β = f_in β)
        ∧ (∀ t : ℝ, 0 ≤ t → ∀ k : LatticeVec d,
            ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m + 1),
              Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
                (sobolevWeight r k ξ * ‖S.a t α k ξ‖) ^ 2) volume)
        ∧ (∀ t : ℝ, 0 ≤ t → ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m + 1),
            weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
              (mixedCoeffUncurry (S.a t α)) ≠ ⊤) := by
  obtain ⟨S, hSf0, hinit, -, -, -, hB, hC, -, -, -, -, -⟩ :=
    exists_regProfileSolution_globalData13_extraMoment P hε hd hCW hgam W hW hWconj D GD
      hf0hom hf0conj hinconj hNin
  refine ⟨S, hSf0, hinit, ?_, fun t ht => hC t ht⟩
  intro t ht k α hα
  have hmeas : AEStronglyMeasurable (S.a t α k) (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    aestronglyMeasurable_slice_of_coeffMeasure (S.hmeas t α) k
  have hm : AEStronglyMeasurable (fun ξ : EuclideanSpace ℝ (Fin d) =>
      (sobolevWeight r k ξ * ‖S.a t α k ξ‖) ^ 2) volume :=
    (((measurable_sobolevWeight r k).aestronglyMeasurable.mul hmeas.norm).pow 2)
  refine Integrable.mono' (hB t ht k α hα) hm ?_
  filter_upwards with ξ
  have hs : 0 ≤ sobolevWeight r k ξ * ‖S.a t α k ξ‖ :=
    mul_nonneg (sobolevWeight_pos _ _ _).le (norm_nonneg _)
  have hw : sobolevWeight r k ξ
      ≤ sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k ξ :=
    sobolevWeight_le_sobolevGevreyWeight P t hr k ξ
  have hle := mul_le_mul_of_nonneg_right hw (norm_nonneg (S.a t α k ξ))
  rw [Real.norm_eq_abs, abs_pow, abs_of_nonneg hs]
  nlinarith

end

end Limit

end LandauDamping
