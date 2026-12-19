import LandauDamping.Limit.EpsilonLimit.HkmClass.MomentSupFinite
import LandauDamping.Limit.EpsilonLimit.HkmClass.ClassOrder
import LandauDamping.Limit.CauchyRepair.ShearLicense
import LandauDamping.Limit.CauchyRepair.UniqData

/-!
# R9 item (b3) — the ten `ShearSummable` licences, **derived** from `Limit.UnregClass`

`MATH-P15a-uniqueness-assembly` residual (a) records that `Limit.UnregDiffLicense`'s ten
`Limit.ShearSummable` fields and its `Limit.CancelLicense` are *hypotheses, not consequences*, and
prices deriving them at 400–600 lines of fibre-`L²` bounds, a Cauchy–Schwarz in `η` and a weighted
`ℓ¹` mode sum.  Its own 2026-08-28 amendment adds that this route "was **not** the route that
worked" even at `ε > 0`, and prescribes the fix: *"price one extra order of decay into the class's
size data before starting"*.

**That order was already paid, by P19.**  The class carries its `L²` and size data at the
intermediate order `p_mid = q₀ + d + 1` (`Limit.pmidOf`), which is `d + 1` orders above the order
`q₀` the estimates consume — and `d + 1` is exactly the Cauchy–Schwarz order the Sobolev sup
embedding spends.  So `Limit.UnregClass` does supply a `(k, η)`-**uniform pointwise** envelope of
every retained moment, and not merely the integrated control the register entry attributes to an
`X_low` class:

    ‖â_β(t, k, η)‖  ≤  C_sup(d, q, 0, 0, q₀)·M ,      |β| + q ≤ ⌊m⌋ ,  d < 2q ,  t ∈ [0,T] .

That is `Limit.UnregClass.norm_moment_le` below.  Once it is in hand the ten summability licences
are not analysis at all — they are `Limit.shearSummable_of_shift_bound` applied ten times, because
the streaming symbol is `l`-independent after the shift (`Nonlinear.dtSymbol_shift`) and the field's
`ℓ¹` lattice mass is the landed `Limit.bareField_modeSums`.  The three `∇_v f̂⁰` slots need even
less: the equilibrium is homogeneous, so their lattice sum has one term
(`Limit.shearSummable_gradVCoeff_of_zeroMode`).

## The one genuine cost: the trace budget shortens the moment range

`FieldTrace.fiber_sup_le_moment_sum_on` buys a pointwise value at `β` with the `L²` fibres of the
whole block `β + γ`, `|γ| ≤ q`, and it needs `d < 2q`.  So the envelope exists on the range
`|β| + q ≤ ⌊m⌋`, **not** on the full retained range — the same shortening
`MATH-R9-limit-class-membership` records for the `ε` limit, and it is paid the same way: the
licences are produced at the reduced bundle `Limit.momentOrderParameters P n hn`, whose retained
range is `|α| ≤ n`.  Since `Limit.hkm_profileReconstruction_eq` reads the uniqueness conclusion at
`α = 0` only, a reduced moment range costs nothing physically.

## What this module does **not** do, stated plainly

`Limit.CancelLicense` — the eleventh field `hcancel` — is **not** derived here and remains a
hypothesis of `unregDiffLicense_of_class`.  Two of its nine slots are: `h1` and `h2`, the two
summability licences of the weighted shear split, follow from the *weighted* form of the same
envelope (`UnregClass.envBound_moment`, `cancelLicense_h1_of_class`,
`cancelLicense_h2_of_class`).  The remaining seven are measure-theoretic — Bochner integrability
of an `η`-integral and of a `tsum`, absolute summability over the orbit, and product-measure
measurability of `Limit.commCoeff` — and are a separate packet.  Nor is residual (b)'s energy
majorant derived: it needs `2q₀ + d` orders of two-sided pointwise decay and this envelope supplies
`2q₀`, a shortfall of exactly `d` that the class's data cannot cover.  See the register entry
`MATH-P15a-uniqueness-assembly` for the measurement.

## Interval and regime

The horizon `[0, T]`, every reduced multi-index `|α| ≤ n` with `n + q ≤ ⌊P.m⌋` and `d < 2q`, every
lattice mode, every velocity frequency, every component.  The envelope constant
`C_sup(d, q, 0, 0, q₀)·M` is bound outside every quantifier over `t`, `β`, `k`, `η`.

## Source

`IntakeTex/P15a_cauchy_repair_pedantic.tex`, the summability licences of `eq:P15a-diff` and
`eq:P15a-exact-cancel`.  Register entries `MATH-P15a-uniqueness-assembly` (residual (a)),
`MATH-P18-shearsummable-reg`, `MATH-R9-limit-class-membership`.
-/

namespace LandauDamping

namespace Limit

open CoordSobolev CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

open scoped ContDiff ENNReal

noncomputable section

variable {d : ℕ}

section ClassEnvelope

variable {P : LDParameters d} {W : LatticeVec d → ℂ} {q0 T M C_W gamma : ℝ} {N : ℕ}
  {U U' : UnregProfileSolution P W}

/-! ## The class's pointwise envelope -/

/-- **The uniform pointwise envelope of a class member's retained moments.**

    ‖â_β(t, k, η)‖  ≤  C_sup(d, q, 0, 0, q₀)·M ,     |β| + q ≤ ⌊m⌋ ,  d < 2q ,  t ∈ [0,T] .

Every hypothesis of `Limit.norm_moment_le_xlowNorm_of_le` is a class field read verbatim: the
naming equations are `UnregProfileSolution.hvel` truncated, the finite regularity is
`UnregClass.hareg` (whose budget `⌊m⌋ + 2` is *exactly* what the shift chain needs, with nothing to
spare and nothing wasted), the fibre measurability is `UnregProfileSolution.measFibre`, the
intermediate-order `L²` datum is `UnregClass.hL2mid` and the finiteness is `UnregClass.hfin0`.  The
size step is `UnregClass.hbound0`.

⚠ **This is the statement `MATH-P15a-uniqueness-assembly` residual (b)'s narrowing says an `X_low`
class cannot make** — *"an `X_low` class supplies an INTEGRATED majorant and the interchange wants
a `(k, η)`-UNIFORM POINTWISE one"*.  It can, on the shortened range `|β| + q ≤ ⌊m⌋`, because the
class also carries the naming equations and the `S3` bundle, which is what turns an integrated
bound into a pointwise one.  What it cannot do is reach the *top* of the retained range: the trace
costs `q > d/2` moments, and that is the shortening this module pays for by reducing the bundle.

Faithfulness: exact (`lem:P11-sup` read at a class member; no source label). -/
theorem UnregClass.norm_moment_le (CU : UnregClass P W q0 T M C_W gamma N U)
    {q : ℕ} (hq : d < 2 * q) {beta : Fin d → ℕ} (hbeta : (∑ i, beta i) + q ≤ Nat.floor P.m)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) (k : LatticeVec d)
    (eta : EuclideanSpace ℝ (Fin d)) :
    ‖U.a t beta k eta‖ ≤ Csup d q 0 0 q0 * M := by
  have htrace := norm_moment_le_xlowNorm_of_le P CU.hq0.pos.le (q := q)
    (N := Nat.floor P.m + 2) hq (U.a t)
    (isVelocityMomentFamilyOn_of_full _ (U.hvel t)) (CU.hareg t)
    (fun α _ => U.measFibre t α)
    (fun α hα k' => CU.hL2mid t k' α hα) (CU.hfin0 t) hbeta (by omega) k eta
  refine htrace.trans ?_
  exact mul_le_mul_of_nonneg_left (CU.hbound0 t ht) (Csup_pos d q hq 0 0 q0).le

/-- **The uniform pointwise envelope of the difference of two class members**, by the triangle
inequality on two copies of `UnregClass.norm_moment_le`.  No trace is run a second time.

Faithfulness: exact (helper; no source label). -/
theorem norm_diff_moment_le (CU : UnregClass P W q0 T M C_W gamma N U)
    (CU' : UnregClass P W q0 T M C_W gamma N U')
    {q : ℕ} (hq : d < 2 * q) {beta : Fin d → ℕ} (hbeta : (∑ i, beta i) + q ≤ Nat.floor P.m)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) (k : LatticeVec d)
    (eta : EuclideanSpace ℝ (Fin d)) :
    ‖(U.a t - U'.a t) beta k eta‖ ≤ 2 * (Csup d q 0 0 q0 * M) := by
  have h1 := CU.norm_moment_le hq hbeta ht k eta
  have h2 := CU'.norm_moment_le hq hbeta ht k eta
  have hsub : (U.a t - U'.a t) beta k eta = U.a t beta k eta - U'.a t beta k eta := rfl
  rw [hsub]
  refine (norm_sub_le _ _).trans ?_
  linarith

/-! ## The weighted envelope, and the two summability slots of `Limit.CancelLicense` -/

/-- **The class member's retained moments carry a pointwise envelope at order `q₀`.**

    ⟨k, η⟩^{q₀}·‖â_β(t, k, η)‖  ≤  C_sup(d, q, 0, 0, q₀)·M ,    |β| + q ≤ ⌊m⌋ , d < 2q, t ∈ [0,T].

This is `Limit.EnvBound q₀ (C_sup·M) (U.a t β)` written out — the `(k, η)`-uniform *pointwise*
majorant, as opposed to the integrated `X_low` control the class states.  The weight is what makes
it usable inside `Limit.CancelLicense`, whose summands carry `⟨k−l, η−tl⟩^{q₀}` explicitly.

Faithfulness: exact (`lem:P11-sup` at a class member, weight kept; no source label). -/
theorem UnregClass.envBound_moment (CU : UnregClass P W q0 T M C_W gamma N U)
    {q : ℕ} (hq : d < 2 * q) {beta : Fin d → ℕ} (hbeta : (∑ i, beta i) + q ≤ Nat.floor P.m)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) (k : LatticeVec d)
    (eta : EuclideanSpace ℝ (Fin d)) :
    mixedBracket k eta ^ q0 * ‖U.a t beta k eta‖ ≤ Csup d q 0 0 q0 * M := by
  have htrace := sobolevWeight_mul_norm_moment_le_xlowNorm_of_le P (q0 := q0) (q := q)
    (N := Nat.floor P.m + 2) hq (U.a t)
    (isVelocityMomentFamilyOn_of_full _ (U.hvel t)) (CU.hareg t)
    (fun α _ => U.measFibre t α)
    (fun α hα k' => CU.hL2mid t k' α hα) (CU.hfin0 t) hbeta (by omega) k eta
  rw [sobolevWeight_apply] at htrace
  exact htrace.trans (mul_le_mul_of_nonneg_left (CU.hbound0 t ht) (Csup_pos d q hq 0 0 q0).le)

/-- **The difference of two class members carries the same envelope, doubled**, by the triangle
inequality.  Nothing is re-traced. -/
theorem envBound_diff_moment (CU : UnregClass P W q0 T M C_W gamma N U)
    (CU' : UnregClass P W q0 T M C_W gamma N U')
    {q : ℕ} (hq : d < 2 * q) {beta : Fin d → ℕ} (hbeta : (∑ i, beta i) + q ≤ Nat.floor P.m)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) (k : LatticeVec d)
    (eta : EuclideanSpace ℝ (Fin d)) :
    mixedBracket k eta ^ q0 * ‖U.a t beta k eta - U'.a t beta k eta‖
      ≤ 2 * (Csup d q 0 0 q0 * M) := by
  have h1 := CU.envBound_moment hq hbeta ht k eta
  have h2 := CU'.envBound_moment hq hbeta ht k eta
  have hb : (0 : ℝ) ≤ mixedBracket k eta ^ q0 :=
    Real.rpow_nonneg (mixedBracket_nonneg k eta) q0
  have htri : ‖U.a t beta k eta - U'.a t beta k eta‖
      ≤ ‖U.a t beta k eta‖ + ‖U'.a t beta k eta‖ := norm_sub_le _ _
  nlinarith [mul_le_mul_of_nonneg_left htri hb]

/-! ## The field's `ℓ¹` lattice mass, from the class -/

/-- **The `ℓ¹` lattice mass of a class member's bare field.**  `Limit.bareField_modeSums`'s first
conjunct at the class's own data; nothing new. -/
theorem UnregClass.summable_bareFieldCoeff (CU : UnregClass P W q0 T M C_W gamma N U) (t : ℝ)
    (j : Fin d) :
    Summable fun l : LatticeVec d => ‖bareFieldCoeff W (U.a t 0) t l j‖ :=
  (bareField_modeSums P CU.hq CU.hq0 CU.hCW CU.hgam W CU.hW (U.a t)
    (isVelocityMomentFamilyOn_of_full _ (U.hvel t)) (CU.hS3 t)
    (fun k => CU.hL2low t k) (CU.hfin0 t) t j).1

/-- **The `ℓ¹` lattice mass of the difference field.**  The same lemma at the difference family,
whose four data slots are `CauchyRepair/UniqData.lean`'s `diff_*`. -/
theorem summable_bareFieldCoeff_diff (CU : UnregClass P W q0 T M C_W gamma N U)
    (CU' : UnregClass P W q0 T M C_W gamma N U') (t : ℝ) (j : Fin d) :
    Summable fun l : LatticeVec d => ‖bareFieldCoeff W ((U.a t - U'.a t) 0) t l j‖ :=
  (bareField_modeSums P CU.hq CU.hq0 CU.hCW CU.hgam W CU.hW (U.a t - U'.a t)
    (diff_isVelocityMomentFamilyOn CU CU' t) (diff_S3RegX CU CU' t)
    (fun k => diff_integrable CU CU' t k) (diff_fin0 CU CU' t) t j).1

/-- **`Limit.CancelLicense.h1` at the pair, derived.**  The top-order half of the weighted shear
split is summable, from the class's envelope at order `q₀`. -/
theorem cancelLicense_h1_of_class (CU : UnregClass P W q0 T M C_W gamma N U)
    (CU' : UnregClass P W q0 T M C_W gamma N U')
    {q : ℕ} (hq : d < 2 * q) {α : Fin d → ℕ} (hα : (∑ i, α i) + q ≤ Nat.floor P.m)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) (k : LatticeVec d)
    (eta : EuclideanSpace ℝ (Fin d)) :
    Summable fun l : LatticeVec d => ∑ j : Fin d,
      bareFieldCoeff W (U'.a t 0) t l j * Nonlinear.dtSymbol t k eta j
        * ((mixedBracket (k - l) (eta - t • latticeToEuclidean l) ^ q0 : ℝ) : ℂ)
        * (U.a t α - U'.a t α) (k - l) (eta - t • latticeToEuclidean l) :=
  summable_weightedShear_of_envBound (S := 2 * (Csup d q 0 0 q0 * M))
    (CU'.summable_bareFieldCoeff t)
    (fun k' eta' => envBound_diff_moment CU CU' hq hα ht k' eta') k eta

/-- **`Limit.CancelLicense.h2` at the pair, derived.**  The commutator half of the weighted shear
split is summable, from the same envelope. -/
theorem cancelLicense_h2_of_class (CU : UnregClass P W q0 T M C_W gamma N U)
    (CU' : UnregClass P W q0 T M C_W gamma N U')
    {q : ℕ} (hq : d < 2 * q) {α : Fin d → ℕ} (hα : (∑ i, α i) + q ≤ Nat.floor P.m)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) (k : LatticeVec d)
    (eta : EuclideanSpace ℝ (Fin d)) :
    Summable fun l : LatticeVec d => ∑ j : Fin d,
      bareFieldCoeff W (U'.a t 0) t l j * Nonlinear.dtSymbol t k eta j
        * ((mixedBracket k eta ^ q0
            - mixedBracket (k - l) (eta - t • latticeToEuclidean l) ^ q0 : ℝ) : ℂ)
        * (U.a t α - U'.a t α) (k - l) (eta - t • latticeToEuclidean l) :=
  summable_commShear_of_envBound (S := 2 * (Csup d q 0 0 q0 * M)) CU.hq0.pos.le
    (CU'.summable_bareFieldCoeff t)
    (fun k' eta' => envBound_diff_moment CU CU' hq hα ht k' eta') k eta

end ClassEnvelope

/-! ## The bundle re-index -/

/-- **A `Limit.UnregProfileSolution` does not depend on its parameter bundle.**

Every field of the structure is a statement about `a`, `f0` and `W` alone — the naming equations,
the equilibrium's homogeneity, product-measure measurability and `eq:unreg-profile` itself.  `P` is
a phantom parameter, carried so that the *class* indexed by the solution can read `P.m`.  So a
solution transports along any change of bundle, in particular along
`Limit.momentOrderParameters`, which is how the licences below are stated on a shortened moment
range.

Faithfulness: exact (a re-index with no mathematical content; no source label). -/
def UnregProfileSolution.reindex {P P' : LDParameters d} {W : LatticeVec d → ℂ}
    (U : UnregProfileSolution P W) : UnregProfileSolution P' W where
  a := U.a
  f0 := U.f0
  hf0vel := U.hf0vel
  hf0hom := U.hf0hom
  hvel := U.hvel
  hmeas := U.hmeas
  heqn := U.heqn

@[simp] theorem UnregProfileSolution.reindex_a {P P' : LDParameters d} {W : LatticeVec d → ℂ}
    (U : UnregProfileSolution P W) :
    (U.reindex (P' := P')).a = U.a := rfl

@[simp] theorem UnregProfileSolution.reindex_f0 {P P' : LDParameters d} {W : LatticeVec d → ℂ}
    (U : UnregProfileSolution P W) :
    (U.reindex (P' := P')).f0 = U.f0 := rfl

/-! ## The ten licences -/

section Licence

variable {P : LDParameters d} {W : LatticeVec d → ℂ} {q0 T M C_W gamma : ℝ} {N : ℕ}
  {U U' : UnregProfileSolution P W}

/-- **`MATH-P15a-uniqueness-assembly` residual (a), the `ShearSummable` half — derived.**

The ten `Limit.ShearSummable` fields of `Limit.UnregDiffLicense` are constructed from the size and
regularity data of the two class memberships, on the reduced moment range `|α| ≤ n` of the bundle
`Limit.momentOrderParameters P n hn`, for any `n` and any trace order `q` with `n + q ≤ ⌊P.m⌋` and
`d < 2q`.  `hcancel` — `Limit.CancelLicense`, i.e. `eq:P15a-exact-cancel`'s eight analytic slots
plus product-measure measurability of `Limit.commCoeff` — is the **only** remaining hypothesis, and
is deliberately left as one.

The three groups, and what each costs:

* the three `∇_v f̂⁰` slots (`hgradU`, `hgradU'`, `hgradDiff`) are free from the equilibrium's
  homogeneity — the lattice sum has one term;
* the five `𝒟ₜ` slots (`hmomUU`, `hmomU'U`, `hmomU'U'`, `hmomDiff`, `hmomTail`) and the top-order
  transport slot `hmomTop` are the shear criterion at the class envelope, with the streaming symbol
  moved to the outer frequency by `Nonlinear.dtSymbol_shift`;
* the lower-moment remainder `hmomLow` is the criterion with no symbol at all.

Faithfulness: weaker: the moment range is the reduced `|α| ≤ n` of
`Limit.momentOrderParameters P n hn` rather than the class's own `|α| ≤ ⌊P.m⌋` — the Sobolev sup
trace costs `q > d/2` velocity moments, so the pointwise envelope exists only on
`|α| + q ≤ ⌊P.m⌋` — and `Limit.CancelLicense` is still assumed rather than derived. -/
theorem unregDiffLicense_of_class (CU : UnregClass P W q0 T M C_W gamma N U)
    (CU' : UnregClass P W q0 T M C_W gamma N U') {n q : ℕ} (hq : d < 2 * q)
    (hbudget : n + q ≤ Nat.floor P.m) (hn : (d : ℝ) / 2 < (n : ℝ))
    (hcancel : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ α ∈ multiIndexLeDeg d n,
      CancelLicense q0 t (bareFieldCoeff W (U'.a t 0) t) (U.a t α - U'.a t α)) :
    UnregDiffLicense (momentOrderParameters P n hn) W q0 T
      (U.reindex (P' := momentOrderParameters P n hn))
      (U'.reindex (P' := momentOrderParameters P n hn)) := by
  classical
  -- the reduced range, spelled once
  have hrange : ∀ {α : Fin d → ℕ},
      α ∈ multiIndexLeDeg d (Nat.floor (momentOrderParameters P n hn).m) →
        (∑ i, α i) + q ≤ Nat.floor P.m := by
    intro α hα
    rw [floor_momentOrderParameters_m, mem_multiIndexLeDeg] at hα
    omega
  have hlow : ∀ {α : Fin d → ℕ},
      α ∈ multiIndexLeDeg d (Nat.floor (momentOrderParameters P n hn).m) →
        ∀ j : Fin d,
          (∑ i, (α - Pi.single j (1 : ℕ) : Fin d → ℕ) i) + q ≤ Nat.floor P.m :=
    fun hα j => hrange (mem_multiIndexLeDeg_sub_single hα j)
  -- the equilibrium slots, from homogeneity alone
  have hgrad : ∀ (E : LatticeVec d → Fin d → ℂ) (t : ℝ) (α : Fin d → ℕ),
      ShearSummable t E (gradVCoeff U.f0 α) := fun E t α =>
    shearSummable_gradVCoeff_of_zeroMode t E U.f0 α U.hf0hom
  refine
    { hgradU := fun t _ α _ => hgrad _ t α
      hgradU' := fun t _ α _ => hgrad _ t α
      hgradDiff := fun t _ α _ => hgrad _ t α
      hmomUU := ?_, hmomU'U := ?_, hmomU'U' := ?_, hmomDiff := ?_, hmomTail := ?_
      hmomTop := ?_, hmomLow := ?_
      hcancel := ?_ }
  · intro t ht α hα
    exact shearSummable_dtMoment (B := Csup d q 0 0 q0 * M) (CU.summable_bareFieldCoeff t)
      (fun k eta => CU.norm_moment_le hq (hrange hα) ht k eta)
      (fun j k eta => CU.norm_moment_le hq (hlow hα j) ht k eta)
  · intro t ht α hα
    exact shearSummable_dtMoment (B := Csup d q 0 0 q0 * M) (CU'.summable_bareFieldCoeff t)
      (fun k eta => CU.norm_moment_le hq (hrange hα) ht k eta)
      (fun j k eta => CU.norm_moment_le hq (hlow hα j) ht k eta)
  · intro t ht α hα
    exact shearSummable_dtMoment (B := Csup d q 0 0 q0 * M) (CU'.summable_bareFieldCoeff t)
      (fun k eta => CU'.norm_moment_le hq (hrange hα) ht k eta)
      (fun j k eta => CU'.norm_moment_le hq (hlow hα j) ht k eta)
  · intro t ht α hα
    exact shearSummable_dtMoment (B := Csup d q 0 0 q0 * M)
      (summable_bareFieldCoeff_diff CU CU' t)
      (fun k eta => CU.norm_moment_le hq (hrange hα) ht k eta)
      (fun j k eta => CU.norm_moment_le hq (hlow hα j) ht k eta)
  · intro t ht α hα
    exact shearSummable_dtMoment (B := 2 * (Csup d q 0 0 q0 * M))
      (CU'.summable_bareFieldCoeff t)
      (fun k eta => norm_diff_moment_le CU CU' hq (hrange hα) ht k eta)
      (fun j k eta => norm_diff_moment_le CU CU' hq (hlow hα j) ht k eta)
  · intro t ht α hα
    exact shearSummable_dtMul (B := 2 * (Csup d q 0 0 q0 * M)) (CU'.summable_bareFieldCoeff t)
      (fun k eta => norm_diff_moment_le CU CU' hq (hrange hα) ht k eta)
  · intro t ht α hα
    exact shearSummable_lowerMoment (B := 2 * (Csup d q 0 0 q0 * M))
      (CU'.summable_bareFieldCoeff t)
      (fun j k eta => norm_diff_moment_le CU CU' hq (hlow hα j) ht k eta)
  · intro t ht α hα
    rw [floor_momentOrderParameters_m] at hα
    exact hcancel t ht α hα

end Licence

end

end Limit

end LandauDamping
