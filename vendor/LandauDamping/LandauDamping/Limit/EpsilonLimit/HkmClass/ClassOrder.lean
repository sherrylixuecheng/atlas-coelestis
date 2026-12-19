import LandauDamping.Limit.EpsilonLimit.HkmClass.LimitData
import LandauDamping.Limit.EpsilonLimit.HkmClass.MomentEquation
import LandauDamping.Limit.CauchyRepair.UniqClass

/-!
# R9 item (b), first half — the class's moment order is `LDParameters.m`, and it is lowerable

`MATH-R9-limit-class-membership` item (b) reads *"re-parametrize `UnregClass`/`HkmSolution` by
their own moment order instead of `⌊P.m⌋`"*.  This module measures that instruction and finds it
**already satisfied**: `Limit.UnregClass`, `Limit.xlowNorm` and `Limit.xmidNorm` carry their moment
range as `multiIndexLeDeg d ⌊P.m⌋`, `LDParameters.m`'s *only* side condition is
`LDParameters.hm : d/2 < m`, and every other quantity the uniqueness machine reads off `P` —
`P.s`, `P.sigma`, `Limit.lam`, `Limit.gevreySupOrder`, `Limit.q0Admissible` — is independent of
`m`.  So lowering `m` alone is legal, and it lowers exactly the moment range and nothing else.

That turns item (b)'s *class* half from a repository-wide re-parametrization into a one-line
change of parameter bundle: `Limit.momentOrderParameters`.

## What this module does and does not close

It closes the class-order half: `Limit.EpsilonLimitSetup.unregClass_solution_data` states the
seven **solution-side** fields of `Limit.UnregClass` in the class's own vocabulary, at the reduced
bundle, from the `ε`-limit family, unconditionally.

It does **not** construct a `Limit.UnregClass`, and the two obstructions that remain are named
here rather than left to be rediscovered:

* `UnregClass.hareg` is still `ContDiff ℝ ∞` of the zeroth fibre.  Item (a) of
  `MATH-R9-limit-class-membership` finitized `FieldTrace.S3RegX`'s own regularity clause, but the
  class carries a *separate* smoothness field, and the `ε` limit cannot satisfy it at any budget —
  the limiting fibre's `η`-derivatives are the limiting moments and the retained range is finite by
  design (`GATE P20-B` branch (B-γ)).  It has to be finitized the same way `S3RegX` was.
* `UnregProfileSolution.hvel` and `heqn` quantify over **all** multi-indices, and `hvel` over all
  times; the `ε` limit has the naming identity only on `multiIndexLeDeg d n` and only on `[0,T]`,
  and the equation only on `multiIndexLeDeg d n` and only on the **open** `(0,T)`
  (`MATH-P15E-pointwise-equation-endpoints`).  Truncating them needs a horizon-indexed sibling of
  the structure, the way `Limit.RegProfileSolutionOn` already is one for
  `Limit.RegProfileSolution`.

## The legacy sufficient order

`Limit.limitClassOrder` preserves the earlier conservative moment-order choice. After the
2026-09-06 continuity-base repair it is one below the largest order allowed by the `S3` bundle's
`n + 2 + q ≤ ⌊P.m⌋` (`EpsilonLimitSetup.s3RegX_limitCoeffRep`), which dominates the naming
identity's and the equation's `n + 1 + q ≤ ⌊P.m⌋` and the `L²`/finiteness/size data's `n + q ≤
⌊P.m⌋`.  At the cheapest admissible trace order `q = Limit.momentTraceOrder d = ⌊d/2⌋ + 1` that
gives `n = ⌊P.m⌋ - ⌊d/2⌋ - 4`, and the class's own `hq : d < 2n` then forces
`⌊P.m⌋ ≥ 2⌊d/2⌋ + 5` — the parameter requirement `m > d + 4` that
`MATH-R9-limit-class-membership` records.

## Interval and regime

One horizon time `t ∈ [0,T]`, every lattice mode, every velocity frequency, every Sobolev weight
order `ρ ≥ 0`; the moment range is `|β| ≤ n` with `n + 2 + q ≤ ⌊P.m⌋` and `d < 2q`.

## Source

`_formalization/r9_moment_range_reparam.blueprint.md` Stage 1; register entry
`MATH-R9-limit-class-membership` item (b).
-/

namespace LandauDamping

namespace Limit

open CoordSobolev CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox Set

open scoped ContDiff ENNReal

noncomputable section

variable {d : ℕ}

/-! ## The reduced parameter bundle -/

/-- **`P` with its velocity-moment order lowered to `n`.**

`LDParameters.m` is the *only* carrier of the retained moment range — `Limit.xlowNorm`,
`Limit.xmidNorm` and every `multiIndexLeDeg d ⌊P.m⌋` in `Limit.UnregClass` read it and nothing
else — and its only side condition is `hm : d/2 < m`.  So this is a well-formed parameter bundle
whenever `n > d/2`, and it agrees with `P` on every field the analysis reads.

Faithfulness: exact (a re-indexing of a landed structure; no source label). -/
def momentOrderParameters (P : LDParameters d) (n : ℕ) (hn : (d : ℝ) / 2 < (n : ℝ)) :
    LDParameters d :=
  { P with m := (n : ℝ), hm := hn }

variable {P : LDParameters d} {n : ℕ} {hn : (d : ℝ) / 2 < (n : ℝ)}

@[simp] theorem momentOrderParameters_m (P : LDParameters d) (n : ℕ)
    (hn : (d : ℝ) / 2 < (n : ℝ)) : (momentOrderParameters P n hn).m = (n : ℝ) := rfl

@[simp] theorem momentOrderParameters_s (P : LDParameters d) (n : ℕ)
    (hn : (d : ℝ) / 2 < (n : ℝ)) : (momentOrderParameters P n hn).s = P.s := rfl

@[simp] theorem momentOrderParameters_sigma (P : LDParameters d) (n : ℕ)
    (hn : (d : ℝ) / 2 < (n : ℝ)) : (momentOrderParameters P n hn).sigma = P.sigma := rfl

/-- The reduced bundle's retained range is literally `n`. -/
@[simp] theorem floor_momentOrderParameters_m (P : LDParameters d) (n : ℕ)
    (hn : (d : ℝ) / 2 < (n : ℝ)) :
    Nat.floor (momentOrderParameters P n hn).m = n := by
  rw [momentOrderParameters_m, Nat.floor_natCast]

/-- The Gevrey radius does not see the moment order. -/
@[simp] theorem lam_momentOrderParameters (P : LDParameters d) (n : ℕ)
    (hn : (d : ℝ) / 2 < (n : ℝ)) (t : ℝ) :
    lam (momentOrderParameters P n hn) t = lam P t := rfl

/-- Nor does `q₀`-admissibility, whose only parameter is `P.sigma`. -/
theorem q0Admissible_momentOrderParameters (P : LDParameters d) (n : ℕ)
    (hn : (d : ℝ) / 2 < (n : ℝ)) (q0 : ℝ) :
    q0Admissible (momentOrderParameters P n hn) q0 ↔ q0Admissible P q0 := Iff.rfl

/-- `X_low` at the reduced bundle is the moment sum truncated at `n`, which is the whole point. -/
theorem xlowNorm_momentOrderParameters (P : LDParameters d) (n : ℕ)
    (hn : (d : ℝ) / 2 < (n : ℝ)) (q : ℝ) (a : (Fin d → ℕ) → CoeffIndex d d → ℂ) :
    xlowNorm (momentOrderParameters P n hn) q a
      = ∑ α ∈ multiIndexLeDeg d n, sobolevNormQ q (a α) := by
  rw [xlowNorm, floor_momentOrderParameters_m]

/-- `X_mid` at the reduced bundle, likewise. -/
theorem xmidNorm_momentOrderParameters (P : LDParameters d) (n : ℕ)
    (hn : (d : ℝ) / 2 < (n : ℝ)) (q0 : ℝ) (a : (Fin d → ℕ) → CoeffIndex d d → ℂ) :
    xmidNorm (momentOrderParameters P n hn) q0 a
      = ∑ α ∈ multiIndexLeDeg d n, sobolevNormQ (pmidOf q0 d) (a α) :=
  xlowNorm_momentOrderParameters P n hn _ a

/-- Truncating a moment range can only decrease `X_low`: every summand is a norm. -/
theorem xlowNorm_momentOrderParameters_le (P : LDParameters d) (n : ℕ)
    (hn : (d : ℝ) / 2 < (n : ℝ)) (hle : n ≤ Nat.floor P.m) (q : ℝ)
    (a : (Fin d → ℕ) → CoeffIndex d d → ℂ) :
    xlowNorm (momentOrderParameters P n hn) q a ≤ xlowNorm P q a := by
  rw [xlowNorm_momentOrderParameters, xlowNorm]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro α hα
    rw [mem_multiIndexLeDeg] at hα ⊢
    omega
  · intro α _ _
    exact sobolevNormQ_nonneg q (a α)

/-- The same for `X_mid`, which is what `UnregClass.hbound`/`hf0bound` are stated in. -/
theorem xmidNorm_momentOrderParameters_le (P : LDParameters d) (n : ℕ)
    (hn : (d : ℝ) / 2 < (n : ℝ)) (hle : n ≤ Nat.floor P.m) (q0 : ℝ)
    (a : (Fin d → ℕ) → CoeffIndex d d → ℂ) :
    xmidNorm (momentOrderParameters P n hn) q0 a ≤ xmidNorm P q0 a :=
  xlowNorm_momentOrderParameters_le P n hn hle _ a

/-! ## The legacy sufficient order -/

/-- **A sufficient moment order the `ε` limit controls**, at the cheapest admissible trace order
`q = ⌊d/2⌋ + 1`.

The `- (⌊d/2⌋ + 4)` is the old `q + 3` choice, retained for compatibility. The sharpened `S3`
bundle now needs only `n + 2 + q ≤ ⌊P.m⌋`; callers can use that larger order directly rather than
this conservative helper. -/
def limitClassOrder (d mm : ℕ) : ℕ := mm - (d / 2 + 4)

/-- The budget the `S3` bundle asks for, at the sharp order — the arithmetic that makes
`limitClassOrder` usable. -/
theorem limitClassOrder_budget {mm : ℕ} (h : d / 2 + 4 ≤ mm) :
    limitClassOrder d mm + 3 + momentTraceOrder d ≤ mm := by
  rw [limitClassOrder, momentTraceOrder]
  omega

/-- **`d < 2n` at the sharp order, exactly when `⌊P.m⌋ ≥ 2⌊d/2⌋ + 5`** — the parameter
requirement `MATH-R9-limit-class-membership` records as `m > d + 4`.  It is `m ≥ d + 5` for even
`d` and `m ≥ d + 4` for odd `d`; `m > d + 4` covers both. -/
theorem lt_two_mul_limitClassOrder {mm : ℕ} (h : 2 * (d / 2) + 5 ≤ mm) :
    d < 2 * limitClassOrder d mm := by
  rw [limitClassOrder]
  omega

/-- Below that threshold this particular conservative order is not admissible. This says nothing
about the necessity of that threshold for uniqueness or for a sharper order choice. -/
theorem not_lt_two_mul_limitClassOrder {mm : ℕ} (h : mm < 2 * (d / 2) + 5) :
    ¬ d < 2 * limitClassOrder d mm := by
  rw [limitClassOrder]
  omega

/-! ## The solution-side class fields, at the reduced bundle -/

/-- **`Limit.UnregClass`'s seven solution-side fields, at the `ε`-limit family, at the reduced
parameter bundle, in the class's own vocabulary.**

In order: `hq`, `hbconj`, `hS3`-shape at an arbitrary weight `ρ` (of which `hS3` and `hS3mid` are
the cases `ρ = q₀` and `ρ = p_mid`), `hL2`, `hfin`, `hbound`, and the truncated `hvel` the class's
`UnregProfileSolution` index would carry.  Everything is read at
`P' = Limit.momentOrderParameters P n hn`, whose retained range is `n` by
`floor_momentOrderParameters_m`, so each conjunct is *literally* the class field's statement rather
than a near-miss at a different index set.

This is `EpsilonLimitSetup.limitMomentRep_class_data` re-read at `P'`; the analytic content is
entirely that theorem's, and what is added is the signature match.

**Not included, and both are the residual of `MATH-R9-limit-class-membership` item (b):**
`UnregClass.hareg` (still `ContDiff ℝ ∞`, unsatisfiable at the limit at any budget) and the
equilibrium-side `hf0meas`/`hf0fin`/`hf0bound`.  See the module docstring.

Faithfulness: weaker: these are `Limit.UnregClass`'s solution-side fields at the **reduced** bundle
`momentOrderParameters P n hn` with `n + 2 + q ≤ ⌊P.m⌋`, not at `P` itself, and the class's own
`hareg` and equilibrium-side fields are absent. -/
theorem EpsilonLimitSetup.unregClass_solution_data (D : EpsilonLimitSetup P)
    (hconj : ∀ eps : ℝ, 0 < eps → ∀ (s : ℝ) (k : LatticeVec d)
      (eta : EuclideanSpace ℝ (Fin d)),
      (D.S eps).a s 0 (-k) (-eta) = (starRingEnd ℂ) ((D.S eps).a s 0 k eta))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) D.T) {q : ℕ} (hq : d < 2 * q)
    (hn : (d : ℝ) / 2 < (n : ℝ)) (hbudget : n + 2 + q ≤ Nat.floor P.m)
    {rho : ℝ} (hrho : 0 ≤ rho) :
    letI P' := momentOrderParameters P n hn
    d < 2 * Nat.floor P'.m
      ∧ (∀ (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)),
          D.limitCoeffRep t (-k) (-eta) = (starRingEnd ℂ) (D.limitCoeffRep t k eta))
      ∧ (∀ k : LatticeVec d, S3RegX (Nat.floor P'.m) (fun zeta : X d =>
          ((sobolevGevreyWeight rho 0 0 k (xToEuclidean zeta) : ℝ) : ℂ)
            * D.limitCoeffRep t k (xToEuclidean zeta)))
      ∧ (∀ k : LatticeVec d, ∀ beta ∈ multiIndexLeDeg d (Nat.floor P'.m),
          Integrable (fun xi : EuclideanSpace ℝ (Fin d) =>
              (sobolevGevreyWeight rho 0 0 k xi * ‖D.limitMomentRep beta t k xi‖) ^ 2)
            (volume : Measure (EuclideanSpace ℝ (Fin d))))
      ∧ (∀ beta ∈ multiIndexLeDeg d (Nat.floor P'.m),
          weightedCoeffSq (sobolevWeight rho)
            (mixedCoeffUncurry (D.limitMomentRep beta t)) ≠ ⊤)
      ∧ xlowNorm P' rho (fun beta => mixedCoeffUncurry (D.limitMomentRep beta t))
          ≤ ((multiIndexLeDeg d n).card : ℝ)
              * Real.sqrt (gevreyCoeffBound d (gevreyMomentSupConst d P q t D.M)
                  (lam P t) P.s rho)
      ∧ IsVelocityMomentFamilyOn (multiIndexLeDeg d (Nat.floor P'.m))
          (fun beta => D.limitMomentRep beta t) := by
  obtain ⟨hvel, hcnj, hS3, hL2, hfin, hbd⟩ :=
    D.limitMomentRep_class_data hconj ht hq hbudget hrho
  refine ⟨?_, hcnj, ?_, ?_, ?_, ?_, ?_⟩
  · rw [floor_momentOrderParameters_m]
    exact_mod_cast (by
      have := hn
      have hcast : (d : ℝ) < 2 * (n : ℝ) := by linarith
      exact_mod_cast hcast : d < 2 * n)
  · rw [floor_momentOrderParameters_m]
    exact hS3
  · rw [floor_momentOrderParameters_m]
    exact fun k beta hbeta => hL2 beta hbeta k
  · rw [floor_momentOrderParameters_m]
    exact hfin
  · rw [xlowNorm_momentOrderParameters]
    exact hbd
  · rw [floor_momentOrderParameters_m]
    exact hvel

end

end Limit

end LandauDamping
