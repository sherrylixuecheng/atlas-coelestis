import LandauDamping.Gevrey.BootstrapQuantities
import LandauDamping.Gevrey.Background.Estimate.Pairing
import LandauDamping.Volterra.DensityDecayTransfer.Basic

/-!
# The two weight ratios along the density trace (P10 Layer B.2)

The whole new content of P10's Layer B.2: the transported weight
`⟨t⟩^b·𝒜(t,k,kt) / (⟨τ⟩^b·𝒜(τ,k,kτ))` is bounded by a function of the **time separation alone**.

* `one_le_streamSymbolA`, `one_le_jbr_rpow_mul_streamSymbolA`, `abs_le_weighted` —
  `lem:P10-A-ge-one`/`eq:P10-dominated`: both weights are `≥ 1`, so the unweighted modulus is
  dominated by the weighted one.
* `streamSymbolA_ratio_le` — `lem:P10-ratio-A`/`eq:P10-ratio-A`:
  `𝒜(t,k,kt)/𝒜(τ,k,kτ) ≤ e^{λ̄x^s}(1+x)^σ` with `x = |k|(t-τ)` and `λ̄ = λ(0)` **exactly** (no
  implicit constant).
* `streamSymbolA_ratio_le_A_ratio` — the same two steps stopping one line earlier, which is what
  makes the landed constant-`λ` `Volterra.A_ratio_le` (hence
  `CylinderFourier.sobolevGevreyWeight_onLine_ratio_le`) reusable at the repository's
  *time-dependent* radius `lam P`.
* `jbr_ratio_le` — `lem:P10-ratio-t`: `⟨t⟩^b/⟨τ⟩^b ≤ (1+(t-τ))^b`.

## Why the naive reduction to the frozen-`λ` layer fails

`Volterra.A σ lam s k t` takes `lam : ℝ`, a **constant**, and `AnalysisBase` carries no
decaying-radius weight; time enters its weight only through `η = t•k`. The obvious reduction
`e^{λ(t)⟨W_t⟩^s − λ(τ)⟨W_τ⟩^s} ≤ e^{λ̄⟨W_t⟩^s − λ̄⟨W_τ⟩^s}` would need `λ(τ) ≥ λ(0)`, which is
**false** for `τ > 0`. The correct route is the source's Step 2, isolated here as
`lam_mul_streamBracket_increment_le`:

    λ(t)⟨W_t⟩^s − λ(τ)⟨W_τ⟩^s ≤ λ(τ)(⟨W_t⟩^s − ⟨W_τ⟩^s) ≤ λ̄(⟨W_t⟩^s − ⟨W_τ⟩^s),

whose second inequality needs **both** `λ(τ) ≤ λ̄` and the Step-1 monotonicity `⟨W_t⟩ ≥ ⟨W_τ⟩`
(otherwise the bracket increment could be negative and the `λ` comparison would flip).

## The coincidence that makes `lem:P10-ratio-A` true

`|k|^s|t−τ|^s = (|k|(t−τ))^s = x^s`, so the Gevrey **gain** and the resolvent **decay** are
functions of the *same* variable `x = |k|(t−τ)`. That is why one exponential budget can pay for the
other in `lem:P10-kernel-major`, and it is invisible in the source's first-pass display. No Gevrey
triangle inequality is needed — only `Real.rpow_add_le_add_rpow`, already used inside
`CylinderFourier.mixedBracket_onLine_rpow_increment_le`.

## Which properties of `λ` are used

Only two, and both are landed: `Gevrey.Radius.antitoneOn_lam` (`λ` nonincreasing on `[0,∞)`) and
`lam_le_lam_zero` (`λ(τ) ≤ λ(0)`), plus `lam_pos` for `λ ≥ 0`. That is exactly `ass:P10-lambda`,
so nothing here has to change if the repository's radius is later replaced by P09's derivative-first
`λ_†` (`_formalization/deferrals.yaml#DEC-10`), which satisfies the same two facts.
-/

open MeasureTheory CylinderFourier PeriodicBox

namespace Volterra.Resolvent

variable {d : ℕ}

open LandauDamping

/-! ## `lem:P10-A-ge-one` — the weights are `≥ 1` -/

/-- **`lem:P10-A-ge-one`, multiplier half.** `𝒜(t;k,kt) = e^{λ(t)⟨k,kt⟩^s}⟨k,kt⟩^σ ≥ 1` for every
`P`, every real `t` and every `k` — including `t < 0` and `k = 0`, since the only inputs are
`⟨k,kt⟩ ≥ 1` (`one_le_mixedBracket_onLine`), `λ(t) ≥ 0` (`lam_pos`) and `σ ≥ 0`
(`sigma_nonneg`). -/
theorem one_le_streamSymbolA (P : LDParameters d) (t : ℝ) (k : LatticeVec d) :
    1 ≤ streamSymbolA P t k := by
  have hB1 : (1 : ℝ) ≤ mixedBracket k (t • latticeToEuclidean k) :=
    one_le_mixedBracket_onLine t k
  have hexp : (1 : ℝ) ≤ Real.exp (lam P t * mixedBracket k (t • latticeToEuclidean k) ^ P.s) := by
    rw [← Real.exp_zero]
    refine Real.exp_le_exp.mpr (mul_nonneg (lam_pos P t).le ?_)
    exact Real.rpow_nonneg (by linarith) _
  have hpoly : (1 : ℝ) ≤ mixedBracket k (t • latticeToEuclidean k) ^ P.sigma :=
    Real.one_le_rpow hB1 (sigma_nonneg P)
  have hAeq : streamSymbolA P t k
      = Real.exp (lam P t * mixedBracket k (t • latticeToEuclidean k) ^ P.s)
        * mixedBracket k (t • latticeToEuclidean k) ^ P.sigma := rfl
  rw [hAeq]
  nlinarith

/-- **`lem:P10-A-ge-one`, time half combined with the multiplier.**
`⟨t⟩^b·𝒜(t;k,kt) ≥ 1`, from `⟨t⟩ ≥ 1` (`one_le_jbr`), `b ≥ 0` (`P.hb : 6 < b`) and
`one_le_streamSymbolA`. Regime: every `P`, `t`, `k`. -/
theorem one_le_jbr_rpow_mul_streamSymbolA (P : LDParameters d) (t : ℝ) (k : LatticeVec d) :
    1 ≤ jbr t ^ P.b * streamSymbolA P t k := by
  have hb : (0 : ℝ) ≤ P.b := by linarith [P.hb]
  have h1 : (1 : ℝ) ≤ jbr t ^ P.b := Real.one_le_rpow (one_le_jbr t) hb
  have h2 := one_le_streamSymbolA P t k
  nlinarith

/-- `0 < ⟨t⟩^b·𝒜(t;k,kt)`, from `one_le_jbr_rpow_mul_streamSymbolA`. Regime: every `P`, `t`, `k`. -/
theorem jbr_rpow_mul_streamSymbolA_pos (P : LDParameters d) (t : ℝ) (k : LatticeVec d) :
    0 < jbr t ^ P.b * streamSymbolA P t k :=
  lt_of_lt_of_le zero_lt_one (one_le_jbr_rpow_mul_streamSymbolA P t k)

/-- **`eq:P10-dominated`.** For every `z : ℂ`, `‖z‖ ≤ ⟨t⟩^b·𝒜(t;k,kt)·‖z‖`: the unweighted modulus
is dominated by the weighted one, because the weight is `≥ 1`.

This is what makes `thm:P10-resolvent-bound` carry **no** integrability hypothesis — finiteness of
`N_b` implies `L²(0,T) ⊆ L¹(0,T)` membership of the unweighted slice (`rem:P10-integrability-free`,
`_formalization/run_acceleration.md` §3.4). -/
theorem abs_le_weighted {P : LDParameters d} (t : ℝ) (k : LatticeVec d) (z : ℂ) :
    ‖z‖ ≤ jbr t ^ P.b * streamSymbolA P t k * ‖z‖ :=
  le_mul_of_one_le_left (norm_nonneg z) (one_le_jbr_rpow_mul_streamSymbolA P t k)

/-! ## Continuity of the two weights (consumed by every measurability side condition) -/

/-- The time weight `t ↦ ⟨t⟩^b` is continuous: `⟨t⟩ = √(1+t²) ≥ 1 > 0`, so the `rpow` is
continuous at every base value. -/
theorem continuous_jbr_rpow (b : ℝ) : Continuous fun t : ℝ => jbr t ^ b := by
  have hcont : Continuous fun t : ℝ => jbr t := by
    unfold jbr
    fun_prop
  exact hcont.rpow_const fun t => Or.inl (ne_of_gt (jbr_pos t))

/-- The streaming multiplier `t ↦ 𝒜(t;k,kt)` is continuous. Both the radius `lam P`
(`differentiable_lam`) and the on-line bracket `t ↦ ⟨k,kt⟩` (`continuous_mixedBracket` composed
with the line) are continuous, and `𝒜` is a continuous combination of them; the bracket is `≥ 1`,
so no exponent sign hypothesis is needed. -/
theorem continuous_streamSymbolA (P : LDParameters d) (k : LatticeVec d) :
    Continuous fun t : ℝ => streamSymbolA P t k := by
  have hmb : Continuous fun t : ℝ => mixedBracket k (t • latticeToEuclidean k) :=
    (continuous_mixedBracket k).comp (continuous_id.smul continuous_const)
  have hmbpos : ∀ t : ℝ, mixedBracket k (t • latticeToEuclidean k) ≠ 0 := fun t =>
    ne_of_gt (mixedBracket_pos k _)
  have hlam : Continuous (lam P) := (differentiable_lam P).continuous
  have heq : (fun t : ℝ => streamSymbolA P t k)
      = fun t : ℝ => Real.exp (lam P t * mixedBracket k (t • latticeToEuclidean k) ^ P.s)
          * mixedBracket k (t • latticeToEuclidean k) ^ P.sigma := rfl
  rw [heq]
  exact (Real.continuous_exp.comp
      (hlam.mul (hmb.rpow_const fun t => Or.inl (hmbpos t)))).mul
    (hmb.rpow_const fun t => Or.inl (hmbpos t))

/-- The full transported weight `t ↦ ⟨t⟩^b·𝒜(t;k,kt)` is continuous, hence measurable. -/
theorem continuous_jbr_rpow_mul_streamSymbolA (P : LDParameters d) (k : LatticeVec d) :
    Continuous fun t : ℝ => jbr t ^ P.b * streamSymbolA P t k :=
  (continuous_jbr_rpow P.b).mul (continuous_streamSymbolA P k)

/-! ## `lem:P10-ratio-A` Step 2 — the exponent, at a *decaying* radius -/

/-- **`lem:P10-ratio-A`, Step 2** (`eq:P10-ratio-A`'s exponential factor, before the Gevrey gain is
bounded). For `0 ≤ τ ≤ t`,

`λ(t)⟨k,kt⟩^s − λ(τ)⟨k,kτ⟩^s ≤ λ(0)·(⟨k,kt⟩^s − ⟨k,kτ⟩^s)`.

Both `λ(t) ≤ λ(τ)` (`antitoneOn_lam`) and `⟨k,kτ⟩ ≤ ⟨k,kt⟩` (`mixedBracket_onLine_mono`,
Step 1) are load-bearing: without Step 1 the bracket increment could be negative and the
comparison `λ(τ) ≤ λ(0)` would flip. This is the isolated repair of the failed naive reduction
described in the module docstring, and it is the *only* place `λ`'s monotonicity is used in P10. -/
theorem lam_mul_streamBracket_increment_le (P : LDParameters d) {τ t : ℝ} (hτ : 0 ≤ τ)
    (hτt : τ ≤ t) (k : LatticeVec d) :
    lam P t * mixedBracket k (t • latticeToEuclidean k) ^ P.s
        - lam P τ * mixedBracket k (τ • latticeToEuclidean k) ^ P.s
      ≤ lam P 0 * (mixedBracket k (t • latticeToEuclidean k) ^ P.s
          - mixedBracket k (τ • latticeToEuclidean k) ^ P.s) := by
  have hBτ1 : (1 : ℝ) ≤ mixedBracket k (τ • latticeToEuclidean k) :=
    one_le_mixedBracket_onLine τ k
  have hBt0 : (0 : ℝ) ≤ mixedBracket k (t • latticeToEuclidean k) ^ P.s :=
    Real.rpow_nonneg (mixedBracket_nonneg k _) _
  -- Step 1: the on-line bracket increases along the trace
  have hmono := mixedBracket_onLine_mono hτ hτt k
  have hincr0 : (0 : ℝ) ≤ mixedBracket k (t • latticeToEuclidean k) ^ P.s
      - mixedBracket k (τ • latticeToEuclidean k) ^ P.s := by
    have := Real.rpow_le_rpow (by linarith : (0 : ℝ) ≤ mixedBracket k (τ • latticeToEuclidean k))
      hmono (s_pos P).le
    linarith
  have hlam_t : lam P t ≤ lam P τ :=
    antitoneOn_lam P (Set.mem_Ici.mpr hτ) (Set.mem_Ici.mpr (le_trans hτ hτt)) hτt
  have hlam_τ : lam P τ ≤ lam P 0 := lam_le_lam_zero P hτ
  nlinarith [mul_le_mul_of_nonneg_right hlam_t hBt0,
    mul_le_mul_of_nonneg_right hlam_τ hincr0]

/-! ## `lem:P10-ratio-A` and its frozen-`λ` companion -/

/-- **`lem:P10-ratio-A` / `eq:P10-ratio-A`.** For `0 ≤ τ ≤ t` and every `k` (including `k = 0`),
with `x := |k|(t−τ)`,

`𝒜(t;k,kt) / 𝒜(τ;k,kτ) ≤ e^{λ(0)·x^s}·(1+x)^σ`.

The constant is `λ̄ = λ(0)` **exactly** — the source's first pass writes an unnamed `C` — and the
polynomial factor `(1+x)^σ`, which the first pass omits, is what forces the `σ`-dependence of
`eq:P10-Cres`.

Three steps: Step 1/2 is `lam_mul_streamBracket_increment_le` followed by
`mixedBracket_onLine_rpow_increment_le` (`⟨k,kt⟩^s − ⟨k,kτ⟩^s ≤ x^s`); Step 3 is
`mixedBracket_onLine_increment_le` plus `⟨k,kτ⟩ ≥ 1`, giving `⟨k,kt⟩/⟨k,kτ⟩ ≤ 1 + x`.

Regime: `0 ≤ τ ≤ t`; all `k`; parameters from `P` (`0 < s ≤ 1`, `σ ≥ 0`, `λ ≥ 0` antitone). -/
theorem streamSymbolA_ratio_le (P : LDParameters d) {τ t : ℝ} (hτ : 0 ≤ τ) (hτt : τ ≤ t)
    (k : LatticeVec d) :
    streamSymbolA P t k / streamSymbolA P τ k
      ≤ Real.exp (lam P 0 * (latticeNorm k * (t - τ)) ^ P.s)
          * (1 + latticeNorm k * (t - τ)) ^ P.sigma := by
  have hx0 : (0 : ℝ) ≤ latticeNorm k * (t - τ) :=
    mul_nonneg (latticeNorm_nonneg k) (by linarith)
  have hBt1 : (1 : ℝ) ≤ mixedBracket k (t • latticeToEuclidean k) :=
    one_le_mixedBracket_onLine t k
  have hBτ1 : (1 : ℝ) ≤ mixedBracket k (τ • latticeToEuclidean k) :=
    one_le_mixedBracket_onLine τ k
  have hBτpos : (0 : ℝ) < mixedBracket k (τ • latticeToEuclidean k) := by linarith
  -- exponent
  have hstep2 := lam_mul_streamBracket_increment_le P hτ hτt k
  have hgain := mixedBracket_onLine_rpow_increment_le (s_pos P).le (s_le_one P) hτ hτt k
  have hexpo : lam P t * mixedBracket k (t • latticeToEuclidean k) ^ P.s
        - lam P τ * mixedBracket k (τ • latticeToEuclidean k) ^ P.s
      ≤ lam P 0 * (latticeNorm k * (t - τ)) ^ P.s := by
    have := mul_le_mul_of_nonneg_left hgain (lam_pos P 0).le
    linarith
  -- polynomial factor
  have hratio : mixedBracket k (t • latticeToEuclidean k)
      / mixedBracket k (τ • latticeToEuclidean k) ≤ 1 + latticeNorm k * (t - τ) := by
    rw [div_le_iff₀ hBτpos]
    have hinc := mixedBracket_onLine_increment_le hτt k
    nlinarith [mul_nonneg hx0 (by linarith :
      (0 : ℝ) ≤ mixedBracket k (τ • latticeToEuclidean k) - 1)]
  have hpoly : (mixedBracket k (t • latticeToEuclidean k)
        / mixedBracket k (τ • latticeToEuclidean k)) ^ P.sigma
      ≤ (1 + latticeNorm k * (t - τ)) ^ P.sigma :=
    Real.rpow_le_rpow (div_nonneg (by linarith) hBτpos.le) hratio (sigma_nonneg P)
  -- assemble
  have hAt : streamSymbolA P t k
      = Real.exp (lam P t * mixedBracket k (t • latticeToEuclidean k) ^ P.s)
        * mixedBracket k (t • latticeToEuclidean k) ^ P.sigma := rfl
  have hAτ : streamSymbolA P τ k
      = Real.exp (lam P τ * mixedBracket k (τ • latticeToEuclidean k) ^ P.s)
        * mixedBracket k (τ • latticeToEuclidean k) ^ P.sigma := rfl
  have hsplit : streamSymbolA P t k / streamSymbolA P τ k
      = Real.exp (lam P t * mixedBracket k (t • latticeToEuclidean k) ^ P.s
            - lam P τ * mixedBracket k (τ • latticeToEuclidean k) ^ P.s)
        * (mixedBracket k (t • latticeToEuclidean k)
            / mixedBracket k (τ • latticeToEuclidean k)) ^ P.sigma := by
    rw [hAt, hAτ, Real.exp_sub, Real.div_rpow (by linarith) hBτpos.le]
    ring
  rw [hsplit]
  exact mul_le_mul (Real.exp_le_exp.mpr hexpo) hpoly
    (Real.rpow_nonneg (div_nonneg (by linarith) hBτpos.le) _) (Real.exp_pos _).le

/-- **The frozen-`λ` companion of `lem:P10-ratio-A`** (helper; no source label). For `0 ≤ τ ≤ t`,

`𝒜(t;k,kt)/𝒜(τ;k,kτ) ≤ A_{σ,λ(0),s}(k,t)/A_{σ,λ(0),s}(k,τ)`,

i.e. the repository's *time-dependent* streaming weight has a ratio no larger than the frozen-`λ̄`
weight's. This is what makes the landed `Volterra.A_ratio_le` — and behind it
`CylinderFourier.sobolevGevreyWeight_onLine_ratio_le` — reusable at `lam P`, which is the single
largest reuse this packet gets. Its right-hand side after `A_ratio_le` is
`2^{σ/2}⟨k(t−τ)⟩^σ e^{λ̄x^s}`, slightly lossier than `streamSymbolA_ratio_le`'s `(1+x)^σ e^{λ̄x^s}`;
both bound the same left side.

Same two steps as `streamSymbolA_ratio_le`, stopping one line earlier: only
`lam_mul_streamBracket_increment_le` is needed, and the polynomial factors cancel identically. -/
theorem streamSymbolA_ratio_le_A_ratio (P : LDParameters d) {τ t : ℝ} (hτ : 0 ≤ τ) (hτt : τ ≤ t)
    (k : LatticeVec d) :
    streamSymbolA P t k / streamSymbolA P τ k
      ≤ Volterra.A P.sigma (lam P 0) P.s k t / Volterra.A P.sigma (lam P 0) P.s k τ := by
  have hBt1 : (1 : ℝ) ≤ mixedBracket k (t • latticeToEuclidean k) :=
    one_le_mixedBracket_onLine t k
  have hBτ1 : (1 : ℝ) ≤ mixedBracket k (τ • latticeToEuclidean k) :=
    one_le_mixedBracket_onLine τ k
  have hBτpos : (0 : ℝ) < mixedBracket k (τ • latticeToEuclidean k) := by linarith
  have hstep2 := lam_mul_streamBracket_increment_le P hτ hτt k
  have hAt : streamSymbolA P t k
      = Real.exp (lam P t * mixedBracket k (t • latticeToEuclidean k) ^ P.s)
        * mixedBracket k (t • latticeToEuclidean k) ^ P.sigma := rfl
  have hAτ : streamSymbolA P τ k
      = Real.exp (lam P τ * mixedBracket k (τ • latticeToEuclidean k) ^ P.s)
        * mixedBracket k (τ • latticeToEuclidean k) ^ P.sigma := rfl
  have hVt : Volterra.A P.sigma (lam P 0) P.s k t
      = mixedBracket k (t • latticeToEuclidean k) ^ P.sigma
        * Real.exp (lam P 0 * mixedBracket k (t • latticeToEuclidean k) ^ P.s) := by
    rw [Volterra.A_def, sobolevGevreyWeight_apply]
  have hVτ : Volterra.A P.sigma (lam P 0) P.s k τ
      = mixedBracket k (τ • latticeToEuclidean k) ^ P.sigma
        * Real.exp (lam P 0 * mixedBracket k (τ • latticeToEuclidean k) ^ P.s) := by
    rw [Volterra.A_def, sobolevGevreyWeight_apply]
  have hsplitL : streamSymbolA P t k / streamSymbolA P τ k
      = Real.exp (lam P t * mixedBracket k (t • latticeToEuclidean k) ^ P.s
            - lam P τ * mixedBracket k (τ • latticeToEuclidean k) ^ P.s)
        * (mixedBracket k (t • latticeToEuclidean k)
            / mixedBracket k (τ • latticeToEuclidean k)) ^ P.sigma := by
    rw [hAt, hAτ, Real.exp_sub, Real.div_rpow (by linarith) hBτpos.le]
    ring
  have hsplitR : Volterra.A P.sigma (lam P 0) P.s k t / Volterra.A P.sigma (lam P 0) P.s k τ
      = Real.exp (lam P 0 * (mixedBracket k (t • latticeToEuclidean k) ^ P.s
            - mixedBracket k (τ • latticeToEuclidean k) ^ P.s))
        * (mixedBracket k (t • latticeToEuclidean k)
            / mixedBracket k (τ • latticeToEuclidean k)) ^ P.sigma := by
    rw [hVt, hVτ, mul_sub, Real.exp_sub, Real.div_rpow (by linarith) hBτpos.le]
    ring
  rw [hsplitL, hsplitR]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hstep2)
    (Real.rpow_nonneg (div_nonneg (by linarith) hBτpos.le) _)

/-! ## `lem:P10-ratio-t` — the time-weight ratio -/

/-- **`lem:P10-ratio-t`.** For `b ≥ 0` and `0 ≤ τ ≤ t`, `⟨t⟩^b/⟨τ⟩^b ≤ (1+(t−τ))^b`.

The one-dimensional instance of the `1`-Lipschitz bracket, which is
`LandauDamping.jbr_le_jbr_add_norm_sub` at `E = ℝ`: `⟨t⟩ ≤ ⟨τ⟩ + |t−τ| = ⟨τ⟩ + (t−τ)`, and then
`⟨τ⟩ ≥ 1` turns the additive increment into a multiplicative one. This is the only place P10 uses a
bracket-Lipschitz statement, and it is at `n = 1`, which is why the source's general
`lem:P10-bracket-lip` is not needed as a separate declaration.

Regime: the source's `0 ≤ τ ≤ t`, carried verbatim. `_hτ` is **unused** — `⟨τ⟩ ≥ 1` holds for every
real `τ`, so only `τ ≤ t` is needed — and is retained to document the intended forward-increment
regime, as `Volterra.velocityBracket_time_weight_split` does for the same reason. -/
theorem jbr_ratio_le {b τ t : ℝ} (hb : 0 ≤ b) (_hτ : 0 ≤ τ) (hτt : τ ≤ t) :
    jbr t ^ b / jbr τ ^ b ≤ (1 + (t - τ)) ^ b := by
  have hτ1 : (1 : ℝ) ≤ jbr τ := one_le_jbr τ
  have hτpos : (0 : ℝ) < jbr τ := jbr_pos τ
  have hlip : jbr t ≤ jbr τ + ‖t - τ‖ := jbr_le_jbr_add_norm_sub t τ
  have hnorm : ‖t - τ‖ = t - τ := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  rw [hnorm] at hlip
  have hratio : jbr t / jbr τ ≤ 1 + (t - τ) := by
    rw [div_le_iff₀ hτpos]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ t - τ) (by linarith : (0 : ℝ) ≤ jbr τ - 1)]
  calc jbr t ^ b / jbr τ ^ b
      = (jbr t / jbr τ) ^ b := (Real.div_rpow (jbr_pos t).le hτpos.le b).symm
    _ ≤ (1 + (t - τ)) ^ b :=
        Real.rpow_le_rpow (div_nonneg (jbr_pos t).le hτpos.le) hratio hb

end Volterra.Resolvent
