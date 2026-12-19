import Mathlib
import AnalysisBase.HarmonicAnalysis.Cylinder.Multiplier.Bracket
import AnalysisBase.HarmonicAnalysis.Cylinder.Multiplier.Weight
import AnalysisBase.HarmonicAnalysis.Cylinder.SourceNormalized.FrequencyLine
import LandauDamping.Gevrey.Symbols
import LandauDamping.Gevrey.Commutator.FieldBridge

/-!
# P08 slice 1 — the on-line bracket lower bound, the two regions, and the bare commutator core

Pure scalar geometry of the mixed Japanese bracket `⟨k,η⟩` at the P08 commutator configuration

```
X = (k, η),   Y = (k − ℓ, η − t·ℓ),   Z = (ℓ, t·ℓ),   X = Y + Z,
```

together with the *bare-parameter* restatement of the Gevrey commutator core estimate
(`lem:P08-core`).

**Nothing in this module mentions `LDParameters`.** That is deliberate and it is the whole reason
item 9 below exists: the repository's `abs_symbolB_sub_commutator_le` is stated over
`P : LDParameters d`, which bundles `hm : (d:ℝ)/2 < m` — a hypothesis `thm:P08-main` does not use
and P08's `rem:P08-unused` explicitly forbids importing. Item 9 restates the same estimate over
free reals `(σ s lam : ℝ)` and `sobolevGevreyWeight (σ+1) lam s`; `abs_symbolB_sub_commutator_le'`
recovers the `LDParameters` form as a two-rewrite corollary.

**What that costs, stated accurately.** The repository now carries **two statement-identical
declarations** of the `LDParameters` form — the pre-existing
`Commutator.abs_symbolB_sub_commutator_le` and the primed corollary here — each with its own
derivation from `symbolBE_commutator_core`, and the four sign-condition steps are duplicated between
them. That is a drift surface, accepted deliberately: keeping the bare form in the P08 layer costs
one duplicated statement, and the alternative (restating the bare form in `FieldBridge.lean` and
re-proving the unprimed one from it) touches a module outside this packet's scope. It is a layering
choice, not a necessity — see the note on `abs_symbolB_sub_commutator_le'` below, which previously
claimed the alternative was unavailable and was wrong about why.

## The `ℓ ≠ 0` hypothesis is load-bearing

`jbr_le_mixedBracket_onLine` and `mixedBracket_onLine_rpow_le_jbr_rpow` are **false at `ℓ = 0`**:
at `ℓ = 0` the on-line bracket is `⟨0, 0⟩ = 1` while `⟨t⟩ = √(1+t²)` is `> 1` for `t ≠ 0`. This is
`rem:P08-ellnonzero`, and the whole `⟨t⟩`-decay of `thm:P08-main`'s second term rests on it. The
hypothesis is therefore carried as an explicit `ℓ ≠ 0` on every statement that needs it, never as
`ρ 0 = 0` on some consumers and a subtype sum on others.

## Source

`IntakeTex/P08_energy_nonlinear_commutator_pedantic.tex`: `lem:P08-Zlower` (`eq:P08-Zlower`),
`lem:P08-Dt` (`eq:P08-Dt`), `lem:P08-regionI` (`eq:P08-regionI`), `lem:P08-regionII`
(`eq:P08-regionII-brackets`, `eq:P08-regionII`), `lem:P08-split-s` (`eq:P08-split-s`),
`lem:P08-core` (`eq:P08-core`).
-/

namespace CylinderFourier

open LandauDamping

variable {d : ℕ}

/-! ## Two absent base-library facts about the mixed bracket

Both are `AnalysisBase` gaps measured while writing this slice (`PROM-P08-base` groups (a) and (c)):
`abs_jbr_sub_le` exists for the scalar bracket `jbr` but has no `mixedBracket` twin, and the mixed
bracket carries no evenness lemma at all. -/

/-- `latticeToEuclidean` is additive; needed to recognize `Y + Z = X` on the lattice slot. -/
theorem latticeToEuclidean_sub (k ℓ : Fin d → ℤ) :
    latticeToEuclidean (k - ℓ) = latticeToEuclidean (d := d) k - latticeToEuclidean ℓ := by
  refine PiLp.ext fun i => ?_
  simp

/-- **Evenness of the mixed bracket** — `⟨−k, −η⟩ = ⟨k, η⟩`.

Absent from `AnalysisBase` (measured: no `mixedBracket_neg`/`latticeBracket_neg`). Everything in
`lem:P08-real` factors through it, and `abs_mixedBracket_sub_le` below needs it to symmetrize the
two applications of the triangle inequality. -/
theorem mixedBracket_neg {n : ℕ} (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin n)) :
    mixedBracket (-k) (-η) = mixedBracket k η := by
  have hk : latticeNorm (-k) = latticeNorm (d := d) k := by
    rw [latticeNorm, latticeNorm]
    have : latticeToEuclidean (-k) = -latticeToEuclidean (d := d) k := by
      refine PiLp.ext fun i => ?_
      simp
    rw [this, norm_neg]
  rw [mixedBracket, mixedBracket, hk, norm_neg]

/-- **The mixed-bracket twin of `abs_jbr_sub_le`** — `|⟨a,α⟩ − ⟨b,β⟩| ≤ ⟨a−b, α−β⟩`.

Two applications of `mixedBracket_add_le`, symmetrized through `mixedBracket_neg`. This is the
inequality that turns `eq:P08-regionII`'s support hypothesis into the two-sided bracket comparison
`(7/8)⟨Y⟩ ≤ ⟨X⟩ ≤ (9/8)⟨Y⟩`. -/
theorem abs_mixedBracket_sub_le {n : ℕ} (a b : Fin d → ℤ)
    (α β : EuclideanSpace ℝ (Fin n)) :
    |mixedBracket a α - mixedBracket b β| ≤ mixedBracket (a - b) (α - β) := by
  have h₁ : mixedBracket a α ≤ mixedBracket (a - b) (α - β) + mixedBracket b β := by
    have h := mixedBracket_add_le (a - b) b (α - β) β
    simpa using h
  have h₂ : mixedBracket b β ≤ mixedBracket (a - b) (α - β) + mixedBracket a α := by
    have h := mixedBracket_add_le (b - a) a (β - α) α
    have hneg : mixedBracket (b - a) (β - α) = mixedBracket (a - b) (α - β) := by
      have h1 : b - a = -(a - b) := by abel
      have h2 : β - α = -(α - β) := by abel
      rw [h1, h2, mixedBracket_neg]
    rw [hneg] at h
    simpa using h
  rw [abs_sub_le_iff]
  exact ⟨by linarith, by linarith⟩

/-! ## `lem:P08-Zlower` — the on-line bracket dominates the time bracket, off the zero mode -/

/-- **`lem:P08-Zlower`, the identity of `eq:P08-Zlower`.**

`⟨ℓ, tℓ⟩² − ⟨t⟩² = (|ℓ|² − 1)·⟨t⟩² + 1`.

Exact algebra: both sides expand to `|ℓ|² + t²|ℓ|² − t²`. The point of writing it this way is that
the right-hand side is manifestly `≥ 1` as soon as `|ℓ| ≥ 1`, which is what
`jbr_le_mixedBracket_onLine` consumes. -/
theorem mixedBracket_onLine_sq_sub_jbr_sq (t : ℝ) (ℓ : Fin d → ℤ) :
    mixedBracket ℓ (t • latticeToEuclidean ℓ) ^ 2 - jbr t ^ 2
      = (latticeNorm ℓ ^ 2 - 1) * jbr t ^ 2 + 1 := by
  have hjbr : jbr t ^ 2 = 1 + t ^ 2 := by
    rw [jbr_real, Real.sq_sqrt (by positivity)]
  rw [mixedBracket_onLine_sq, hjbr]
  ring

/-- **`lem:P08-Zlower`, the inequality of `eq:P08-Zlower`** — `⟨t⟩ ≤ ⟨ℓ, tℓ⟩` for `ℓ ≠ 0`.

**False at `ℓ = 0`** (`rem:P08-ellnonzero`): there the left side is `√(1+t²)` and the right side
is `1`. Off the zero mode `|ℓ| ≥ 1`, so the identity above makes the difference of squares `≥ 1`. -/
theorem jbr_le_mixedBracket_onLine (t : ℝ) {ℓ : Fin d → ℤ} (hℓ : ℓ ≠ 0) :
    jbr t ≤ mixedBracket ℓ (t • latticeToEuclidean ℓ) := by
  have h1 : (1 : ℝ) ≤ latticeNorm ℓ := one_le_latticeNorm hℓ
  have hjbr0 : 0 ≤ jbr t := (jbr_pos t).le
  have hsq : jbr t ^ 2 ≤ mixedBracket ℓ (t • latticeToEuclidean ℓ) ^ 2 := by
    have hid := mixedBracket_onLine_sq_sub_jbr_sq t ℓ
    have hL2 : (1 : ℝ) ≤ latticeNorm ℓ ^ 2 := by nlinarith [latticeNorm_nonneg ℓ]
    have hprod : 0 ≤ (latticeNorm ℓ ^ 2 - 1) * jbr t ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    linarith
  have hB0 : 0 ≤ mixedBracket ℓ (t • latticeToEuclidean ℓ) :=
    (mixedBracket_pos ℓ (t • latticeToEuclidean ℓ)).le
  have := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq hjbr0, Real.sqrt_sq hB0] at this

/-- **`lem:P08-Zlower`, the final clause** — the *nonpositive* powers reverse:
`⟨ℓ, tℓ⟩^p ≤ ⟨t⟩^p` for `p ≤ 0` and `ℓ ≠ 0`.

This is where the `⟨t⟩^{−κ}` refund of `eq:P08-T3lem` and `eq:P08-T4lem` comes from, and it is the
single point at which `ℓ ≠ 0` buys time decay. Real (`rpow`) exponent. -/
theorem mixedBracket_onLine_rpow_le_jbr_rpow (t : ℝ) {ℓ : Fin d → ℤ} {p : ℝ}
    (hℓ : ℓ ≠ 0) (hp : p ≤ 0) :
    mixedBracket ℓ (t • latticeToEuclidean ℓ) ^ p ≤ jbr t ^ p := by
  have hle : jbr t ≤ mixedBracket ℓ (t • latticeToEuclidean ℓ) := jbr_le_mixedBracket_onLine t hℓ
  have ht0 : 0 < jbr t := jbr_pos t
  have hpow : jbr t ^ (-p) ≤ mixedBracket ℓ (t • latticeToEuclidean ℓ) ^ (-p) :=
    Real.rpow_le_rpow ht0.le hle (by linarith)
  have hB0 : 0 < mixedBracket ℓ (t • latticeToEuclidean ℓ) :=
    mixedBracket_pos ℓ (t • latticeToEuclidean ℓ)
  have hA : jbr t ^ p = (jbr t ^ (-p))⁻¹ := by
    rw [← Real.rpow_neg ht0.le, neg_neg]
  have hB : mixedBracket ℓ (t • latticeToEuclidean ℓ) ^ p
      = (mixedBracket ℓ (t • latticeToEuclidean ℓ) ^ (-p))⁻¹ := by
    rw [← Real.rpow_neg hB0.le, neg_neg]
  rw [hA, hB]
  simpa [one_div] using one_div_le_one_div_of_le (Real.rpow_pos_of_pos ht0 _) hpow

/-! ## `lem:P08-Dt` — the transport symbol is bounded by `⟨t⟩` times either bracket -/

/-- **`lem:P08-Dt`, second half of `eq:P08-Dt`** — `|η − t·k| ≤ ⟨t⟩·⟨k, η⟩`.

Cauchy–Schwarz in `ℝ²` on `(1, |t|)` and `(|η|, |k|)`: `|η| + |t||k| ≤ √(1+t²)·√(|η|²+|k|²)`, and
the right factor is `≤ ⟨k,η⟩` since the bracket carries an extra `1`. Holds for every real `t`. -/
theorem norm_sub_smul_le_jbr_mul_mixedBracket (t : ℝ) (k : Fin d → ℤ)
    (η : EuclideanSpace ℝ (Fin d)) :
    ‖η - t • latticeToEuclidean k‖ ≤ jbr t * mixedBracket k η := by
  have htri : ‖η - t • latticeToEuclidean k‖ ≤ ‖η‖ + |t| * latticeNorm k := by
    calc ‖η - t • latticeToEuclidean k‖ ≤ ‖η‖ + ‖t • latticeToEuclidean k‖ := norm_sub_le _ _
      _ = ‖η‖ + |t| * latticeNorm k := by
          rw [norm_smul_latticeToEuclidean]
  refine htri.trans ?_
  have hjbr : jbr t ^ 2 = 1 + t ^ 2 := by rw [jbr_real, Real.sq_sqrt (by positivity)]
  have hmb : mixedBracket k η ^ 2 = 1 + latticeNorm k ^ 2 + ‖η‖ ^ 2 := mixedBracket_sq k η
  have hA : (0 : ℝ) ≤ ‖η‖ + |t| * latticeNorm k :=
    add_nonneg (norm_nonneg η) (mul_nonneg (abs_nonneg t) (latticeNorm_nonneg k))
  have hB : (0 : ℝ) ≤ jbr t * mixedBracket k η :=
    mul_nonneg (jbr_pos t).le (mixedBracket_pos k η).le
  have hsq : (‖η‖ + |t| * latticeNorm k) ^ 2 ≤ (jbr t * mixedBracket k η) ^ 2 := by
    rw [mul_pow, hjbr, hmb]
    have habs : |t| ^ 2 = t ^ 2 := sq_abs t
    nlinarith [sq_nonneg (|t| * ‖η‖ - latticeNorm k), sq_nonneg (latticeNorm k),
      sq_nonneg ‖η‖, abs_nonneg t, latticeNorm_nonneg k, norm_nonneg η]
  have := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq hA, Real.sqrt_sq hB] at this

/-- **`lem:P08-Dt`, first half of `eq:P08-Dt`** — `|η − t·k| ≤ ⟨t⟩·⟨k−ℓ, η−t·ℓ⟩`, i.e. the same
bound with the bracket evaluated at the *shifted* frequency `Y`.

The reason is the exact cancellation `(η − t·ℓ) − t·(k − ℓ) = η − t·k`: **the symbol of `𝒟ₜ` is
`ℓ`-independent**, which is what makes `lem:P08-NLfourier`'s right-hand side a genuine convolution.
The same cancellation reappears at `eq:P08-T3lem`. -/
theorem norm_sub_smul_le_jbr_mul_mixedBracket_shifted (t : ℝ) (k ℓ : Fin d → ℤ)
    (η : EuclideanSpace ℝ (Fin d)) :
    ‖η - t • latticeToEuclidean k‖
      ≤ jbr t * mixedBracket (k - ℓ) (η - t • latticeToEuclidean ℓ) := by
  have hcancel : (η - t • latticeToEuclidean ℓ) - t • latticeToEuclidean (k - ℓ)
      = η - t • latticeToEuclidean k := by
    rw [latticeToEuclidean_sub, smul_sub]
    abel
  have h := norm_sub_smul_le_jbr_mul_mixedBracket (d := d) t (k - ℓ)
    (η - t • latticeToEuclidean ℓ)
  rwa [hcancel] at h

end CylinderFourier

namespace LandauDamping.Nonlinear

open CylinderFourier LandauDamping PeriodicBox

variable {d : ℕ}

/-! ## `lem:P08-regionI` and `lem:P08-regionII` — the two frequency regions -/

/-- `X = Y + Z` on the mixed frequency space: `⟨X⟩ ≤ ⟨Y⟩ + ⟨Z⟩`, the triangle inequality read at
the P08 configuration. -/
theorem mixedBracket_le_shifted_add_onLine (t : ℝ) (k ℓ : Fin d → ℤ)
    (η : EuclideanSpace ℝ (Fin d)) :
    mixedBracket k η
      ≤ mixedBracket (k - ℓ) (η - t • latticeToEuclidean ℓ)
        + mixedBracket ℓ (t • latticeToEuclidean ℓ) := by
  have h := mixedBracket_add_le (k - ℓ) ℓ (η - t • latticeToEuclidean ℓ)
    (t • latticeToEuclidean ℓ)
  have e1 : k - ℓ + ℓ = k := by abel
  have e2 : η - t • latticeToEuclidean ℓ + t • latticeToEuclidean ℓ = η := by abel
  rwa [e1, e2] at h

/-- **Exponential splitting at the P08 configuration.** `exp(λ⟨X⟩ˢ) ≤ exp(λ⟨Y⟩ˢ)·exp(λ⟨Z⟩ˢ)`, from
the subadditivity `⟨X⟩ˢ ≤ ⟨Y⟩ˢ + ⟨Z⟩ˢ` (`mixedBracket_rpow_add_le`, i.e. `lem:P08-expsplit`) and
`0 ≤ λ`. Used in both region estimates. -/
theorem exp_mixedBracket_rpow_le_mul {s lam : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hlam : 0 ≤ lam)
    (t : ℝ) (k ℓ : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d)) :
    Real.exp (lam * mixedBracket k η ^ s)
      ≤ Real.exp (lam * mixedBracket (k - ℓ) (η - t • latticeToEuclidean ℓ) ^ s)
          * Real.exp (lam * mixedBracket ℓ (t • latticeToEuclidean ℓ) ^ s) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h := mixedBracket_rpow_add_le (d := d) (n := d) hs0 hs1 (k - ℓ) ℓ
    (η - t • latticeToEuclidean ℓ) (t • latticeToEuclidean ℓ)
  have e1 : k - ℓ + ℓ = k := by abel
  have e2 : η - t • latticeToEuclidean ℓ + t • latticeToEuclidean ℓ = η := by abel
  rw [e1, e2] at h
  nlinarith [h]

/-- **`eq:P08-regionII-brackets`.** The two-sided bracket comparison of Region II:
`(7/8)⟨Y⟩ ≤ ⟨X⟩ ≤ (9/8)⟨Y⟩` whenever `⟨Z⟩ ≤ (1/8)⟨Y⟩`. Split out of
`regionII_sobolevGevreyWeight_le` because `lem:P08-split-s` consumes the lower half on its own. -/
theorem regionII_mixedBracket_bounds (t : ℝ) (k ℓ : Fin d → ℤ)
    (η : EuclideanSpace ℝ (Fin d))
    (hZ : mixedBracket ℓ (t • latticeToEuclidean ℓ)
        ≤ (1 / 8) * mixedBracket (k - ℓ) (η - t • latticeToEuclidean ℓ)) :
    (7 / 8) * mixedBracket (k - ℓ) (η - t • latticeToEuclidean ℓ) ≤ mixedBracket k η ∧
      mixedBracket k η ≤ (9 / 8) * mixedBracket (k - ℓ) (η - t • latticeToEuclidean ℓ) := by
  have habs : |mixedBracket k η - mixedBracket (k - ℓ) (η - t • latticeToEuclidean ℓ)|
      ≤ mixedBracket ℓ (t • latticeToEuclidean ℓ) := by
    have h := abs_mixedBracket_sub_le (n := d) k (k - ℓ) η (η - t • latticeToEuclidean ℓ)
    have e1 : k - (k - ℓ) = ℓ := by abel
    have e2 : η - (η - t • latticeToEuclidean ℓ) = t • latticeToEuclidean ℓ := by abel
    rwa [e1, e2] at h
  rw [abs_le] at habs
  exact ⟨by linarith [habs.1], by linarith [habs.2]⟩

/-- **`lem:P08-regionI` (`eq:P08-regionI`).** In the region where the shifted frequency is at most
`8` times the field frequency, `⟨Z⟩ ≤ ⟨Y⟩/8` fails and instead `⟨Y⟩ ≤ 8⟨Z⟩`; then

* `⟨X⟩ ≤ 9⟨Z⟩`, and
* `B(X) ≤ 9^{σ+1}·exp(λ⟨Y⟩ˢ)·B(Z)`

where `B = sobolevGevreyWeight (σ+1) λ s`. Both conclusions in one lemma because the bracket
comparison is used on its own in the trilinear estimates.

Regime: `0 ≤ σ`, `0 ≤ s ≤ 1`, `0 ≤ λ`; every real `t`. -/
theorem regionI_sobolevGevreyWeight_le {σ s lam : ℝ} (hσ : 0 ≤ σ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hlam : 0 ≤ lam) (t : ℝ) (k ℓ : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d))
    (hY : mixedBracket (k - ℓ) (η - t • latticeToEuclidean ℓ)
        ≤ 8 * mixedBracket ℓ (t • latticeToEuclidean ℓ)) :
    mixedBracket k η ≤ 9 * mixedBracket ℓ (t • latticeToEuclidean ℓ) ∧
      sobolevGevreyWeight (σ + 1) lam s k η
        ≤ 9 ^ (σ + 1)
            * Real.exp (lam * mixedBracket (k - ℓ) (η - t • latticeToEuclidean ℓ) ^ s)
            * sobolevGevreyWeight (σ + 1) lam s ℓ (t • latticeToEuclidean ℓ) := by
  have hZ0 : (0 : ℝ) ≤ mixedBracket ℓ (t • latticeToEuclidean ℓ) :=
    (mixedBracket_pos ℓ (t • latticeToEuclidean ℓ)).le
  have h9 : mixedBracket k η ≤ 9 * mixedBracket ℓ (t • latticeToEuclidean ℓ) := by
    have := mixedBracket_le_shifted_add_onLine t k ℓ η
    linarith
  refine ⟨h9, ?_⟩
  have hpow : mixedBracket k η ^ (σ + 1)
      ≤ 9 ^ (σ + 1) * mixedBracket ℓ (t • latticeToEuclidean ℓ) ^ (σ + 1) := by
    have h := Real.rpow_le_rpow (mixedBracket_nonneg k η) h9
      (show (0 : ℝ) ≤ σ + 1 by linarith)
    rwa [Real.mul_rpow (by norm_num) hZ0] at h
  have hexp := exp_mixedBracket_rpow_le_mul hs0 hs1 hlam t k ℓ η
  have hprod0 : (0 : ℝ) ≤ 9 ^ (σ + 1) * mixedBracket ℓ (t • latticeToEuclidean ℓ) ^ (σ + 1) :=
    mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hZ0 _)
  rw [sobolevGevreyWeight, sobolevGevreyWeight]
  calc mixedBracket k η ^ (σ + 1) * Real.exp (lam * mixedBracket k η ^ s)
      ≤ (9 ^ (σ + 1) * mixedBracket ℓ (t • latticeToEuclidean ℓ) ^ (σ + 1))
          * (Real.exp (lam * mixedBracket (k - ℓ) (η - t • latticeToEuclidean ℓ) ^ s)
              * Real.exp (lam * mixedBracket ℓ (t • latticeToEuclidean ℓ) ^ s)) :=
        mul_le_mul hpow hexp (Real.exp_pos _).le hprod0
    _ = 9 ^ (σ + 1)
          * Real.exp (lam * mixedBracket (k - ℓ) (η - t • latticeToEuclidean ℓ) ^ s)
          * (mixedBracket ℓ (t • latticeToEuclidean ℓ) ^ (σ + 1)
              * Real.exp (lam * mixedBracket ℓ (t • latticeToEuclidean ℓ) ^ s)) := by ring

/-- **`lem:P08-regionII` (`eq:P08-regionII-brackets`, `eq:P08-regionII`).** In the region where the
field frequency is at most `⟨Y⟩/8`,

* `(7/8)⟨Y⟩ ≤ ⟨X⟩ ≤ (9/8)⟨Y⟩`, and
* `B(X) ≤ (9/8)^{σ+1}·exp(λ⟨Z⟩ˢ)·B(Y)`.

The two-sided bracket bound is `abs_mixedBracket_sub_le` plus the support hypothesis; the weight
bound then raises `⟨X⟩ ≤ (9/8)⟨Y⟩` to the power `σ+1 > 0` and splits the Gevrey exponential.

Regime: `0 ≤ σ`, `0 ≤ s ≤ 1`, `0 ≤ λ`; every real `t`. -/
theorem regionII_sobolevGevreyWeight_le {σ s lam : ℝ} (hσ : 0 ≤ σ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hlam : 0 ≤ lam) (t : ℝ) (k ℓ : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d))
    (hZ : mixedBracket ℓ (t • latticeToEuclidean ℓ)
        ≤ (1 / 8) * mixedBracket (k - ℓ) (η - t • latticeToEuclidean ℓ)) :
    (7 / 8) * mixedBracket (k - ℓ) (η - t • latticeToEuclidean ℓ) ≤ mixedBracket k η ∧
      mixedBracket k η ≤ (9 / 8) * mixedBracket (k - ℓ) (η - t • latticeToEuclidean ℓ) ∧
      sobolevGevreyWeight (σ + 1) lam s k η
        ≤ (9 / 8) ^ (σ + 1) * Real.exp (lam * mixedBracket ℓ (t • latticeToEuclidean ℓ) ^ s)
            * sobolevGevreyWeight (σ + 1) lam s (k - ℓ) (η - t • latticeToEuclidean ℓ) := by
  obtain ⟨hlo, hhi⟩ := regionII_mixedBracket_bounds t k ℓ η hZ
  refine ⟨hlo, hhi, ?_⟩
  have hY0 : (0 : ℝ) ≤ mixedBracket (k - ℓ) (η - t • latticeToEuclidean ℓ) :=
    (mixedBracket_pos (k - ℓ) (η - t • latticeToEuclidean ℓ)).le
  have hpow : mixedBracket k η ^ (σ + 1)
      ≤ (9 / 8) ^ (σ + 1)
          * mixedBracket (k - ℓ) (η - t • latticeToEuclidean ℓ) ^ (σ + 1) := by
    have h := Real.rpow_le_rpow (mixedBracket_nonneg k η) hhi
      (show (0 : ℝ) ≤ σ + 1 by linarith)
    rwa [Real.mul_rpow (by norm_num) hY0] at h
  have hexp := exp_mixedBracket_rpow_le_mul hs0 hs1 hlam t k ℓ η
  have hprod0 : (0 : ℝ) ≤ (9 / 8) ^ (σ + 1)
      * mixedBracket (k - ℓ) (η - t • latticeToEuclidean ℓ) ^ (σ + 1) :=
    mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hY0 _)
  rw [sobolevGevreyWeight, sobolevGevreyWeight]
  calc mixedBracket k η ^ (σ + 1) * Real.exp (lam * mixedBracket k η ^ s)
      ≤ ((9 / 8) ^ (σ + 1)
            * mixedBracket (k - ℓ) (η - t • latticeToEuclidean ℓ) ^ (σ + 1))
          * (Real.exp (lam * mixedBracket (k - ℓ) (η - t • latticeToEuclidean ℓ) ^ s)
              * Real.exp (lam * mixedBracket ℓ (t • latticeToEuclidean ℓ) ^ s)) :=
        mul_le_mul hpow hexp (Real.exp_pos _).le hprod0
    _ = (9 / 8) ^ (σ + 1) * Real.exp (lam * mixedBracket ℓ (t • latticeToEuclidean ℓ) ^ s)
          * (mixedBracket (k - ℓ) (η - t • latticeToEuclidean ℓ) ^ (σ + 1)
              * Real.exp (lam
                  * mixedBracket (k - ℓ) (η - t • latticeToEuclidean ℓ) ^ s)) := by ring

/-- **`lem:P08-split-s` (`eq:P08-split-s`).** In Region II the `s`-power of the shifted bracket
splits *symmetrically* between the two frequencies:

`⟨Y⟩ˢ ≤ (8/7)·⟨X⟩^{s/2}·⟨Y⟩^{s/2}`.

This is the only symmetric weight distribution in the packet and it is the **sole source of the
`𝖣(t)` term** of `eq:P08-main` (`rem:P08-why-split`): the two half-powers land on the two different
arguments of the pairing, so what they cost is `‖⟨∇⟩^{s/2}B·‖²` rather than `‖B·‖²`.

The constant is `(8/7)^{s/2} ≤ (8/7)^{1/2} ≤ 8/7`, which needs `s ≤ 1`. -/
theorem mixedBracket_rpow_split_regionII {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (t : ℝ) (k ℓ : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d))
    (hZ : mixedBracket ℓ (t • latticeToEuclidean ℓ)
        ≤ (1 / 8) * mixedBracket (k - ℓ) (η - t • latticeToEuclidean ℓ)) :
    mixedBracket (k - ℓ) (η - t • latticeToEuclidean ℓ) ^ s
      ≤ (8 / 7) * (mixedBracket k η ^ (s / 2)
          * mixedBracket (k - ℓ) (η - t • latticeToEuclidean ℓ) ^ (s / 2)) := by
  obtain ⟨hlo, _⟩ := regionII_mixedBracket_bounds t k ℓ η hZ
  have hY0 : (0 : ℝ) < mixedBracket (k - ℓ) (η - t • latticeToEuclidean ℓ) :=
    mixedBracket_pos (k - ℓ) (η - t • latticeToEuclidean ℓ)
  have hX0 : (0 : ℝ) ≤ mixedBracket k η := (mixedBracket_pos k η).le
  have hYX : mixedBracket (k - ℓ) (η - t • latticeToEuclidean ℓ) ≤ (8 / 7) * mixedBracket k η := by
    linarith
  -- `⟨Y⟩^{s/2} ≤ (8/7)^{s/2}·⟨X⟩^{s/2} ≤ (8/7)·⟨X⟩^{s/2}`.
  have hhalf : mixedBracket (k - ℓ) (η - t • latticeToEuclidean ℓ) ^ (s / 2)
      ≤ (8 / 7) * mixedBracket k η ^ (s / 2) := by
    have h1 := Real.rpow_le_rpow hY0.le hYX (by linarith : (0 : ℝ) ≤ s / 2)
    rw [Real.mul_rpow (by norm_num) hX0] at h1
    have hc : ((8 : ℝ) / 7) ^ (s / 2) ≤ 8 / 7 := by
      calc ((8 : ℝ) / 7) ^ (s / 2) ≤ ((8 : ℝ) / 7) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 8 / 7 := Real.rpow_one _
    have hX0' : (0 : ℝ) ≤ mixedBracket k η ^ (s / 2) := Real.rpow_nonneg hX0 _
    calc mixedBracket (k - ℓ) (η - t • latticeToEuclidean ℓ) ^ (s / 2)
        ≤ ((8 : ℝ) / 7) ^ (s / 2) * mixedBracket k η ^ (s / 2) := h1
      _ ≤ (8 / 7) * mixedBracket k η ^ (s / 2) := mul_le_mul_of_nonneg_right hc hX0'
  have hsplit : mixedBracket (k - ℓ) (η - t • latticeToEuclidean ℓ) ^ s
      = mixedBracket (k - ℓ) (η - t • latticeToEuclidean ℓ) ^ (s / 2)
        * mixedBracket (k - ℓ) (η - t • latticeToEuclidean ℓ) ^ (s / 2) := by
    rw [← Real.rpow_add hY0]
    congr 1
    ring
  have hY0' : (0 : ℝ) ≤ mixedBracket (k - ℓ) (η - t • latticeToEuclidean ℓ) ^ (s / 2) :=
    Real.rpow_nonneg hY0.le _
  calc mixedBracket (k - ℓ) (η - t • latticeToEuclidean ℓ) ^ s
      = mixedBracket (k - ℓ) (η - t • latticeToEuclidean ℓ) ^ (s / 2)
        * mixedBracket (k - ℓ) (η - t • latticeToEuclidean ℓ) ^ (s / 2) := hsplit
    _ ≤ ((8 / 7) * mixedBracket k η ^ (s / 2))
        * mixedBracket (k - ℓ) (η - t • latticeToEuclidean ℓ) ^ (s / 2) :=
      mul_le_mul_of_nonneg_right hhalf hY0'
    _ = (8 / 7) * (mixedBracket k η ^ (s / 2)
        * mixedBracket (k - ℓ) (η - t • latticeToEuclidean ℓ) ^ (s / 2)) := by ring

/-! ## `lem:P08-core` — the bare-parameter commutator core -/

/-- The `symbolBE`↔`sobolevGevreyWeight` bridge at the mixed embedding: the two differ only in the
order of their two factors, so `symbolBE lam s σ (mixedEmbed k η)` *is* `B(k,η)` at Sobolev order
`σ+1`. This is what lets `Commutator/Core.lean`'s abstract engine be read off in the free
parameters `(σ, s, lam)` with no `LDParameters` in sight. -/
theorem symbolBE_mixedEmbed_eq_sobolevGevreyWeight (lam s σ : ℝ) (k : LatticeVec d)
    (η : EuclideanSpace ℝ (Fin d)) :
    symbolBE lam s σ (mixedEmbed k η) = sobolevGevreyWeight (σ + 1) lam s k η := by
  rw [symbolBE, jbr_mixedEmbed, sobolevGevreyWeight]
  ring

set_option linter.unusedVariables false in
/-- **`profileDerivConst` is positive** for `0 < s`, `0 ≤ σ`.

`hσ` is carried because every consumer already holds it and the blueprint states the lemma with it,
but it is **not consumed**: `max s (σ+1) ≥ s > 0` on its own, for any real `σ`. Hence the local
`linter.unusedVariables` suppression. -/
theorem profileDerivConst_pos {s σ : ℝ} (hs : 0 < s) (hσ : 0 ≤ σ) :
    0 < profileDerivConst s σ := by
  rw [profileDerivConst]
  have hmax : 0 < max s (σ + 1) := lt_of_lt_of_le hs (le_max_left _ _)
  positivity

/-- **`lem:P08-core` (`eq:P08-core`), over free parameters.** For `X = Y + Z` at the P08
configuration and `⟨Z⟩ ≤ (1/8)⟨Y⟩`,

`|B(X) − B(Y)| ≤ C_{s,σ}·⟨Z⟩·(λ/⟨Y⟩^{1−s} + 1/⟨Y⟩)·exp(c₀λ⟨Z⟩ˢ)·B(Y)`

with `B = sobolevGevreyWeight (σ+1) λ s`, `c₀ = s·8^{s−1}` and
`C_{s,σ} = (9/8)^{σ+1}·max(s, σ+1) = profileDerivConst s σ` — **verbatim `eq:P08-core`, no
existential constant and no `λ_∞`**.

This is the `rem:P08-unused` de-parametrization of `abs_symbolB_sub_commutator_le`: the four sign
conditions `0 ≤ λ`, `0 < s < 1`, `0 ≤ σ` are free hypotheses here rather than derived from an
`LDParameters` hierarchy that also carries `m > d/2`. No new mathematics: the underlying engine is
the same `symbolBE_commutator_core`, reached through the `mixedEmbed` bridges. -/
theorem abs_sobolevGevreyWeight_sub_commutator_le {σ s lam : ℝ} (hlam : 0 ≤ lam) (hs0 : 0 < s)
    (hs1 : s < 1) (hσ : 0 ≤ σ) (t : ℝ) (k ℓ : LatticeVec d) (η : EuclideanSpace ℝ (Fin d))
    (hZ : mixedBracket ℓ (t • latticeToEuclidean ℓ)
        ≤ (1 / 8) * mixedBracket (k - ℓ) (η - t • latticeToEuclidean ℓ)) :
    |sobolevGevreyWeight (σ + 1) lam s k η
        - sobolevGevreyWeight (σ + 1) lam s (k - ℓ) (η - t • latticeToEuclidean ℓ)|
      ≤ profileDerivConst s σ * mixedBracket ℓ (t • latticeToEuclidean ℓ)
          * (lam / mixedBracket (k - ℓ) (η - t • latticeToEuclidean ℓ) ^ (1 - s)
             + 1 / mixedBracket (k - ℓ) (η - t • latticeToEuclidean ℓ))
          * Real.exp ((s * (8 : ℝ) ^ (s - 1)) * lam
              * mixedBracket ℓ (t • latticeToEuclidean ℓ) ^ s)
          * sobolevGevreyWeight (σ + 1) lam s (k - ℓ) (η - t • latticeToEuclidean ℓ) := by
  have hX : mixedEmbed k η
      = mixedEmbed (k - ℓ) (η - t • latticeToEuclidean ℓ)
        + mixedEmbed ℓ (t • latticeToEuclidean ℓ) := by
    rw [← mixedEmbed_add]
    congr 1 <;> abel
  have hZbr : jbr (mixedEmbed ℓ (t • latticeToEuclidean ℓ))
      ≤ (1 / 8) * jbr (mixedEmbed (k - ℓ) (η - t • latticeToEuclidean ℓ)) := by
    rw [jbr_mixedEmbed, jbr_mixedEmbed]
    exact hZ
  have hcore := symbolBE_commutator_core lam s σ
    (mixedEmbed (k - ℓ) (η - t • latticeToEuclidean ℓ))
    (mixedEmbed ℓ (t • latticeToEuclidean ℓ))
    (mixedEmbed k η) hlam hs0 hs1 hσ hX hZbr
  simp only [symbolBE_mixedEmbed_eq_sobolevGevreyWeight, jbr_mixedEmbed] at hcore
  exact hcore

end LandauDamping.Nonlinear

namespace LandauDamping

open CylinderFourier LandauDamping.Nonlinear PeriodicBox

variable {d : ℕ}

/-- **`lem:P08-core` in `LDParameters` form, derived from the bare statement.**

Two rewrites off `Nonlinear.abs_sobolevGevreyWeight_sub_commutator_le`: `symbolB` *is*
`sobolevGevreyWeight (σ+1) (lam P t) P.s` (`symbolB_eq_sobolevGevreyWeight`), and the four sign
conditions come from the `LDParameters` hierarchy exactly as they do in
`abs_symbolB_sub_commutator_le`.

The primed name exists so that callers already holding an `LDParameters` are unaffected by the
bare-parameter restatement above.

**Correction.** An earlier version of this docstring said the blueprint's alternative — re-proving
the unprimed `abs_symbolB_sub_commutator_le` *in place* from the bare statement — "would be an
import cycle". **That is false.** The bare statement's two ingredients, `jbr_mixedEmbed` and
`mixedEmbed_add`, live in `Commutator/FieldBridge.lean` itself, beside the unprimed declaration, so
the bare form could be stated there and the unprimed one re-proved from it with no import change.
The real situation is that this repository now holds **two statement-identical declarations** of the
`LDParameters` form, each derived separately from `symbolBE_commutator_core`. That is accepted as
the cost of keeping P08's layer free of `LDParameters` without editing a module outside the packet;
it is not forced, and it is a drift surface. If the two ever disagree, this is the pair to look at. -/
theorem abs_symbolB_sub_commutator_le' (P : LDParameters d) (t : ℝ)
    (k ℓ : LatticeVec d) (η : EuclideanSpace ℝ (Fin d))
    (hZ : mixedBracket ℓ (t • latticeToEuclidean ℓ)
        ≤ (1 / 8) * mixedBracket (k - ℓ) (η - t • latticeToEuclidean ℓ)) :
    |symbolB P t k η - symbolB P t (k - ℓ) (η - t • latticeToEuclidean ℓ)|
      ≤ profileDerivConst P.s P.sigma * mixedBracket ℓ (t • latticeToEuclidean ℓ)
          * (lam P t / mixedBracket (k - ℓ) (η - t • latticeToEuclidean ℓ) ^ (1 - P.s)
             + 1 / mixedBracket (k - ℓ) (η - t • latticeToEuclidean ℓ))
          * Real.exp ((P.s * (8 : ℝ) ^ (P.s - 1)) * lam P t
              * mixedBracket ℓ (t • latticeToEuclidean ℓ) ^ P.s)
          * symbolB P t (k - ℓ) (η - t • latticeToEuclidean ℓ) := by
  have hs0 : 0 < P.s := by linarith [P.hs_lo]
  have hs1 : P.s < 1 := lt_of_lt_of_le P.hs P.hsstar
  have hσ : 0 ≤ P.sigma := by
    have hd : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast P.hd
    linarith [P.hsigma, P.hb, hd]
  have hlam0 : 0 ≤ lam P t := (lam_pos P t).le
  have h := Nonlinear.abs_sobolevGevreyWeight_sub_commutator_le (d := d) hlam0 hs0 hs1 hσ t k ℓ η hZ
  simpa only [← symbolB_eq_sobolevGevreyWeight] using h

end LandauDamping
