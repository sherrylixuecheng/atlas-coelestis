import Mathlib
import LandauDamping.Base.FieldTrace.FiberSobolev.Wq2Aggregate

/-!
# The two-factor fibre bound and the pointwise density-trace bound -- P00A `M008.h`/`M009`

The end of the `M008`/`M009` chain, and two labelled deliverables:

* **`eq:P00A-fiber-Wq2`** -- the packet's two-factor form of the regularized-fibre `W^{q,2}` bound;
* **`cor:P00A-density-trace-bound`** -- the pointwise bound on `ρ̂_ε[h](t,k)` itself.

## `M008.h`: the `(1+|k|)^{-q}` factor is *absorbed*, not proved separately

`M008.g` already gives the stronger single-Gaussian bound. The packet's decorative
`(1+|k|)^{-q}` factor comes out of it by **halving the Gaussian exponent**, using the elementary
one-variable fact that a Gaussian dominates a polynomial:

    (1+r)^q ≤ e^{q²/(4b)} · e^{b r²}      for `b > 0`, `r ≥ 0`

(`one_add_pow_le_exp_quadratic`). The proof is `1 + r ≤ e^r` raised to the `q`-th power, plus
`q·r ≤ q²/(4b) + b r²`, which is the perfect square `(2br − q)²/(4b) ≥ 0`. Taking `b = ε²/2`
turns `e^{-ε²|k|²}` into `Cabs ε q · (1+|k|)^{-q} · e^{-(ε²/2)|k|²}`: **the polynomial factor is
paid for with half the Gaussian rate.**

So the two-factor form is strictly *weaker* than `M008.g`, and exists only because it is the shape
the packet states and the downstream field bounds cite. Recorded so nobody mistakes it for the
stronger result.

## `M009`: the bound is uniform in time, and that is free

`densityTrace ε a t k = Ĵ_ε h_k(kt)` evaluates the fibre at the point `η = k·t`. The `S3`
sup-embedding of `M007.g` is **pointwise** — that is exactly why slice 3 routed it through Fourier
inversion rather than an `L^∞` estimate — so it applies at that one point with no continuity
argument, and `‖J_ε a k‖_{W^{q,2}}` does not involve `t` at all.

Hence the bound is **uniform in `t`, for every real `t`**, and the hypothesis `t ∈ [0,T]` is
carried only to match the downstream pullback estimates. It is genuinely unused: named `_ht`, and
`T` does not appear in the constant. That is the seventh unused source hypothesis in Phase 4, and
unlike the others it is unused *by design* — the source flags it `uniform_in_time`.

## `√(latticeFreqSq k)` is `latticeNorm k`

The source writes the polynomial factor as `(1 + √(latticeFreqSq k))^{-q}`. Under the Stage-4
re-typing `latticeFreqSq k` is `latticeNorm k ^ 2`, and `latticeNorm` is a norm, so the square root
disappears: the factor is `(1 + latticeNorm k)^{-q}`. **This is a simplification of the statement,
not a change to it** — it removes a `Real.sqrt` that was only there because the source lacked a
named lattice norm. Two `have`s of the source's proof (`hs2`, and the nonnegativity of the radicand)
become trivial as a result, which is why the proof here is shorter.

## Provenance

Migrated from `PDE/HarmonicAnalysis/FieldTrace/FiberSobolev.lean` lines 3013-3248 (milestones
`M008.h`, `M009`) at TestProject tag `phase4-reference` (`d806e17`). Statements verbatim modulo the
pullback vocabulary, the `latticeNorm` simplification above, and the `c_d`-free constant inherited
from slice 6b.
-/

open MeasureTheory
open CylinderFourier
open PeriodicBox
open Geometry
open CoordSobolev
open scoped BigOperators ENNReal NNReal ContDiff

namespace FieldTrace

noncomputable section

section M008h

variable {d n : ℕ} {ε : ℝ}

/-- **`M008.h` (the reusable one-variable lemma).** A Gaussian dominates a polynomial: for `b > 0`,
every `q`, and `r ≥ 0`,

    (1 + r) ^ q  ≤  e^{q²/(4b)} · e^{b r²}.

`1 + r ≤ e^r` raised to the `q`-th power gives `(1+r)^q ≤ e^{qr}`, and
`q·r ≤ q²/(4b) + b r²` because the difference is the perfect square `(2br − q)²/(4b) ≥ 0`.

**No Landau-damping content whatsoever** — a candidate for the promotion ledger. -/
theorem one_add_pow_le_exp_quadratic {b : ℝ} (hb : 0 < b) (q : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (1 + r) ^ q ≤ Real.exp ((q : ℝ) ^ 2 / (4 * b)) * Real.exp (b * r ^ 2) := by
  have hexp : (q : ℝ) * r ≤ (q : ℝ) ^ 2 / (4 * b) + b * r ^ 2 := by
    rw [← sub_nonneg]
    have heq : (q : ℝ) ^ 2 / (4 * b) + b * r ^ 2 - (q : ℝ) * r
        = (2 * b * r - (q : ℝ)) ^ 2 / (4 * b) := by
      field_simp
      ring
    rw [heq]
    positivity
  calc (1 + r) ^ q
      ≤ (Real.exp r) ^ q :=
        pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp r]) q
    _ = Real.exp ((q : ℝ) * r) := (Real.exp_natCast_mul q r).symm
    _ ≤ Real.exp ((q : ℝ) ^ 2 / (4 * b) + b * r ^ 2) := Real.exp_le_exp.mpr hexp
    _ = Real.exp ((q : ℝ) ^ 2 / (4 * b)) * Real.exp (b * r ^ 2) := Real.exp_add _ _

/-- **`M008.h`.** The absorption constant `Cabs ε q := e^{q²/(2ε²)}`, matching `q²/(4b)` at
`b = ε²/2`. Explicit, finite, positive; only `Cabs_pos` is consumed. -/
noncomputable def Cabs (ε : ℝ) (q : ℕ) : ℝ :=
  Real.exp ((q : ℝ) ^ 2 / (2 * ε ^ 2))

theorem Cabs_pos (ε : ℝ) (q : ℕ) : 0 < Cabs ε q :=
  Real.exp_pos _

/-- **`M008.h` (the absorption step).**

    e^{-ε²|k|²}  ≤  Cabs ε q · (1 + |k|)^{-q} · e^{-(ε²/2)|k|²}.

**The polynomial factor is paid for with half the Gaussian rate** — the special case `b = ε²/2`,
`r = |k|` of the lemma above. Note the exponent on the right is `ε²/2`, not `ε²`: this is where the
two-factor form becomes strictly weaker than `M008.g`. -/
theorem exp_neg_latticeNormSq_le (hε : 0 < ε) (q : ℕ) (k : LatticeVec d) :
    Real.exp (-(ε ^ 2) * latticeNorm k ^ 2)
      ≤ Cabs ε q * (1 + latticeNorm k) ^ (-(q : ℝ))
          * Real.exp (-(ε ^ 2 / 2) * latticeNorm k ^ 2) := by
  have hs0 : 0 ≤ latticeNorm k := latticeNorm_nonneg k
  have h1s : (0 : ℝ) < 1 + latticeNorm k := by linarith
  have hb : (0 : ℝ) < ε ^ 2 / 2 := by have := pow_pos hε 2; linarith
  have hcore : (1 + latticeNorm k) ^ q
      ≤ Cabs ε q * Real.exp (ε ^ 2 / 2 * latticeNorm k ^ 2) := by
    have h := one_add_pow_le_exp_quadratic hb q hs0
    calc (1 + latticeNorm k) ^ q
        ≤ Real.exp ((q : ℝ) ^ 2 / (4 * (ε ^ 2 / 2)))
            * Real.exp (ε ^ 2 / 2 * latticeNorm k ^ 2) := h
      _ = Cabs ε q * Real.exp (ε ^ 2 / 2 * latticeNorm k ^ 2) := by
          simp only [Cabs]
          rw [show (4 : ℝ) * (ε ^ 2 / 2) = 2 * ε ^ 2 from by ring]
  have hP : (0 : ℝ) < (1 + latticeNorm k) ^ q := pow_pos h1s q
  have hrpow : (1 + latticeNorm k) ^ (-(q : ℝ)) = ((1 + latticeNorm k) ^ q)⁻¹ := by
    rw [Real.rpow_neg h1s.le, Real.rpow_natCast]
  have key : Real.exp (-(ε ^ 2) * latticeNorm k ^ 2) * (1 + latticeNorm k) ^ q
      ≤ Cabs ε q * Real.exp (-(ε ^ 2 / 2) * latticeNorm k ^ 2) := by
    calc Real.exp (-(ε ^ 2) * latticeNorm k ^ 2) * (1 + latticeNorm k) ^ q
        ≤ Real.exp (-(ε ^ 2) * latticeNorm k ^ 2)
            * (Cabs ε q * Real.exp (ε ^ 2 / 2 * latticeNorm k ^ 2)) :=
          mul_le_mul_of_nonneg_left hcore (Real.exp_pos _).le
      _ = Cabs ε q * Real.exp (-(ε ^ 2 / 2) * latticeNorm k ^ 2) := by
          rw [show Real.exp (-(ε ^ 2) * latticeNorm k ^ 2)
                * (Cabs ε q * Real.exp (ε ^ 2 / 2 * latticeNorm k ^ 2))
              = Cabs ε q * (Real.exp (-(ε ^ 2) * latticeNorm k ^ 2)
                * Real.exp (ε ^ 2 / 2 * latticeNorm k ^ 2)) from by ring,
            ← Real.exp_add,
            show -(ε ^ 2) * latticeNorm k ^ 2 + ε ^ 2 / 2 * latticeNorm k ^ 2
              = -(ε ^ 2 / 2) * latticeNorm k ^ 2 from by ring]
  rw [hrpow,
    show Cabs ε q * ((1 + latticeNorm k) ^ q)⁻¹
          * Real.exp (-(ε ^ 2 / 2) * latticeNorm k ^ 2)
        = Cabs ε q * Real.exp (-(ε ^ 2 / 2) * latticeNorm k ^ 2)
            / (1 + latticeNorm k) ^ q from by ring,
    le_div_iff₀ hP]
  exact key

/-! ### `eq:P00A-fiber-Wq2` -- **retired by the P11 slice-3 repair**

`regularized_fiber_Wq2_bound` stood here. It bounded the fibre's `η`-Sobolev norm
`etaSobolevNorm q (JepsX ε a k)`, and there is no route to any such bound that does not identify
the derivatives `∂^α J_ε` -- which after the repair means differentiating under the integral
against an `L²` datum, i.e. the Gaussian-domination convolution calculus that the slice-3 gate
priced and declined. See `FiberBounds.lean`'s disposal note.

**Its only consumer was `densityTrace_bound`, which no longer needs it**: `M009` now goes straight
through `HeatConv.norm_Jeps_le` (Cauchy-Schwarz in `ξ`), with no Sobolev embedding and no `S3Reg`
bundle anywhere in the chain. `Cabs` and `exp_neg_latticeNormSq_le` above are left in place and
are now unused by this chain; they are `Seps`-side facts and deleting them is a separate decision.
-/

end M008h

section M009

variable {d : ℕ} {ε : ℝ}

/-- **`cor:P00A-density-trace-bound` / `eq:P00A-density-trace-bound`, the `M009` deliverable.**

    |ρ̂_ε[h](t,k)|  ≤  C · (1 + |k|)^{-q} · e^{-cε²|k|²} · ‖h‖_{L²},

with `C := CqCore d q · (CepsHonest d d ε q · Cabs ε q)` — the Sobolev-embedding constant times the
fibre constant — and `c := 1/2`.

**Uniform in `t`, and that costs nothing.** `densityTrace` evaluates the fibre at the single point
`η = k·t`, and `HeatConv.norm_Jeps_le` is uniform in `η`, so the right-hand side contains no `t` at
all. The hypothesis `t ∈ [0,T]` is genuinely unused (`_ht`) and `T` does not appear in the
constant; it is carried to match the shapes the downstream pullback estimates are stated in.

**Re-proved in P11 slice 3, statement verbatim, witness different.** The chain is now
Cauchy-Schwarz alone -- **no `sobolev_sup_embedding`, no `S3RegX`, no `W^{q,2}` aggregate.** The
two decorative factors are paid for on the support of the cutoff: `Π_ε(k) ≠ 0` forces
`|k| ≤ 1/ε`, where `(1+|k|)^q ≤ (1+1/ε)^q` and `e^{-ε²|k|²/2} ≥ e^{-1/2}`, and off the support the
left-hand side is `0`. Hence the witnesses

    C := (8πε²)^{-d/4} · (1+1/ε)^q · e^{1/2},   c := 1/2,

both explicit and both `ε`-dependent, exactly as the pre-repair witnesses were. `d < 2q` is now
unused by the proof (`_hq`), being the Sobolev-embedding threshold; it is kept in the signature
because every downstream consumer supplies it and the statement is quoted verbatim. -/
theorem densityTrace_bound (q : ℕ) (hε : 0 < ε) (_hq : d < 2 * q) (T : ℝ) :
    ∃ C > 0, ∃ c > 0, ∀ (a : MixedCoeffField d d)
      (_hmeas : ∀ k : LatticeVec d, AEStronglyMeasurable (a k) volume) (_ha : MixedCoeffL2 a)
      (t : ℝ) (_ht : t ∈ Set.Icc (0 : ℝ) T) (k : LatticeVec d),
      ‖densityTrace ε a t k‖
        ≤ C * (1 + latticeNorm k) ^ (-(q : ℝ))
            * Real.exp (-(c * ε ^ 2) * latticeNorm k ^ 2) * mixedL2Norm a := by
  have hbase : (0 : ℝ) < (8 * Real.pi * ε ^ 2) ^ (-(d : ℝ) / 4) :=
    Real.rpow_pos_of_pos (by positivity) _
  have hinv : (0 : ℝ) < 1 + ε⁻¹ := by positivity
  refine ⟨(8 * Real.pi * ε ^ 2) ^ (-(d : ℝ) / 4) * (1 + ε⁻¹) ^ q * Real.exp (1 / 2),
    by positivity, (1 / 2 : ℝ), by norm_num, ?_⟩
  intro a hmeas ha t _ht k
  have hM : 0 ≤ mixedL2Norm a := mixedL2Norm_nonneg a
  have h1k : (0 : ℝ) < 1 + latticeNorm k := by linarith [latticeNorm_nonneg k]
  have hrpow : (1 + latticeNorm k) ^ (-(q : ℝ)) = ((1 + latticeNorm k) ^ q)⁻¹ := by
    rw [Real.rpow_neg h1k.le, Real.rpow_natCast]
  -- the fibre `L²` norm never exceeds the total `L²` norm (`M006`)
  have hAle : (eLpNorm (a k) 2 volume).toReal ≤ mixedL2Norm a := by
    have hA_eq : (eLpNorm (a k) 2 volume).toReal
        = Real.sqrt ((∫⁻ η, mixedCoeffSquareIntegrand a k η).toReal) := by
      rw [eLpNorm_fiber_eq a k (hmeas k), ← ENNReal.toReal_rpow]
      exact (Real.sqrt_eq_rpow _).symm
    rw [hA_eq]
    exact fiber_L2_le a ha k
  by_cases hk : latticeNorm k ≤ ε⁻¹
  · -- on the support of the cutoff: `Π_ε(k) = 1`, and both decorative factors are `≥` a constant
    have hεk : ε * latticeNorm k ≤ 1 := by
      have h := mul_le_mul_of_nonneg_left hk hε.le
      rwa [mul_inv_cancel₀ (ne_of_gt hε)] at h
    have hsq : ε ^ 2 * latticeNorm k ^ 2 ≤ 1 := by
      nlinarith [latticeNorm_nonneg k, hε.le, mul_nonneg hε.le (latticeNorm_nonneg k)]
    have hu : (1 : ℝ) ≤ (1 + ε⁻¹) ^ q * ((1 + latticeNorm k) ^ q)⁻¹ := by
      rw [le_mul_inv_iff₀ (pow_pos h1k q), one_mul]
      exact pow_le_pow_left₀ h1k.le (by linarith) q
    have hv : (1 : ℝ)
        ≤ Real.exp (1 / 2) * Real.exp (-(1 / 2 * ε ^ 2) * latticeNorm k ^ 2) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith)
    have hlhs : ‖densityTrace ε a t k‖
        ≤ (8 * Real.pi * ε ^ 2) ^ (-(d : ℝ) / 4) * mixedL2Norm a := by
      have h := norm_Jeps_le hε a hmeas ha k (t • latticeToEuclidean k)
      rw [densityTrace_def]
      refine h.trans ?_
      rw [Pieps_eq_one_of_le hk, one_mul]
      exact mul_le_mul_of_nonneg_left hAle hbase.le
    refine hlhs.trans ?_
    have hstep : (8 * Real.pi * ε ^ 2) ^ (-(d : ℝ) / 4) * (1 * 1)
        ≤ (8 * Real.pi * ε ^ 2) ^ (-(d : ℝ) / 4)
            * (((1 + ε⁻¹) ^ q * ((1 + latticeNorm k) ^ q)⁻¹)
                * (Real.exp (1 / 2) * Real.exp (-(1 / 2 * ε ^ 2) * latticeNorm k ^ 2))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hu hv zero_le_one (by linarith)) hbase.le
    calc (8 * Real.pi * ε ^ 2) ^ (-(d : ℝ) / 4) * mixedL2Norm a
        = ((8 * Real.pi * ε ^ 2) ^ (-(d : ℝ) / 4) * (1 * 1)) * mixedL2Norm a := by ring
      _ ≤ ((8 * Real.pi * ε ^ 2) ^ (-(d : ℝ) / 4)
            * (((1 + ε⁻¹) ^ q * ((1 + latticeNorm k) ^ q)⁻¹)
                * (Real.exp (1 / 2)
                    * Real.exp (-(1 / 2 * ε ^ 2) * latticeNorm k ^ 2)))) * mixedL2Norm a :=
          mul_le_mul_of_nonneg_right hstep hM
      _ = (8 * Real.pi * ε ^ 2) ^ (-(d : ℝ) / 4) * (1 + ε⁻¹) ^ q * Real.exp (1 / 2)
            * (1 + latticeNorm k) ^ (-(q : ℝ))
            * Real.exp (-(1 / 2 * ε ^ 2) * latticeNorm k ^ 2) * mixedL2Norm a := by
          rw [hrpow]; ring
  · -- off the support: the cutoff kills the mode outright
    have hzero : ‖densityTrace ε a t k‖ = 0 := by
      rw [densityTrace_def, Jeps_apply, Pieps_eq_zero_of_lt (not_le.mp hk)]
      simp
    rw [hzero]
    have : (0 : ℝ) ≤ (1 + latticeNorm k) ^ (-(q : ℝ)) :=
      Real.rpow_nonneg h1k.le _
    positivity

end M009

end

end FieldTrace
