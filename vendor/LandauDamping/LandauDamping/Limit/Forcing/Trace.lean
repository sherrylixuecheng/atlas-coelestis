import LandauDamping.Base.GevreySymbol.MomentSum
import LandauDamping.Gevrey.Background.Field
import LandauDamping.Gevrey.EnergyBootstrap.Instantiation
import LandauDamping.Limit.BareField

/-!
# P21 Part A — the **bare** density trace is dominated by the Gevrey energy (`eq:P08-T`)

`GlobalData09.hTr` asks for a bound of the density norm `‖𝖠ρ(t)‖_{ℓ²_k}` by the energy
`𝖤(t) = ∑_{|α| ≤ ⌊m⌋₊} ‖𝖡 v^α f(t)‖`, with a constant that is uniform in `t` and free of the
regularization parameter `ε`. This file proves it on the **coefficient carrier**, at the **bare**
density trace `Limit.bareTrace b t k = b k (t·k)`.

## Why this is a derivation and not `MATH-P08-trace`'s open item

`MATH-P08-trace` prices `eq:P08-T` as open because "the trace is of `J_ε f_ε` and not of
`S_ε f_ε`", which needs a uniform-in-`ε` Gevrey-weighted approximate-identity estimate for `θ̂_ε`
that P04 declines. **That obstruction is about the `J_ε`-regularized trace and is bypassed here,
not solved.** On the coefficient carrier the density is available bare — `Limit.bareTrace`, with
`Limit.densityTrace_eq_bareTrace` an outright `rfl` — and at the bare trace the whole content of
`eq:P08-T` is:

1. the free-transport line `η = t·k` is **one** point of the velocity-frequency fibre, so each
   summand of `Background.streamNormA` is dominated by that fibre's supremum (`le_iSup`); and
2. `FieldTrace.tsum_fiber_sup_le` (`lem:P11-sup`, `Base/GevreySymbol/MomentSum.lean`) bounds the
   `ℓ²(k)` norm of those fibre suprema by `C_sup · ∑_{|α| ≤ q} 𝓜(Ψ·â_α)^{1/2}`, whose right-hand
   side **is** `Csup · enerFun` once `FieldTrace.ofReal_sqrt_toReal` turns each
   `weightedCoeffSq ^ (1/2)` into a `gevreyNormB` (this is where the finiteness hypothesis `hfin`
   is spent, and the only place).

No `θ_ε` transfer and no `ε` appear anywhere below. The whole file is `ε`-free.

## `t`-uniformity of the constant

Step 2 delivers `Csup d ⌊m⌋₊ (λ(t)) s (σ+1)`, whose Gevrey radius still depends on `t`.
`streamNormA_bareTrace_le_enerFun_uniform` removes that dependence by `FieldTrace.Csup_mono_mu` at
`λ(t) ≤ λ(0)` (`lam_le_lam_zero`, which is where — and the only place where — `0 ≤ t` is used),
landing the `t`-uniform, `ε`-free constant `Csup d ⌊m⌋₊ (λ(0)) s (σ+1)`.

## Index set, and the density order

`Background.streamNormA` is the **full**-lattice density norm, where `eq:P07-l2k` writes `ℤ^d_*`
and `Rho_eps` is indexed by `{k // k ≠ 0}` (`LBL-P07-F4`, `DEC-P21-zero-mode`). The bound proved
here is the full-lattice one, which dominates the punctured one — `Limit.punctStreamNormA` and
`Limit.punctStreamNormA_le_streamNormA`, at the end of this file — so the punctured form
`Limit.traceRof` consumes is free.

The **density order is a parameter** `r ≤ P.sigma + 1`, added at GATE P22-A: `eq:P09-Rfun`'s `𝖱`
is the `𝖠`-weighted norm at order `σ`, while `eq:P08-T`'s right-hand side is the `𝖡`-weighted
energy at `σ + 1`. The order gap costs nothing here — one application of
`CylinderFourier.sobolevGevreyWeight_mono_sigma` on the trace line — and the landed order-`σ+1`
statements are the instances `r := P.sigma + 1` (`DEC-P22-density-order`).

## Source

`IntakeTex/P08_energy_nonlinear_commutator_pedantic.tex`, `eq:P08-T` (the trace bound (T)), read
on the coefficient carrier at the bare trace.
-/

namespace LandauDamping

open Background CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ENNReal ContDiff

noncomputable section

variable {d : ℕ}

/-! ## A2 — the density norm is monotone in the Sobolev order -/

/-- **`Background.streamNormA` increases with its Sobolev order.**

`‖𝖠ρ(t)‖` at order `σ` is at most `‖𝖠ρ(t)‖` at order `σ' ≥ σ`, because the mixed
Sobolev–Gevrey weight is (`CylinderFourier.sobolevGevreyWeight_mono_sigma`) and the bracket is
`≥ 1` everywhere.

`hsum` is not optional: `streamNormA` is a `tsum`, hence the junk value `0` on a non-summable
family, and without summability of the **larger** side the inequality would read `√(∑…) ≤ 0`.
Summability of the smaller side is then free by comparison.

Interval and regime: every `σ ≤ σ'`, every Gevrey radius `lam` (**no sign condition** — the
weight's `λ`-factor is common to both sides), every `s`, every `t`, every `ρ`.

Faithfulness: exact. -/
theorem streamNormA_mono_order {σ σ' lam s t : ℝ} (h : σ ≤ σ') (ρ : LatticeVec d → ℂ)
    (hsum : Summable fun k : LatticeVec d =>
      (sobolevGevreyWeight σ' lam s k (t • latticeToEuclidean k) * ‖ρ k‖) ^ 2) :
    streamNormA σ lam s t ρ ≤ streamNormA σ' lam s t ρ := by
  have hterm : ∀ k : LatticeVec d,
      (sobolevGevreyWeight σ lam s k (t • latticeToEuclidean k) * ‖ρ k‖) ^ 2
        ≤ (sobolevGevreyWeight σ' lam s k (t • latticeToEuclidean k) * ‖ρ k‖) ^ 2 := by
    intro k
    have hw : sobolevGevreyWeight σ lam s k (t • latticeToEuclidean k)
        ≤ sobolevGevreyWeight σ' lam s k (t • latticeToEuclidean k) :=
      sobolevGevreyWeight_mono_sigma h lam s k (t • latticeToEuclidean k)
    have h0 : (0 : ℝ) ≤ sobolevGevreyWeight σ lam s k (t • latticeToEuclidean k) :=
      sobolevGevreyWeight_nonneg σ lam s k (t • latticeToEuclidean k)
    have hn : (0 : ℝ) ≤ ‖ρ k‖ := norm_nonneg _
    gcongr
  have hsum0 : Summable fun k : LatticeVec d =>
      (sobolevGevreyWeight σ lam s k (t • latticeToEuclidean k) * ‖ρ k‖) ^ 2 :=
    Summable.of_nonneg_of_le (fun k => sq_nonneg _) hterm hsum
  exact Real.sqrt_le_sqrt (Summable.tsum_le_tsum hterm hsum0 hsum)

/-! ## A3 — the trace line is one point of the fibre -/

/-- **The bare-trace density norm is dominated by the `ℓ²(k)` norm of the fibre suprema, at any
Sobolev order at or below the fibre-supremum's own.**

`Limit.bareTrace (a 0) t k = a 0 k (t·k)` reads the coefficient field at the single
velocity-frequency `η = t·k`, so every summand of `Background.streamNormA` is the value at one
point of the supremum `⨆_η Ψ(k,η)‖a_0(k,η)‖` that `FieldTrace.tsum_fiber_sup_le` bounds. The
statement is in `ℝ≥0∞` on purpose: the right-hand side has no junk value there, and the left-hand
side's `tsum` is compared to it through `ENNReal.ofReal` with no summability hypothesis (a
divergent real `tsum` is `0`, and the bound is then trivial).

**The two orders `r' ≤ r` are separate on purpose (GATE P22-A).** `eq:P09-Rfun`'s density scalar
`𝖱` is at the source's `𝖠`-order `σ`, while `eq:P08-T`'s right-hand side — the energy — is at the
`𝖡`-order `σ + 1`; the gap costs nothing here, being one application of
`CylinderFourier.sobolevGevreyWeight_mono_sigma` on the trace line. The landed order-`σ+1` form is
the instance `r' := r`.

Interval and regime: every `(r, r', μ, p, t)` with `r' ≤ r`, **no** sign condition on `t`, and
every moment family `a`; the only structural inputs are `sobolevGevreyWeight_nonneg` and
`sobolevGevreyWeight_mono_sigma`.

Faithfulness: exact. -/
theorem ennStreamNormA_bareTrace_le_tsum_fiber_sup {r r' mu p t : ℝ} (hr : r' ≤ r)
    (a : (Fin d → ℕ) → MixedCoeffField d d) :
    ENNReal.ofReal (streamNormA r' mu p t (Limit.bareTrace (a 0) t))
      ≤ (∑' k : LatticeVec d, (⨆ η : EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal (sobolevGevreyWeight r mu p k η * ‖a 0 k η‖)) ^ 2) ^ ((1 : ℝ) / 2) := by
  classical
  have hx0 : ∀ k : LatticeVec d, (0 : ℝ) ≤
      sobolevGevreyWeight r' mu p k (t • latticeToEuclidean k)
        * ‖a 0 k (t • latticeToEuclidean k)‖ := fun k =>
    mul_nonneg (sobolevGevreyWeight_nonneg r' mu p k _) (norm_nonneg _)
  have hnorm : streamNormA r' mu p t (Limit.bareTrace (a 0) t)
      = Real.sqrt (∑' k : LatticeVec d,
          (sobolevGevreyWeight r' mu p k (t • latticeToEuclidean k)
            * ‖a 0 k (t • latticeToEuclidean k)‖) ^ 2) := rfl
  have hS0 : (0 : ℝ) ≤ ∑' k : LatticeVec d,
      (sobolevGevreyWeight r' mu p k (t • latticeToEuclidean k)
        * ‖a 0 k (t • latticeToEuclidean k)‖) ^ 2 :=
    tsum_nonneg fun _ => sq_nonneg _
  -- Step 1: crossing `ℝ → ℝ≥0∞` costs nothing, in either summability branch.
  have hstep1 : ENNReal.ofReal (∑' k : LatticeVec d,
        (sobolevGevreyWeight r' mu p k (t • latticeToEuclidean k)
          * ‖a 0 k (t • latticeToEuclidean k)‖) ^ 2)
      ≤ ∑' k : LatticeVec d, ENNReal.ofReal
          ((sobolevGevreyWeight r' mu p k (t • latticeToEuclidean k)
            * ‖a 0 k (t • latticeToEuclidean k)‖) ^ 2) := by
    by_cases hsum : Summable fun k : LatticeVec d =>
        (sobolevGevreyWeight r' mu p k (t • latticeToEuclidean k)
          * ‖a 0 k (t • latticeToEuclidean k)‖) ^ 2
    · exact le_of_eq (ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hsum)
    · rw [tsum_eq_zero_of_not_summable hsum]
      simp
  -- Step 2: the trace line is one point of the fibre, after the order shift `r' ≤ r`.
  have hstep2 : ∀ k : LatticeVec d, ENNReal.ofReal
        ((sobolevGevreyWeight r' mu p k (t • latticeToEuclidean k)
          * ‖a 0 k (t • latticeToEuclidean k)‖) ^ 2)
      ≤ (⨆ η : EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal (sobolevGevreyWeight r mu p k η * ‖a 0 k η‖)) ^ 2 := by
    intro k
    have hord : sobolevGevreyWeight r' mu p k (t • latticeToEuclidean k)
          * ‖a 0 k (t • latticeToEuclidean k)‖
        ≤ sobolevGevreyWeight r mu p k (t • latticeToEuclidean k)
          * ‖a 0 k (t • latticeToEuclidean k)‖ :=
      mul_le_mul_of_nonneg_right
        (sobolevGevreyWeight_mono_sigma hr mu p k (t • latticeToEuclidean k)) (norm_nonneg _)
    have hpt : ENNReal.ofReal (sobolevGevreyWeight r' mu p k (t • latticeToEuclidean k)
          * ‖a 0 k (t • latticeToEuclidean k)‖)
        ≤ ⨆ η : EuclideanSpace ℝ (Fin d),
            ENNReal.ofReal (sobolevGevreyWeight r mu p k η * ‖a 0 k η‖) :=
      le_trans (ENNReal.ofReal_le_ofReal hord)
        (le_iSup (fun η : EuclideanSpace ℝ (Fin d) =>
          ENNReal.ofReal (sobolevGevreyWeight r mu p k η * ‖a 0 k η‖))
          (t • latticeToEuclidean k))
    calc ENNReal.ofReal
          ((sobolevGevreyWeight r' mu p k (t • latticeToEuclidean k)
            * ‖a 0 k (t • latticeToEuclidean k)‖) ^ 2)
        = ENNReal.ofReal (sobolevGevreyWeight r' mu p k (t • latticeToEuclidean k)
            * ‖a 0 k (t • latticeToEuclidean k)‖) ^ 2 := by
          rw [ENNReal.ofReal_pow (hx0 k)]
      _ ≤ _ := by gcongr
  calc ENNReal.ofReal (streamNormA r' mu p t (Limit.bareTrace (a 0) t))
      = ENNReal.ofReal (∑' k : LatticeVec d,
          (sobolevGevreyWeight r' mu p k (t • latticeToEuclidean k)
            * ‖a 0 k (t • latticeToEuclidean k)‖) ^ 2) ^ ((1 : ℝ) / 2) := by
        rw [hnorm, Real.sqrt_eq_rpow,
          ENNReal.ofReal_rpow_of_nonneg hS0 (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 2)]
    _ ≤ (∑' k : LatticeVec d, ENNReal.ofReal
          ((sobolevGevreyWeight r' mu p k (t • latticeToEuclidean k)
            * ‖a 0 k (t • latticeToEuclidean k)‖) ^ 2)) ^ ((1 : ℝ) / 2) := by
        gcongr
    _ ≤ _ := by
        gcongr with k
        exact hstep2 k

/-! ## A4 — `eq:P08-T` at the bare trace, with the `t`-dependent constant -/

/-- **`eq:P08-T` on the coefficient carrier, at the bare density trace.**

    ‖𝖠ρ(t)‖_{ℓ²_k} ≤ C_sup(d, ⌊m⌋₊, λ(t), s, σ+1) · 𝖤(t)

with `ρ = Limit.bareTrace (a 0) t` the bare trace of the moment family's zeroth member and
`𝖤 = EnergyBootstrap.enerFun` the coefficient-carrier energy. The proof is
`ennStreamNormA_bareTrace_le_tsum_fiber_sup` followed by `FieldTrace.tsum_fiber_sup_le` at
`q := ⌊P.m⌋₊`, `μ := λ(t)`, `p := P.s`, `r := P.sigma + 1`; `FieldTrace.ofReal_sqrt_toReal`
converts the right-hand side's `weightedCoeffSq ^ (1/2)` into `gevreyNormB`, which is where `hfin`
is spent.

`hvel`, `hreg` and `hL2` are `FieldTrace.tsum_fiber_sup_le`'s own hypotheses, verbatim; `hfin` is
the finiteness that makes the `ℝ≥0∞`-valued right-hand side agree with its real-valued
`gevreyNormB` spelling (without it the real side is the junk value `0` while the extended-real
side is `⊤`).

**The density order `r` is a parameter, at or below the energy order `σ + 1` (GATE P22-A).**
`eq:P09-Rfun`'s `𝖱` is the `𝖠`-weighted norm, i.e. `r = σ`, while `eq:P08-T`'s right-hand side is
the `𝖡`-weighted energy at `σ + 1`; the landed order-`σ+1` left-hand side is the instance
`r := P.sigma + 1`, and the order-`σ` form this packet needs is `r := P.sigma`, at the **same**
constant.

Interval and regime: every real `t` — **the constant's `t`-dependence is removed in
`streamNormA_bareTrace_le_enerFun_uniform`, not here**; every `d` and `P` with
`d < 2⌊P.m⌋₊`; every density order `r ≤ P.sigma + 1`; the truncated moment range
`multiIndexLeDeg d ⌊P.m⌋₊`; the weight `sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s` on the
energy side; the full lattice `ℤ^d`.

Faithfulness: exact. -/
theorem streamNormA_bareTrace_le_enerFun (P : LDParameters d) (hq : d < 2 * Nat.floor P.m)
    (t : ℝ) {r : ℝ} (hr : r ≤ P.sigma + 1)
    (a : (Fin d → ℕ) → MixedCoeffField d d) (hvel : IsVelocityMomentFamily a)
    (hreg : ∀ k : LatticeVec d, S3RegX (Nat.floor P.m) (fun ζ : X d =>
      ((sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k (xToEuclidean ζ) : ℝ) : ℂ)
        * a 0 k (xToEuclidean ζ)))
    (hL2 : ∀ k : LatticeVec d, ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
        (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k ξ * ‖a α k ξ‖) ^ 2) volume)
    (hfin : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
        (mixedCoeffUncurry (a α)) ≠ ⊤) :
    streamNormA r (lam P t) P.s t (Limit.bareTrace (a 0) t)
      ≤ Csup d (Nat.floor P.m) (lam P t) P.s (P.sigma + 1)
        * EnergyBootstrap.enerFun P (fun _τ α => mixedCoeffUncurry (a α)) t := by
  classical
  have hCsup : (0 : ℝ) ≤ Csup d (Nat.floor P.m) (lam P t) P.s (P.sigma + 1) :=
    (Csup_pos d (Nat.floor P.m) hq (lam P t) P.s (P.sigma + 1)).le
  have hE : (0 : ℝ) ≤ EnergyBootstrap.enerFun P (fun _τ α => mixedCoeffUncurry (a α)) t :=
    EnergyBootstrap.enerFun_nonneg P _ t
  -- the right-hand side of `lem:P11-sup`, rewritten as `ofReal (Csup · 𝖤)`
  have hrhs : ENNReal.ofReal (Csup d (Nat.floor P.m) (lam P t) P.s (P.sigma + 1))
        * ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
            weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
              (mixedCoeffUncurry (a α)) ^ ((1 : ℝ) / 2)
      = ENNReal.ofReal (Csup d (Nat.floor P.m) (lam P t) P.s (P.sigma + 1)
          * EnergyBootstrap.enerFun P (fun _τ α => mixedCoeffUncurry (a α)) t) := by
    rw [ENNReal.ofReal_mul hCsup, EnergyBootstrap.enerFun,
      ENNReal.ofReal_sum_of_nonneg fun α _ => gevreyNormB_nonneg P t (mixedCoeffUncurry (a α))]
    refine congrArg (fun z =>
      ENNReal.ofReal (Csup d (Nat.floor P.m) (lam P t) P.s (P.sigma + 1)) * z) ?_
    refine Finset.sum_congr rfl fun α hα => ?_
    rw [gevreyNormB_def, ofReal_sqrt_toReal _ (hfin α hα)]
  refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp ?_
  calc ENNReal.ofReal (streamNormA r (lam P t) P.s t (Limit.bareTrace (a 0) t))
      ≤ (∑' k : LatticeVec d, (⨆ η : EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k η * ‖a 0 k η‖)) ^ 2)
            ^ ((1 : ℝ) / 2) :=
        ennStreamNormA_bareTrace_le_tsum_fiber_sup hr a
    _ ≤ ENNReal.ofReal (Csup d (Nat.floor P.m) (lam P t) P.s (P.sigma + 1))
          * ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
              weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
                (mixedCoeffUncurry (a α)) ^ ((1 : ℝ) / 2) :=
        tsum_fiber_sup_le (Nat.floor P.m) hq (lam_pos P t).le (s_le_one P) a hvel hreg hL2
    _ = _ := hrhs

/-! ## A5 — the same bound with a `t`-uniform, `ε`-free constant: `GlobalData09.hTr` -/

/-- **`eq:P08-T` with a `t`-uniform, `ε`-free constant — the deliverable of P21 Part A.**

    ‖𝖠ρ(t)‖_{ℓ²_k} ≤ C_sup(d, ⌊m⌋₊, λ(0), s, σ+1) · 𝖤(t)   for every t ≥ 0,

i.e. `streamNormA_bareTrace_le_enerFun` with the Gevrey radius inside the constant frozen at
`λ(0)`. The only new ingredient is `FieldTrace.Csup_mono_mu` at `λ(t) ≤ λ(0)`, which is
`lam_le_lam_zero` — **the sole use of `0 ≤ t` in this file**, and a genuine one: `λ` grows without
bound below the origin, so the constant is not uniform on all of `ℝ`.

This is `GlobalData09.hTr` with `C_T := Csup d ⌊P.m⌋₊ (lam P 0) P.s (P.sigma + 1)`: a constant
built from the parameters alone, bound **outside** the `t` quantifier, and containing no
regularization parameter.

Interval and regime: `0 ≤ t`; every `d` and `P` with `d < 2⌊P.m⌋₊`; every density order
`r ≤ P.sigma + 1` (GATE P22-A: `Limit.traceR` reads this at `r := P.sigma`, the source's own `𝖠`
order, and the landed order-`σ+1` form is `r := P.sigma + 1`); the truncated moment range
`multiIndexLeDeg d ⌊P.m⌋₊`; the energy weight `sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s`;
the full lattice `ℤ^d`.

Faithfulness: exact. -/
theorem streamNormA_bareTrace_le_enerFun_uniform (P : LDParameters d)
    (hq : d < 2 * Nat.floor P.m) (t : ℝ) (ht : 0 ≤ t) {r : ℝ} (hr : r ≤ P.sigma + 1)
    (a : (Fin d → ℕ) → MixedCoeffField d d) (hvel : IsVelocityMomentFamily a)
    (hreg : ∀ k : LatticeVec d, S3RegX (Nat.floor P.m) (fun ζ : X d =>
      ((sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k (xToEuclidean ζ) : ℝ) : ℂ)
        * a 0 k (xToEuclidean ζ)))
    (hL2 : ∀ k : LatticeVec d, ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
        (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k ξ * ‖a α k ξ‖) ^ 2) volume)
    (hfin : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
        (mixedCoeffUncurry (a α)) ≠ ⊤) :
    streamNormA r (lam P t) P.s t (Limit.bareTrace (a 0) t)
      ≤ Csup d (Nat.floor P.m) (lam P 0) P.s (P.sigma + 1)
        * EnergyBootstrap.enerFun P (fun _τ α => mixedCoeffUncurry (a α)) t := by
  refine le_trans (streamNormA_bareTrace_le_enerFun P hq t hr a hvel hreg hL2 hfin) ?_
  have hmono : Csup d (Nat.floor P.m) (lam P t) P.s (P.sigma + 1)
      ≤ Csup d (Nat.floor P.m) (lam P 0) P.s (P.sigma + 1) :=
    Csup_mono_mu d (Nat.floor P.m) (lam_pos P t).le (lam_le_lam_zero P ht) P.s
      (by linarith [sigma_nonneg P])
  exact mul_le_mul_of_nonneg_right hmono (EnergyBootstrap.enerFun_nonneg P _ t)

/-! ## A5′ — the same norm on the **punctured** lattice `ℤ^d_*` -/

namespace Limit

/-- **The Gevrey-weighted density norm on the punctured lattice `ℤ^d_* = ℤ^d ∖ {0}`.**

    ‖𝖠ρ(t)‖_{ℓ²_{k≠0}} = (∑_{k ≠ 0} (W_{r,μ,p}(k, t·k)·‖ρ(k)‖)²)^{1/2} .

This is `Background.streamNormA` re-indexed by `{k : LatticeVec d // k ≠ 0}`, which is the index
set `LandauDamping.Rho_eps` and `LandauDamping.rhoIntegrand` use (`LBL-P07-F4`, decided in the
Lean at P14; `DEC-P21-zero-mode` records that P21's `Limit.traceR` was built full-lattice instead
and owed the punctured restatement to P22). `Limit.traceRof` is this norm at `r := P.sigma`.

Regime: every `(r, μ, p, t)` and every mode family `ρ`; a definition, junk `0` on a non-summable
family exactly as `streamNormA` is. -/
noncomputable def punctStreamNormA (r mu p t : ℝ) (ρ : LatticeVec d → ℂ) : ℝ :=
  Real.sqrt (∑' k : {k : LatticeVec d // k ≠ 0},
    (sobolevGevreyWeight r mu p k.1 (t • latticeToEuclidean k.1) * ‖ρ k.1‖) ^ 2)

/-- `0 ≤ ‖𝖠ρ(t)‖_{ℓ²_{k≠0}}`: a square root. -/
theorem punctStreamNormA_nonneg (r mu p t : ℝ) (ρ : LatticeVec d → ℂ) :
    0 ≤ punctStreamNormA r mu p t ρ := Real.sqrt_nonneg _

/-- **The punctured density norm is dominated by the full one — unconditionally.**

The junk value is what makes this need an argument rather than `Summable.tsum_subtype_le` alone:
`streamNormA` is `0` on a non-summable family, so on the divergent branch the inequality would
read `punctured ≤ 0`. It still holds, because **deleting the single mode `k = 0` cannot restore
summability** (`Set.Finite.summable_compl_iff` at `s = {0}`), so both sides are `0` there.

Regime: every `(r, μ, p, t)`, every `ρ`; no hypotheses. Faithfulness: exact. -/
theorem punctStreamNormA_le_streamNormA (r mu p t : ℝ) (ρ : LatticeVec d → ℂ) :
    punctStreamNormA r mu p t ρ ≤ streamNormA r mu p t ρ := by
  classical
  have hfnn : ∀ k : LatticeVec d,
      (0 : ℝ) ≤ (sobolevGevreyWeight r mu p k (t • latticeToEuclidean k) * ‖ρ k‖) ^ 2 :=
    fun k => sq_nonneg _
  by_cases hsum : Summable fun k : LatticeVec d =>
      (sobolevGevreyWeight r mu p k (t • latticeToEuclidean k) * ‖ρ k‖) ^ 2
  · exact Real.sqrt_le_sqrt
      (Summable.tsum_subtype_le _ {k : LatticeVec d | k ≠ 0} hfnn hsum)
  · have hns : ¬ Summable fun k : {k : LatticeVec d // k ≠ 0} =>
        (sobolevGevreyWeight r mu p k.1 (t • latticeToEuclidean k.1) * ‖ρ k.1‖) ^ 2 := by
      intro h
      exact hsum ((Set.Finite.summable_compl_iff (s := ({0} : Set (LatticeVec d)))
        (Set.finite_singleton _)).mp h)
    rw [punctStreamNormA, streamNormA, tsum_eq_zero_of_not_summable hns,
      tsum_eq_zero_of_not_summable hsum]

end Limit

end

end LandauDamping
