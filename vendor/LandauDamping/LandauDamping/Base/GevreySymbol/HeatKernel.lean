import Mathlib

/-!
# `def:P11-H` — the normalized velocity heat kernel `Θ_ε` (P11 item 5)

    Θ_ε(w) = (4πε²)^{-n/2} · e^{-‖w‖²/(4ε²)}   on `EuclideanSpace ℝ (Fin n)`,

the **unit-mass** Gaussian that every P11 statement smears against, together with the two
scalar facts every later item spends: `∫ Θ_ε = 1` and `‖Θ_ε‖_{L²} = (8πε²)^{-n/4}`.

## Why a second Gaussian, when `FieldTrace.thetaepsFourier` already exists

`FieldTrace.thetaepsFourier ε η = (π/ε²)^{n/2} e^{-‖η‖²/(4ε²)}`
(`LandauDamping/Base/FieldTrace/Defs.lean`) is the honest forward transform of `ϑ_ε` under the
D1 convention `∫ e^{-iv·η}(·) dv`, and it is **not** a probability density:

    ∫ ϑ̂_ε = (2π)^n,        so    ϑ̂_ε = (2π)^n · Θ_ε.

`_formalization/deferrals.yaml#MATH-P10-Jeps-2pi` records exactly this and warns that the factor
is inert for an upper bound but **not** for an identity. P11 states identities
(`prop:P11-volterra-flat`) and uses `∫Θ_ε = 1` in four items, so the normalization is fixed once,
here, on that entry's branch (a) — rather than carrying a `(2π)^{-d}` through every P11 constant,
which was branch (b) and is withdrawn. **`thetaepsFourier` stays**: it is the transform, and the
whole derivative/`L¹` API of `FiberSobolev/GaussianKernelBounds.lean` is stated at it.

`thetaepsHeat_eq_bare_transform_smul` is the conversion arithmetic, written out rather than
stated against `thetaepsFourier`. That is deliberate and structural: the P11 repair makes
`Base/FieldTrace/Defs.lean` *import this file* (the repaired `Jeps` convolves against `Θ_ε`), so
this file must not import `Defs.lean`. The named bridge
`thetaepsHeat = (2π)^{-n} · thetaepsFourier` is then `thetaepsFourier_def` composed with the
lemma below, and belongs in `Defs.lean` beside `thetaepsFourier`.

## Route

Every value here is Mathlib's finite-dimensional Gaussian
`GaussianFourier.integral_rexp_neg_mul_sq_norm`, at `Module.finrank ℝ (EuclideanSpace ℝ (Fin n))
= n`. Nothing is integrated by hand and no integrability side condition is needed: both statements
are *values* of Bochner integrals, and the constant is pulled out by `integral_const_mul`, which
is unconditional.

The `rpow` bookkeeping is routed through `rpow_mul_rpow_eq_rpow_of_log`: all four bases
(`4πε²`, `2πε²`, `8πε²`, `π/ε²`) are strictly positive, so each identity between products of
real powers is a *linear* identity in `log 2`, `log π`, `log ε`, which `ring`/`linarith` close.
Doing it any other way means fighting `Real.rpow_natCast` on exponents that are not natural.

## Promotion status

`PROM-P11-symbol`. Namespace `FieldTrace`, matching the kernel it sits beside; no
Landau-damping parameter enters, so the eventual move is textual.
-/

open MeasureTheory

namespace FieldTrace

/-! ## The `rpow` bookkeeping device -/

/-- `A^a · B^b = C^c` whenever the corresponding identity holds between the logarithms and all
three bases are positive. Both sides are `exp` of a linear form in the logs, so the hypothesis is
always closable by `ring`/`linarith` after `Real.log_mul`/`Real.log_div`/`Real.log_pow`.

This is a *device*, not mathematics: it exists because the exponents below (`-n/2`, `n/2`,
`-n/4`) are real, so `Real.rpow_natCast` does not apply and the `Real.rpow` simp set repeatedly
fails to fire on them. -/
theorem rpow_mul_rpow_eq_rpow_of_log {A B C a b c : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hC : 0 < C) (h : Real.log A * a + Real.log B * b = Real.log C * c) :
    A ^ a * B ^ b = C ^ c := by
  rw [Real.rpow_def_of_pos hA, Real.rpow_def_of_pos hB, Real.rpow_def_of_pos hC,
    ← Real.exp_add, h]

/-- `A^a = C^c` under the same discipline. -/
theorem rpow_eq_rpow_of_log {A C a c : ℝ} (hA : 0 < A) (hC : 0 < C)
    (h : Real.log A * a = Real.log C * c) : A ^ a = C ^ c := by
  rw [Real.rpow_def_of_pos hA, Real.rpow_def_of_pos hC, h]

/-- The three logarithms every constant here decomposes into. Stated as a conjunction so that
each proof can `obtain` all of them in one line. -/
theorem log_gauss_bases {ε : ℝ} (hε : 0 < ε) :
    Real.log (4 * Real.pi * ε ^ 2)
        = 2 * Real.log 2 + Real.log Real.pi + 2 * Real.log ε
      ∧ Real.log (2 * Real.pi * ε ^ 2)
        = Real.log 2 + Real.log Real.pi + 2 * Real.log ε
      ∧ Real.log (8 * Real.pi * ε ^ 2)
        = 3 * Real.log 2 + Real.log Real.pi + 2 * Real.log ε
      ∧ Real.log (Real.pi / ε ^ 2) = Real.log Real.pi - 2 * Real.log ε
      ∧ Real.log (2 * Real.pi) = Real.log 2 + Real.log Real.pi := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hεsq : (0 : ℝ) < ε ^ 2 := by positivity
  have hlogsq : Real.log (ε ^ 2) = 2 * Real.log ε := by
    rw [Real.log_pow]; push_cast; ring
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  have hlog8 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; push_cast; ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (ne_of_gt hpi), hlog4, hlogsq]
  · rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (ne_of_gt hpi), hlogsq]
  · rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (ne_of_gt hpi), hlog8, hlogsq]
  · rw [Real.log_div (ne_of_gt hpi) (ne_of_gt hεsq), hlogsq]
  · rw [Real.log_mul (by norm_num) (ne_of_gt hpi)]

/-! ## The kernel -/

/-- **`def:P11-H` — the normalized velocity heat kernel `Θ_ε`**, the `Θ_ε` of `eq:P11-Jsymbol`:

`Θ_ε(w) = (4πε²)^{-n/2} e^{-‖w‖²/(4ε²)}`.

Unit mass for every `ε > 0` (`integral_thetaepsHeat`), even in `w` (`thetaepsHeat_neg`), equal to
`(2π)^{-n}·ϑ̂_ε` (`thetaepsHeat_eq_bare_transform_smul`), with `L²` norm `(8πε²)^{-n/4}`
(`sqrt_integral_thetaepsHeat_sq`).

Regime: the *definition* is unconditional; every fact below needs `0 < ε`, at which point the
`rpow` base `4πε²` is positive and the exponent's denominator `4ε²` is nonzero. -/
noncomputable def thetaepsHeat {n : ℕ} (ε : ℝ) (w : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (4 * Real.pi * ε ^ 2) ^ (-(n : ℝ) / 2) * Real.exp (-(‖w‖ ^ 2) / (4 * ε ^ 2))

theorem thetaepsHeat_def {n : ℕ} (ε : ℝ) (w : EuclideanSpace ℝ (Fin n)) :
    thetaepsHeat ε w
      = (4 * Real.pi * ε ^ 2) ^ (-(n : ℝ) / 2) * Real.exp (-(‖w‖ ^ 2) / (4 * ε ^ 2)) :=
  rfl

/-- `0 < Θ_ε(w)` for `ε > 0`. -/
theorem thetaepsHeat_pos {n : ℕ} {ε : ℝ} (hε : 0 < ε) (w : EuclideanSpace ℝ (Fin n)) :
    0 < thetaepsHeat ε w :=
  mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)

theorem thetaepsHeat_nonneg {n : ℕ} {ε : ℝ} (hε : 0 < ε) (w : EuclideanSpace ℝ (Fin n)) :
    0 ≤ thetaepsHeat ε w :=
  (thetaepsHeat_pos hε w).le

/-- `Θ_ε` is even, depending on `w` only through `‖w‖`. This is what keeps the repaired
regularizer conjugation-symmetric (`lem:P11-repair-inert`). -/
theorem thetaepsHeat_neg {n : ℕ} (ε : ℝ) (w : EuclideanSpace ℝ (Fin n)) :
    thetaepsHeat ε (-w) = thetaepsHeat ε w := by
  rw [thetaepsHeat, thetaepsHeat, norm_neg]

/-- **The `(2π)^n` arithmetic of `MATH-P10-Jeps-2pi`, spelled out.** For `ε > 0`,

`Θ_ε(w) = (2π)^{-n} · ((π/ε²)^{n/2} e^{-‖w‖²/(4ε²)})`,

and the right-hand bracket is literally `FieldTrace.thetaepsFourier ε w` by
`thetaepsFourier_def` (`Base/FieldTrace/Defs.lean`). Hence `Θ_ε = (2π)^{-n}·ϑ̂_ε`, and in
particular `∫ϑ̂_ε = (2π)^n`, which is the entry's own measurement.

Stated with the transform written out rather than named, so that this file stays importable *by*
`Defs.lean` — see the module docstring.

The whole content is `(4πε²)^{-n/2} = (2π)^{-n}(π/ε²)^{n/2}`, i.e. `4πε²·(π/ε²) = (2π)²`. -/
theorem thetaepsHeat_eq_bare_transform_smul {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    (w : EuclideanSpace ℝ (Fin n)) :
    thetaepsHeat ε w
      = (2 * Real.pi) ^ (-(n : ℝ))
          * ((Real.pi / ε ^ 2) ^ ((n : ℝ) / 2) * Real.exp (-(‖w‖ ^ 2) / (4 * ε ^ 2))) := by
  obtain ⟨h4, -, -, hdiv, h2pi⟩ := log_gauss_bases hε
  have hconst : (2 * Real.pi) ^ (-(n : ℝ)) * (Real.pi / ε ^ 2) ^ ((n : ℝ) / 2)
      = (4 * Real.pi * ε ^ 2) ^ (-(n : ℝ) / 2) := by
    refine rpow_mul_rpow_eq_rpow_of_log (by positivity) (by positivity) (by positivity) ?_
    rw [h2pi, hdiv, h4]
    ring
  rw [thetaepsHeat, ← hconst]
  ring

/-! ## The two scalar facts -/

/-- **`∫ Θ_ε = 1`** for every `ε > 0` — the normalization that makes `Θ_ε` a probability
density, used by `lem:P11-heat`, `lem:P11-Jsup`, `lem:P11-field-bound-flat` and
`lem:P11-Kflat-diff`.

Mathlib's finite-dimensional Gaussian value at rate `b = 1/(4ε²)` gives
`∫ e^{-‖w‖²/(4ε²)} = (π/b)^{n/2} = (4πε²)^{n/2}`, which cancels the prefactor exactly. -/
theorem integral_thetaepsHeat {n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ∫ w : EuclideanSpace ℝ (Fin n), thetaepsHeat ε w = 1 := by
  have hb : (0 : ℝ) < 1 / (4 * ε ^ 2) := by positivity
  have hbase : (0 : ℝ) < 4 * Real.pi * ε ^ 2 := by positivity
  have hval : ∫ w : EuclideanSpace ℝ (Fin n), Real.exp (-(1 / (4 * ε ^ 2)) * ‖w‖ ^ 2)
      = (4 * Real.pi * ε ^ 2) ^ ((n : ℝ) / 2) := by
    rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb, finrank_euclideanSpace_fin]
    congr 1
    field_simp
  have hint : ∫ w : EuclideanSpace ℝ (Fin n), thetaepsHeat ε w
      = (4 * Real.pi * ε ^ 2) ^ (-(n : ℝ) / 2)
          * ∫ w : EuclideanSpace ℝ (Fin n), Real.exp (-(1 / (4 * ε ^ 2)) * ‖w‖ ^ 2) := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    rw [thetaepsHeat]
    congr 2
    field_simp
  rw [hint, hval, ← Real.rpow_add hbase, show (-(n : ℝ) / 2 + (n : ℝ) / 2) = 0 by ring,
    Real.rpow_zero]

/-- **`Θ_ε` is integrable** for every `ε > 0`.

This is a *consequence* of the normalization rather than a separate Gaussian computation: Bochner
integration assigns the value `0` to a non-integrable function (`MeasureTheory.integral_undef`), and
`integral_thetaepsHeat` says the integral is `1`. So `Θ_ε` cannot fail to be integrable.

Recorded as its own lemma because the composite forms the repository already had —
`integrable_thetaepsHeat_mul_fiber` (a Hölder `L²·L² ⊆ L¹` statement about a *coefficient* fibre)
and `integrable_thetaepsHeat_mul_gevrey` — are about products, and a consumer that only needs the
kernel itself (for instance to dominate a bounded fibre, as `Limit.InitialClass.hintin` does) had
nothing to cite. -/
theorem integrable_thetaepsHeat {n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    Integrable (thetaepsHeat ε : EuclideanSpace ℝ (Fin n) → ℝ) := by
  by_contra hcon
  have h : (1 : ℝ) = 0 := by
    rw [← integral_thetaepsHeat (n := n) hε]
    exact integral_undef hcon
  exact one_ne_zero h

/-- **`‖Θ_ε‖_{L²(ℝ^n)} = (8πε²)^{-n/4}`** — the Cauchy–Schwarz factor of
`lem:P11-field-bound-flat` (`eq:P11-field-flat`), which is what replaces the retired
`S3Reg`-and-Sobolev route from the fiber to the density trace.

`∫ Θ_ε² = (4πε²)^{-n}(2πε²)^{n/2} = ((8πε²)^{-n/4})²`; the middle identity is
`2·(-n/2) + (1/2)·(n) = ...` read as a linear identity in `log 2, log π, log ε`, i.e.
`4^{-1}·2^{1/2} = 8^{-1/2}` raised to the `n/2`. Sympy-verified at `n = 1`
(`sec:P11-machine`(5), `‖Θ_ε‖_{L²(ℝ)} = (8πε²)^{-1/4}`). -/
theorem sqrt_integral_thetaepsHeat_sq {n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    Real.sqrt (∫ w : EuclideanSpace ℝ (Fin n), thetaepsHeat ε w ^ 2)
      = (8 * Real.pi * ε ^ 2) ^ (-(n : ℝ) / 4) := by
  obtain ⟨h4, h2, h8, -, -⟩ := log_gauss_bases hε
  have hb : (0 : ℝ) < 1 / (2 * ε ^ 2) := by positivity
  have hp4 : (0 : ℝ) < 4 * Real.pi * ε ^ 2 := by positivity
  have hp2 : (0 : ℝ) < 2 * Real.pi * ε ^ 2 := by positivity
  have hp8 : (0 : ℝ) < 8 * Real.pi * ε ^ 2 := by positivity
  have hval : ∫ w : EuclideanSpace ℝ (Fin n), Real.exp (-(1 / (2 * ε ^ 2)) * ‖w‖ ^ 2)
      = (2 * Real.pi * ε ^ 2) ^ ((n : ℝ) / 2) := by
    rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb, finrank_euclideanSpace_fin]
    congr 1
    field_simp
  have hsq : ∫ w : EuclideanSpace ℝ (Fin n), thetaepsHeat ε w ^ 2
      = (4 * Real.pi * ε ^ 2) ^ (-(n : ℝ))
          * ∫ w : EuclideanSpace ℝ (Fin n), Real.exp (-(1 / (2 * ε ^ 2)) * ‖w‖ ^ 2) := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    simp only [thetaepsHeat_def]
    rw [mul_pow, ← Real.exp_nat_mul,
      ← Real.rpow_natCast ((4 * Real.pi * ε ^ 2) ^ (-(n : ℝ) / 2)) 2, ← Real.rpow_mul hp4.le]
    congr 2
    · push_cast; ring
    · field_simp; ring
  have hconst : (4 * Real.pi * ε ^ 2) ^ (-(n : ℝ)) * (2 * Real.pi * ε ^ 2) ^ ((n : ℝ) / 2)
      = (8 * Real.pi * ε ^ 2) ^ (-(n : ℝ) / 2) := by
    refine rpow_mul_rpow_eq_rpow_of_log hp4 hp2 hp8 ?_
    rw [h4, h2, h8]
    ring
  have hhalf : (8 * Real.pi * ε ^ 2) ^ (-(n : ℝ) / 2)
      = ((8 * Real.pi * ε ^ 2) ^ (-(n : ℝ) / 4)) ^ 2 := by
    rw [← Real.rpow_natCast ((8 * Real.pi * ε ^ 2) ^ (-(n : ℝ) / 4)) 2, ← Real.rpow_mul hp8.le]
    refine rpow_eq_rpow_of_log hp8 hp8 ?_
    push_cast
    ring
  rw [hsq, hval, hconst, hhalf, Real.sqrt_sq (Real.rpow_nonneg hp8.le _)]

end FieldTrace
