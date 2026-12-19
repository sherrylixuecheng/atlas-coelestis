import Mathlib
import LandauDamping.Base.FieldTrace.FieldBound.LatticeSummability
import LandauDamping.Base.FieldTrace.FieldBound.ModeDerivatives
import LandauDamping.Base.FieldTrace.FiberSobolev.DensityTraceBound

/-!
# The per-mode field-coefficient bound and its summable majorants -- P00A `M010.c`/`M010.d`

Where the three inputs of the field bound meet. `M010.c` multiplies them into a single per-mode
inequality, and `M010.d` records that the resulting `k`-majorant stays summable after any number of
derivatives -- which is the hypothesis Mathlib's termwise-differentiation API needs in slice 8.

## `M010.c`: three inputs, one product

The field coefficient is `Ê_ε[h](t,k)ⱼ = -i kⱼ Ŵ(k) ρ̂_ε[h](t,k)` (`D8`, `fieldCoeff`), so its
modulus is a product of three factors, each bounded separately:

| factor | bound | source |
|---|---|---|
| `|kⱼ|` | `≤ |k|` | `abs_intCast_le_latticeNorm` |
| `‖Ŵ(k)‖` | `≤ C_W |k|^{-(1+γ_W)}` | **`eq:P00A-W-assumption`**, the hypothesis `hW` |
| `‖ρ̂_ε[h](t,k)‖` | `≤ C_{L3}(1+|k|)^{-q}e^{-cε²|k|²}‖h‖` | **`L3`**, slice 6c |

The only algebra is the weight collapse `|k| · |k|^{-(1+γ_W)} = |k|^{-γ_W}`, valid off the origin
where `|k| ≥ 1`, which is also the only place `k ≠ 0` is used. The `k`-dependent remainder is
named `coeffMajorant` -- the packet's `Φ` -- and the `k`-independent prefactor is
`Cdim d · C_W · C_{L3}`.

**`eq:P00A-W-assumption` stays a hypothesis.** The packet states the kernel-decay assumption as an
assumption; nothing in this repo constructs a `Ŵ` satisfying it, and inventing one would be the
wrong kind of faithfulness. `hW` is `Q-LA-4`, kept literal.

## `M010.d`: the majorant survives differentiation

Differentiating the field series `m` times multiplies the `k`-th term by at most `|k|^m` (the
coordinate bound) or `(√d|k|)^m` (the Fréchet bound), so slice 8 needs

    ∑_k coeffMajorant(k) · |k|^m  <  ∞      for every `m`,

which is `summable_coeffMajorant_mul_pow`. It is `L4` applied with `a = 0` and `b = m - γ_W`: the
Gaussian does not care how large `m` is, and the `(1+|k|)^{-q} ≤ 1` factor is simply dropped into
the comparison. The two named majorants `fieldFrechetMajorant`/`fieldCoordMajorant` are that fact
times `k`-independent constants.

**Note which way the `k = 0` term goes.** `L4` is stated on the *punctured* lattice, because
`|k|^{-γ_W}` is singular at the origin for `γ_W > 0`; the majorants here are summable over the
*full* lattice, because a single point is a finite set (`Set.Finite.summable_compl_iff`). Both
statements are correct and the source proves them in this order; the `k = 0` value of
`coeffMajorant` is junk (`0^{-γ_W} = 0` in Mathlib's `rpow`) and harmless.

## Migration notes

* **`|k| = latticeNorm k`** throughout, in place of `Real.sqrt (latticeFreqSq k)`; and the Gaussian
  factor is spelled `-(c * ε ^ 2) * latticeNorm k ^ 2`, matching `densityTrace_bound` and `L4`.
  **This removes the source's `hExp`/`hrsq` shape conversions from every proof in the file** -- the
  source paid a `have` in `summable_coeffMajorant_mul_pow` purely to move between `-(cε²r²)` and
  `-(cε²)·lfsq`.
* **`coeffFieldMode_bound` carries the `M008.a` data bundle** (fibre measurability and
  `MixedCoeffL2`) because slice 6c's `densityTrace_bound` does; the packet writes only `h ∈ L²`.
* `hε`/`hq`/`T` are consumed only through `densityTrace_bound`, exactly as in the source.

## Provenance

`PDE/HarmonicAnalysis/FieldTrace/FieldBound.lean` lines 474-724 (`M010.c`, `M010.d`) at TestProject
tag `phase4-reference` (`d806e17`). Statements verbatim modulo the `latticeNorm` re-typing and the
exponent spelling.
-/

open MeasureTheory
open CylinderFourier
open PeriodicBox
open Geometry
open CoordSobolev
open PeriodicSynthesis
open scoped BigOperators ENNReal NNReal

namespace FieldTrace

noncomputable section

/-! ## `M010.c` -- the per-mode coefficient bound -/

/-- The `k`-dependent poly-Gaussian majorant `Φ` of the field Fourier coefficient:

    Φ(k) = |k|^{-γ_W} · (1+|k|)^{-q} · e^{-cε²|k|²}.

Times the constants `Cdim d · C_W · C_{L3}` and `‖h‖_{L²}` it dominates `‖Ê_ε[h](t,k)ⱼ‖`. -/
noncomputable def coeffMajorant {d : ℕ} (ε c γW : ℝ) (q : ℕ) (k : LatticeVec d) : ℝ :=
  latticeNorm k ^ (-γW) * (1 + latticeNorm k) ^ (-(q : ℝ))
    * Real.exp (-(c * ε ^ 2) * latticeNorm k ^ 2)

theorem coeffMajorant_def {d : ℕ} (ε c γW : ℝ) (q : ℕ) (k : LatticeVec d) :
    coeffMajorant ε c γW q k
      = latticeNorm k ^ (-γW) * (1 + latticeNorm k) ^ (-(q : ℝ))
          * Real.exp (-(c * ε ^ 2) * latticeNorm k ^ 2) :=
  rfl

theorem coeffMajorant_nonneg {d : ℕ} (ε c γW : ℝ) (q : ℕ) (k : LatticeVec d) :
    0 ≤ coeffMajorant ε c γW q k := by
  have h0 : (0 : ℝ) ≤ latticeNorm k := latticeNorm_nonneg k
  exact mul_nonneg (mul_nonneg (Real.rpow_nonneg h0 _) (Real.rpow_nonneg (by linarith) _))
    (Real.exp_pos _).le

/-- **`M010.c`.** The per-mode field-coefficient bound. Given the kernel decay `hW`
(**`eq:P00A-W-assumption`**, `C_W > 0`) and the `L3` density-trace bound `hρ` at a mode `k ≠ 0`,
every component satisfies

    ‖Ê_ε[h](t,k)ⱼ‖ ≤ Cdim d · C_W · C_{L3} · Φ(k) · ‖h‖_{L²}.

Pure per-mode algebra: modulus of the product, `|kⱼ| ≤ |k|`, the weight collapse
`|k| · |k|^{-(1+γ_W)} = |k|^{-γ_W}`, and `1 ≤ Cdim d` -- the last because `k ≠ 0` forces `d ≥ 1`,
which is the only reason the dimension constant may be inserted for free. -/
theorem coeffFieldMode_le {d : ℕ} {ε c γW C_W C_L3 : ℝ} {W : LatticeVec d → ℂ}
    {a : MixedCoeffField d d} {t : ℝ} (q : ℕ) (hC_W : 0 < C_W)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + γW)))
    {k : LatticeVec d} (hk : k ≠ 0) (hC_L3 : 0 ≤ C_L3)
    (hρ : ‖densityTrace ε a t k‖
        ≤ C_L3 * (1 + latticeNorm k) ^ (-(q : ℝ))
            * Real.exp (-(c * ε ^ 2) * latticeNorm k ^ 2) * mixedL2Norm a)
    (j : Fin d) :
    ‖fieldCoeff ε W a t k j‖
      ≤ Cdim d * C_W * C_L3 * coeffMajorant ε c γW q k * mixedL2Norm a := by
  -- `k ≠ 0` forces a positive dimension, hence `1 ≤ Cdim d = √d`.
  have hd : 1 ≤ d := by
    rw [Nat.one_le_iff_ne_zero]
    rintro rfl
    exact hk (funext fun i => i.elim0)
  have hCdim1 : (1 : ℝ) ≤ Cdim d := by
    rw [Cdim, ← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hd)
  -- Modulus of the product `-i kⱼ Ŵ(k) ρ̂_ε`.
  have hnorm : ‖fieldCoeff ε W a t k j‖ = |(k j : ℝ)| * ‖W k‖ * ‖densityTrace ε a t k‖ := by
    rw [fieldCoeff_apply, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I,
      one_mul, Complex.norm_intCast]
  -- Weight collapse `|k| · |k|^{-(1+γ_W)} = |k|^{-γ_W}`, off the origin.
  have hr0 : 0 < latticeNorm k := lt_of_lt_of_le one_pos (one_le_latticeNorm hk)
  have hrpow : latticeNorm k * latticeNorm k ^ (-(1 + γW)) = latticeNorm k ^ (-γW) := by
    nth_rewrite 1 [← Real.rpow_one (latticeNorm k)]
    rw [← Real.rpow_add hr0, show (1 : ℝ) + -(1 + γW) = -γW from by ring]
  have h1 : |(k j : ℝ)| ≤ latticeNorm k := abs_intCast_le_latticeNorm k j
  have hb2 : (0 : ℝ) ≤ C_W * latticeNorm k ^ (-(1 + γW)) :=
    mul_nonneg hC_W.le (Real.rpow_nonneg hr0.le _)
  have step : |(k j : ℝ)| * ‖W k‖ * ‖densityTrace ε a t k‖
      ≤ latticeNorm k * (C_W * latticeNorm k ^ (-(1 + γW)))
          * (C_L3 * (1 + latticeNorm k) ^ (-(q : ℝ))
              * Real.exp (-(c * ε ^ 2) * latticeNorm k ^ 2) * mixedL2Norm a) :=
    mul_le_mul (mul_le_mul h1 (hW k hk) (norm_nonneg _) hr0.le) hρ
      (norm_nonneg _) (mul_nonneg hr0.le hb2)
  have hX : (0 : ℝ) ≤ C_W * C_L3 * coeffMajorant ε c γW q k * mixedL2Norm a :=
    mul_nonneg (mul_nonneg (mul_nonneg hC_W.le hC_L3) (coeffMajorant_nonneg ε c γW q k))
      (mixedL2Norm_nonneg a)
  rw [hnorm]
  calc |(k j : ℝ)| * ‖W k‖ * ‖densityTrace ε a t k‖
      ≤ latticeNorm k * (C_W * latticeNorm k ^ (-(1 + γW)))
          * (C_L3 * (1 + latticeNorm k) ^ (-(q : ℝ))
              * Real.exp (-(c * ε ^ 2) * latticeNorm k ^ 2) * mixedL2Norm a) := step
    _ = C_W * C_L3 * coeffMajorant ε c γW q k * mixedL2Norm a := by
        rw [coeffMajorant_def, ← hrpow]; ring
    _ ≤ Cdim d * (C_W * C_L3 * coeffMajorant ε c γW q k * mixedL2Norm a) :=
        le_mul_of_one_le_left hX hCdim1
    _ = Cdim d * C_W * C_L3 * coeffMajorant ε c γW q k * mixedL2Norm a := by ring

/-- **`M010.c`, with the `L3` constants threaded.** Obtaining `densityTrace_bound` once supplies the
constant `C_{L3} > 0` and the Gaussian rate `c > 0`, uniformly in the data, the time and the mode --
the `∃ C, ∀ …` shape the constants-uniform-by-type rule demands. The prefactor
`Cdim d · C_W · C_{L3}` is the `k`-independent constant slice 8 carries to the end. -/
theorem coeffFieldMode_bound {d : ℕ} {ε : ℝ} (W : LatticeVec d → ℂ) {C_W γW : ℝ}
    (q : ℕ) (hε : 0 < ε) (hq : d < 2 * q) (T : ℝ) (hC_W : 0 < C_W)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + γW))) :
    ∃ C_L3 > 0, ∃ c > 0, ∀ (a : MixedCoeffField d d)
      (_hmeas : ∀ k : LatticeVec d, AEStronglyMeasurable (a k) volume)
      (_ha : MixedCoeffL2 a) (t : ℝ) (_ht : t ∈ Set.Icc (0 : ℝ) T)
      (k : LatticeVec d) (_hk : k ≠ 0) (j : Fin d),
      ‖fieldCoeff ε W a t k j‖
        ≤ Cdim d * C_W * C_L3 * coeffMajorant ε c γW q k * mixedL2Norm a := by
  obtain ⟨C_L3, hC_L3, c, hc, hbound⟩ := densityTrace_bound q hε hq T
  exact ⟨C_L3, hC_L3, c, hc, fun a hmeas ha t ht k hk j =>
    coeffFieldMode_le q hC_W hW hk hC_L3.le (hbound a hmeas ha t ht k) j⟩

/-! ## `M010.d` -- summable majorants for every derivative order -/

/-- **`M010.d`, the core.** `∑_k Φ(k)·|k|^m < ∞` over the **full** lattice, for every `m`.

Punctured-lattice summability is `L4` at `a = 0`, `b = m - γ_W`, with the `(1+|k|)^{-q} ≤ 1` factor
folded into the comparison; the `k = 0` term is then restored through
`Set.Finite.summable_compl_iff`. -/
theorem summable_coeffMajorant_mul_pow {d : ℕ} {ε c γW : ℝ} (q : ℕ)
    (hε : 0 < ε) (hc : 0 < c) (m : ℕ) :
    Summable (fun k : LatticeVec d => coeffMajorant ε c γW q k * latticeNorm k ^ m) := by
  have hpunc : Summable (fun k : {k : LatticeVec d // k ≠ 0} =>
      coeffMajorant ε c γW q k.1 * latticeNorm k.1 ^ m) := by
    refine Summable.of_nonneg_of_le ?_ ?_
      (poly_gaussian_lattice_summable (le_refl (0 : ℝ)) ((m : ℝ) - γW) hε hc)
    · intro k
      exact mul_nonneg (coeffMajorant_nonneg ε c γW q k.1)
        (pow_nonneg (latticeNorm_nonneg k.1) m)
    · intro k
      have hr1 : (1 : ℝ) ≤ latticeNorm k.1 := one_le_latticeNorm k.2
      have hr0 : (0 : ℝ) < latticeNorm k.1 := lt_of_lt_of_le one_pos hr1
      -- both sides written with the polynomial factor last
      have hgk : coeffMajorant ε c γW q k.1 * latticeNorm k.1 ^ m
          = (latticeNorm k.1 ^ (-γW) * latticeNorm k.1 ^ m
              * Real.exp (-(c * ε ^ 2) * latticeNorm k.1 ^ 2))
              * (1 + latticeNorm k.1) ^ (-(q : ℝ)) := by
        rw [coeffMajorant_def]; ring
      have hfk : (1 + latticeNorm k.1) ^ (0 : ℝ) * latticeNorm k.1 ^ ((m : ℝ) - γW)
              * Real.exp (-(c * ε ^ 2) * latticeNorm k.1 ^ 2)
          = latticeNorm k.1 ^ (-γW) * latticeNorm k.1 ^ m
              * Real.exp (-(c * ε ^ 2) * latticeNorm k.1 ^ 2) := by
        rw [Real.rpow_zero, one_mul, show (m : ℝ) - γW = -γW + (m : ℝ) from by ring,
          Real.rpow_add hr0, Real.rpow_natCast]
      rw [hgk, hfk]
      calc (latticeNorm k.1 ^ (-γW) * latticeNorm k.1 ^ m
              * Real.exp (-(c * ε ^ 2) * latticeNorm k.1 ^ 2))
              * (1 + latticeNorm k.1) ^ (-(q : ℝ))
          ≤ (latticeNorm k.1 ^ (-γW) * latticeNorm k.1 ^ m
              * Real.exp (-(c * ε ^ 2) * latticeNorm k.1 ^ 2)) * 1 := by
            gcongr
            exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith)
              (neg_nonpos.mpr (Nat.cast_nonneg q))
        _ = latticeNorm k.1 ^ (-γW) * latticeNorm k.1 ^ m
              * Real.exp (-(c * ε ^ 2) * latticeNorm k.1 ^ 2) := mul_one _
  -- restore the single `k = 0` term
  rw [← (Set.finite_singleton (0 : LatticeVec d)).summable_compl_iff]
  exact hpunc

/-- **`M010.d`.** The Fréchet term majorant `v m k = Φ(k)·‖h‖·(2π)^{-d/2}·(√d|k|)^m`, dominating
`‖∂^m(Ê(k)e_k)‖` up to the `k`-independent constant. Feeds `contDiff_tsum` in slice 8. -/
noncomputable def fieldFrechetMajorant {d : ℕ} (ε c γW : ℝ) (q : ℕ)
    (a : MixedCoeffField d d) (m : ℕ) (k : LatticeVec d) : ℝ :=
  coeffMajorant ε c γW q k * mixedL2Norm a * fourierModeNormalization d
    * (Cdim d * latticeNorm k) ^ m

/-- **`M010.d`.** The coordinate term majorant `vCoord m k = Φ(k)·‖h‖·(2π)^{-d/2}·|k|^m`, with no
dimension factor; feeds the coordinate `fderiv_tsum_apply` in slice 8. -/
noncomputable def fieldCoordMajorant {d : ℕ} (ε c γW : ℝ) (q : ℕ)
    (a : MixedCoeffField d d) (m : ℕ) (k : LatticeVec d) : ℝ :=
  coeffMajorant ε c γW q k * mixedL2Norm a * fourierModeNormalization d * latticeNorm k ^ m

/-- **`M010.d`.** The Fréchet majorant is summable: pull out the `k`-independent
`‖h‖·(2π)^{-d/2}·(√d)^m` and apply the core. -/
theorem summable_fieldFrechetMajorant {d : ℕ} {ε c γW : ℝ} (q : ℕ)
    (hε : 0 < ε) (hc : 0 < c) (a : MixedCoeffField d d) (m : ℕ) :
    Summable (fieldFrechetMajorant ε c γW q a m) := by
  have h := (summable_coeffMajorant_mul_pow (d := d) (γW := γW) q hε hc m).mul_left
    (mixedL2Norm a * fourierModeNormalization d * Cdim d ^ m)
  refine h.congr (fun k => ?_)
  simp only [fieldFrechetMajorant, mul_pow]
  ring

/-- **`M010.d`.** The coordinate majorant is summable, same argument with no `(√d)^m`. -/
theorem summable_fieldCoordMajorant {d : ℕ} {ε c γW : ℝ} (q : ℕ)
    (hε : 0 < ε) (hc : 0 < c) (a : MixedCoeffField d d) (m : ℕ) :
    Summable (fieldCoordMajorant ε c γW q a m) := by
  have h := (summable_coeffMajorant_mul_pow (d := d) (γW := γW) q hε hc m).mul_left
    (mixedL2Norm a * fourierModeNormalization d)
  refine h.congr (fun k => ?_)
  simp only [fieldCoordMajorant]
  ring

end

end FieldTrace
