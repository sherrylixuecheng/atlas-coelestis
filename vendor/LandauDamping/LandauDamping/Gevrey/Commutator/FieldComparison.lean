import LandauDamping.Gevrey.Commutator.Core
import AnalysisBase.Geometry.PeriodicBox
import AnalysisBase.HarmonicAnalysis.Cylinder.SourceNormalized.FrequencyLine

/-!
# Gevrey commutator -- the Coulomb density-field comparison (`lem:B-field`)

The B4 block: the Coulomb field-symbol estimate, stated over **abstract** Fourier symbols
`Ŵ, ρ̂ : LatticeVec d → ℂ`. Under the Coulomb hypothesis `(H_W) : |Ŵ(k)| ≤ C_W·|k|^{-2}`, the
on-line mixed weight times the field modulus is dominated by `√2·C_W·⟨t⟩·|ρ̂(k)|` -- the field
gains two powers of `|k|` from the potential and spends one on the bracket, leaving a
`k`-**free** constant.

## The theorem-drift firewall

The statement mentions **no** `densityTrace`: the abstract field vector `Efield` mirrors
`FieldTrace.fieldCoeff` with an arbitrary `ρ̂` in its place. That is deliberate -- the concrete
specialization is an *additive* corollary in `FieldBridge`, so this estimate never depends on the
ε-regularizer chain. Consequently **this module does not touch slice 1's quarantine at all**;
only `FieldBridge` does.

## Migration notes -- the lattice magnitude

Unlike `Symbol` and `Core`, this module does re-type. The source's `latticeFreqSq k = ∑ (kⱼ)²` is
`CylinderFourier.latticeNorm k ^ 2` (`latticeNorm_sq`), so the source's
`Real.sqrt (latticeFreqSq k)` -- the magnitude `|k|` -- is simply `latticeNorm k`. Three
consequences, all simplifications:

* `norm_Efield`'s final step drops the source's `Real.sq_sqrt (latticeFreqSq_nonneg k)`: with
  `latticeNorm k ^ 2` already a square, `(|k|·‖Ŵ‖·‖ρ̂‖)² = |k|²‖Ŵ‖²‖ρ̂‖²` is pure `ring`;
* `mixedBracket_onLine_le_sqrt_two_mul` likewise loses one `Real.sq_sqrt`;
* `one_le_latticeFreqSq hk` becomes `CylinderFourier.one_le_latticeNorm_sq hk`, and positivity of
  the magnitude comes from `one_le_latticeNorm hk` -- both base lemmas, so the source's local
  re-proofs are dropped.

The on-line bracket identity `⟨k,kt⟩² = 1 + (1+t²)|k|²` is the base's
`CylinderFourier.mixedBracket_onLine_sq`, and `latticeVecToX` is `latticeToEuclidean`.

## Provenance

Migrated from `PDE/Asymptotics/LandauDamping/GevreyCommutator.lean` lines 565-704 at TestProject
tag `phase4-reference` -- the third of four pieces. All 6 declarations carried over under their own
names, in source order; statements verbatim modulo the re-typing above.

The import of `Core` is for chain linearity only: none of the declarations here uses `symbolBE` or
the segment machinery. `FieldBridge` needs both this module and `Core`, so the transitive closure
is unchanged either way, and `All.lean` documents the cluster as a linear chain.
-/

namespace LandauDamping

open CylinderFourier PeriodicBox

variable {d : ℕ}

/-- **B4 abstract field vector.** `Ê(k) = -i·k·Ŵ(k)·ρ̂(k) ∈ ℂ^d`, over abstract symbols
`Ŵ, ρ̂ : LatticeVec d → ℂ`, realized in `EuclideanSpace ℂ (Fin d)` so that its norm is the
Euclidean modulus.

Regime: every `Ŵ`, `ρ̂`, `k` -- no hypotheses. Mirrors `FieldTrace.fieldCoeff` with an abstract
`ρ̂` in place of `densityTrace`; that substitution is the theorem-drift firewall. -/
noncomputable def Efield (W ρ : LatticeVec d → ℂ) (k : LatticeVec d) :
    EuclideanSpace ℂ (Fin d) :=
  WithLp.toLp 2 (fun j => -Complex.I * (k j : ℂ) * W k * ρ k)

theorem Efield_apply (W ρ : LatticeVec d → ℂ) (k : LatticeVec d) (j : Fin d) :
    Efield W ρ k j = -Complex.I * (k j : ℂ) * W k * ρ k := rfl

/-- **B4 modulus identity.** The Euclidean modulus factors completely:
`‖Ê(k)‖ = |k|·|Ŵ(k)|·|ρ̂(k)|`.

`EuclideanSpace.norm_eq` reduces to `√(∑ⱼ ‖Êⱼ‖²)`; coordinatewise
`‖Êⱼ‖ = |kⱼ|·‖Ŵ(k)‖·‖ρ̂(k)‖` (using `‖-I‖ = 1` and `‖(kⱼ : ℂ)‖ = |kⱼ|`), so the sum is
`|k|²·‖Ŵ‖²·‖ρ̂‖²` by `latticeNorm_sq`, and `√` of a square of a nonnegative product collapses.

Regime: every `Ŵ`, `ρ̂`, `k`, including `k = 0` (where both sides vanish). No hypotheses -- the
identity is exact, not an estimate. -/
theorem norm_Efield (W ρ : LatticeVec d → ℂ) (k : LatticeVec d) :
    ‖Efield W ρ k‖ = latticeNorm k * ‖W k‖ * ‖ρ k‖ := by
  have hpt : ∀ i : Fin d, ‖Efield W ρ k i‖ ^ 2
      = (k i : ℝ) ^ 2 * ‖W k‖ ^ 2 * ‖ρ k‖ ^ 2 := by
    intro i
    rw [Efield_apply]
    simp only [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_intCast]
    rw [mul_pow, mul_pow, sq_abs]
  have hsum : (∑ i : Fin d, ‖Efield W ρ k i‖ ^ 2)
      = latticeNorm k ^ 2 * (‖W k‖ ^ 2 * ‖ρ k‖ ^ 2) := by
    rw [latticeNorm_sq, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hpt i]; ring
  rw [EuclideanSpace.norm_eq, hsum]
  have hnn : (0 : ℝ) ≤ latticeNorm k * ‖W k‖ * ‖ρ k‖ := by
    have := latticeNorm_nonneg k
    positivity
  have hexp : latticeNorm k ^ 2 * (‖W k‖ ^ 2 * ‖ρ k‖ ^ 2)
      = (latticeNorm k * ‖W k‖ * ‖ρ k‖) ^ 2 := by
    rw [mul_pow, mul_pow]; ring
  rw [hexp, Real.sqrt_sq hnn]

/-- **B4 on-line bracket bound.** For a nonzero mode, `⟨k,kt⟩ ≤ √2·|k|·⟨t⟩`.

From `⟨k,kt⟩² = 1 + (1+t²)|k|²` and `1 ≤ |k|²` (which needs `k ≠ 0`),
`⟨k,kt⟩² ≤ |k|²(2+t²) ≤ 2|k|²⟨t⟩²`.

Regime: `k ≠ 0` is essential -- at `k = 0` the left side is `1` while the right side is `0`. Every
real `t`, including negative. -/
theorem mixedBracket_onLine_le_sqrt_two_mul {k : LatticeVec d} (hk : k ≠ 0) (t : ℝ) :
    mixedBracket k (t • latticeToEuclidean k)
      ≤ Real.sqrt 2 * latticeNorm k * jbr (t : ℝ) := by
  have hL1 : 1 ≤ latticeNorm k ^ 2 := one_le_latticeNorm_sq hk
  have hknn : 0 ≤ latticeNorm k := latticeNorm_nonneg k
  have hjt2 : jbr (t : ℝ) ^ 2 = 1 + t ^ 2 := by
    rw [jbr, Real.sq_sqrt (by positivity), Real.norm_eq_abs, sq_abs]
  have hBsq : mixedBracket k (t • latticeToEuclidean k) ^ 2
      = 1 + (1 + t ^ 2) * latticeNorm k ^ 2 := mixedBracket_onLine_sq t k
  have hBnn : 0 ≤ mixedBracket k (t • latticeToEuclidean k) := mixedBracket_nonneg _ _
  set B := mixedBracket k (t • latticeToEuclidean k) with hBdef
  set R := Real.sqrt 2 * latticeNorm k * jbr (t : ℝ) with hRdef
  have hRnn : 0 ≤ R :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg 2) hknn) (jbr_pos _).le
  have hRsq : R ^ 2 = 2 * latticeNorm k ^ 2 * (1 + t ^ 2) := by
    rw [hRdef, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hjt2]
  have hsqle : B ^ 2 ≤ R ^ 2 := by
    rw [hBsq, hRsq]
    nlinarith [hL1, sq_nonneg t, mul_nonneg (le_trans zero_le_one hL1) (sq_nonneg t)]
  calc B = Real.sqrt (B ^ 2) := (Real.sqrt_sq hBnn).symm
    _ ≤ Real.sqrt (R ^ 2) := Real.sqrt_le_sqrt hsqle
    _ = R := Real.sqrt_sq hRnn

/-- **B4 (`lem:B-field`, weight-bound form).** Under the Coulomb hypothesis
`(H_W) : ‖Ŵ(k)‖ ≤ C_W·(|k|²)⁻¹` for all `k ≠ 0`, for `t ≥ 0` and `k ≠ 0`

`⟨k,kt⟩·‖Ê(k)‖ ≤ √2·C_W·⟨t⟩·‖ρ̂(k)‖`.

**The `|k|` factors cancel exactly**, and that is the content: `norm_Efield` contributes one power
of `|k|`, the bracket bound another, and `(H_W)` supplies `|k|^{-2}`. What remains is `k`-free.

Regime: `t ≥ 0` and `k ≠ 0`; the latter is needed both for the bracket bound and to make
`|k|² ≥ 1 > 0` invertible. `C_W` is not assumed nonnegative -- it inherits whatever sign `(H_W)`
forces. -/
theorem mixedBracket_onLine_mul_norm_Efield_le (W ρ : LatticeVec d → ℂ)
    {C_W : ℝ}
    (hHW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * (latticeNorm k ^ 2)⁻¹)
    {t : ℝ} (ht : 0 ≤ t) {k : LatticeVec d} (hk : k ≠ 0) :
    mixedBracket k (t • latticeToEuclidean k) * ‖Efield W ρ k‖
      ≤ Real.sqrt 2 * C_W * jbr (t : ℝ) * ‖ρ k‖ := by
  have hE := norm_Efield W ρ k
  have hB := mixedBracket_onLine_le_sqrt_two_mul hk t
  have hHWk := hHW k hk
  have hk1 : 1 ≤ latticeNorm k := one_le_latticeNorm hk
  have hk0 : 0 < latticeNorm k := lt_of_lt_of_le zero_lt_one hk1
  have hLsq0 : 0 < latticeNorm k ^ 2 := by positivity
  have hρ : 0 ≤ ‖ρ k‖ := norm_nonneg _
  have hcd : latticeNorm k * ‖W k‖ * ‖ρ k‖
      ≤ latticeNorm k * (C_W * (latticeNorm k ^ 2)⁻¹) * ‖ρ k‖ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hHWk hk0.le) hρ
  have hb_nonneg : 0 ≤ Real.sqrt 2 * latticeNorm k * jbr (t : ℝ) :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg 2) hk0.le) (jbr_pos _).le
  have hc_nonneg : 0 ≤ latticeNorm k * ‖W k‖ * ‖ρ k‖ :=
    mul_nonneg (mul_nonneg hk0.le (norm_nonneg _)) hρ
  have hcancel : latticeNorm k * latticeNorm k * (latticeNorm k ^ 2)⁻¹ = 1 := by
    rw [show latticeNorm k * latticeNorm k = latticeNorm k ^ 2 by ring]
    exact mul_inv_cancel₀ hLsq0.ne'
  rw [hE]
  calc mixedBracket k (t • latticeToEuclidean k) * (latticeNorm k * ‖W k‖ * ‖ρ k‖)
      ≤ (Real.sqrt 2 * latticeNorm k * jbr (t : ℝ))
          * (latticeNorm k * (C_W * (latticeNorm k ^ 2)⁻¹) * ‖ρ k‖) :=
        mul_le_mul hB hcd hc_nonneg hb_nonneg
    _ = (Real.sqrt 2 * C_W * jbr (t : ℝ) * ‖ρ k‖)
          * (latticeNorm k * latticeNorm k * (latticeNorm k ^ 2)⁻¹) := by ring
    _ = Real.sqrt 2 * C_W * jbr (t : ℝ) * ‖ρ k‖ := by rw [hcancel, mul_one]

/-- **B4 (`lem:B-field`, multiplier-weighted form).** Multiplying the weight-bound form by any
nonnegative multiplier `A` preserves it:
`⟨k,kt⟩·A·‖Ê(k)‖ ≤ √2·C_W·⟨t⟩·A·‖ρ̂(k)‖`.

`A` is kept **abstract** because the source multiplier enters the comparison *only* through
`A ≥ 0` (the packet's `rem:B-field` records exactly this). The intended instantiation is
`A := symbolA P t k (t • latticeToEuclidean k)`, nonnegative by `symbolA_pos`; keeping it abstract
means this module needs no symbol machinery.

Regime: as the weight-bound form, plus `0 ≤ A`. -/
theorem mixedBracket_onLine_mul_multiplier_mul_norm_Efield_le
    (W ρ : LatticeVec d → ℂ) {C_W : ℝ}
    (hHW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * (latticeNorm k ^ 2)⁻¹)
    {t : ℝ} (ht : 0 ≤ t) {k : LatticeVec d} (hk : k ≠ 0) {A : ℝ} (hA : 0 ≤ A) :
    mixedBracket k (t • latticeToEuclidean k) * A * ‖Efield W ρ k‖
      ≤ Real.sqrt 2 * C_W * jbr (t : ℝ) * A * ‖ρ k‖ := by
  have hfield := mixedBracket_onLine_mul_norm_Efield_le W ρ hHW ht hk
  calc mixedBracket k (t • latticeToEuclidean k) * A * ‖Efield W ρ k‖
      = (mixedBracket k (t • latticeToEuclidean k) * ‖Efield W ρ k‖) * A := by ring
    _ ≤ (Real.sqrt 2 * C_W * jbr (t : ℝ) * ‖ρ k‖) * A :=
        mul_le_mul_of_nonneg_right hfield hA
    _ = Real.sqrt 2 * C_W * jbr (t : ℝ) * A * ‖ρ k‖ := by ring

end LandauDamping
