import Mathlib
import AnalysisBase.Geometry.PeriodicBox
import AnalysisBase.HarmonicAnalysis.Cylinder.Multiplier.Bracket
import LandauDamping.Base.GevreySymbol.HeatKernel

/-!
# Field trace -- the ε-regularizer definition chain (D2/D4/D5/D6/D8)

The quarantined definition chain that Phase 4 Stage 4's Gevrey commutator bridge needs:

    cd · sepsSymbol → Seps · thetaeps → thetaepsFourier → Jeps → densityTrace → fieldCoeff

## P11 slice 3, the repair: `J_ε` is now the *flat* regularizer `J^♭_ε`

`Jeps`'s **body changed** in the P11 slice-3 commit (`HYG-P11-repair-lean`, blueprint item 24).
It was `ϑ̂_ε *_η (S_ε a)_k`, the composite of the Gaussian Fourier multiplier `S_ε` with velocity
smearing; it is now

    Ĵ^♭_ε h_k(η) = Π_ε(k) · (Θ_ε *_η ĥ_k)(η),

the **mode cutoff** `Π_ε(k) = 1_{|k| ≤ 1/ε}` times a convolution against the **unit-mass** heat
kernel `Θ_ε` (`FieldTrace.thetaepsHeat`, P11 item 5). Two decisions are baked in here and neither
is this module's to revisit:

* **`Seps` is kept.** The equation still carries `S_ε` at other places and `SymbolBound.lean`'s
  whole `Seps` API stays live; only `Jeps`'s body stopped referring to it.
* **The kernel is `thetaepsHeat`, not `thetaepsFourier`** (`MATH-P10-Jeps-2pi`, branch (a)).
  `thetaepsFourier` is the honest *unnormalized* transform, `∫ ϑ̂_ε = (2π)^n`, and stays exactly
  as it was; `thetaepsHeat = (2π)^{-n} · ϑ̂_ε` has `∫ Θ_ε = 1`, which is what makes the repaired
  `Jeps` equal `eq:P11-Jflat-symbol` on the nose and what lets P11's constants carry no `(2π)^{-d}`.

The price is recorded where it was paid: the `S3Reg`-and-Sobolev route from the fibre to the
density trace is **retired**, not repaired -- see `FiberSobolev/FiberBounds.lean` and
`FiberSobolev/HeatConv.lean`.

Definitions and their cheap structural facts only -- no estimates, no approximation
results, no continuity of the `Jeps` fiber (that is `L2`, downstream, and not here).

## Why this is here, and what it is *not*

Decision **D1** sends content that bucket C needs but `AnalysisBase` has not rebuilt into
`LandauDamping/Base/**`, rather than blocking on a cross-repository round trip. This block
is that: 26 declarations, ~135 lines, the contiguous D2/D4/D5/D6/D8 chain of
`PDE/HarmonicAnalysis/FieldTrace/Defs.lean` (source lines 101-240).

**Unlike `MultiIndex` or the countable-`L²` toolkit, this is not a promotion candidate.**
Everything here touches `Seps` / `Jeps` / `densityTrace` / `fieldCoeff`, which the Phase 4
staging plan §5 records as *irreducibly Vlasov-Poisson-specific*. It lands under `Base/`
because it is foundational **for this repo**, and it stays.

**It is also not the ε→0 approximation theory.** `SepsApprox` and `SepsProperties`
(968 lines, P04-tagged) remain dropped pending the human decision §5 reserves on whether
the ε→0 regularizer-approximation results are still wanted. Porting these *definitions*
neither reverses nor pre-empts that: nothing here asserts anything about the ε→0 limit.

## Scope: why only 26 of the source module's 55 declarations

Sized by used-symbol surface rather than module line count (staging plan §5). Of
`FieldTrace/Defs.lean`'s 55 declarations, Stage 4 uses exactly this chain plus
`multiIndexLeDeg` (which went to `LandauDamping/Base/MultiIndex.lean`, being
domain-agnostic). In particular **`field` and `field_apply` are absent deliberately** --
they are the torus Fourier series `E_ε[h](t,x) = ∑_k Ê_ε[h](t,k) e^{ik·x}`, built on the
source's `InverseFourierSeries` layer, which the staging plan flags as a reinvented
periodic Fourier-series layer duplicating Mathlib's `AddCircle`/`fourier` and *obsolete by
design*. No Stage-4 consumer references them: every apparent hit was prose in a docstring.

**Update, Stage 5 slice 1: that deferral is discharged, and by the opposite route to the one
this docstring proposed.** `field` and `pullbackField` now live in
`LandauDamping/Base/FieldTrace/Field.lean`. Re-expressing them against the canonical
`Cylinder` API turned out to be **structurally unavailable**, not merely hard: the base's
synthesis is an `L2` isometry returning an a.e.-equivalence class, whereas the P00A
deliverables are `W^{N,infinity}` sup-norm bounds at *points*, which no a.e.-class can
carry. The fork was raised and signed off on 2026-07-30: a **minimal pointwise synthesis**
(character + `tsum`, 7 declarations) was ported and the 548-line
orthogonality/Plancherel half was refused. See that module's docstring; the sentence above
about re-expressing is retained for the record but is **not** the route taken.

## Migration notes -- the velocity-frequency type

The source's velocity-frequency slot is the sup-normed `PDEGeometry.X n = Fin n → ℝ`;
here every one is `EuclideanSpace ℝ (Fin n) = WithLp 2 (Fin n → ℝ)`, as throughout the
Phase 4 migration. Two consequences:

* **`etaFreqSq` disappears.** The source's `etaFreqSq η = ∑ i, (η i)^2` is `‖η‖ ^ 2` on
  `EuclideanSpace` -- the same real number. The base has no `etaFreqSq` and deliberately
  so: `Cylinder/Multiplier/Bracket.lean` records that the source's three
  `etaFreqSq_smul_latticeVecToX`-style lemmas *collapse* into `norm_smul`. Accordingly
  `thetaeps_le_one`'s `etaFreqSq_nonneg v` step becomes `sq_nonneg ‖v‖`.
* `mixedBracket` is `CylinderFourier.mixedBracket`, already generic in independent
  `(d, n)` with no `n = d` hypothesis -- so the genericity of `Seps`/`Jeps` in `(d, n)` is
  preserved, and `n = d` is imposed only where the mathematics needs it, at `densityTrace`
  and `fieldCoeff` (velocity space `ℝ^d`), exactly as in the source.

`MixedCoeffField` is declared here rather than imported: the source has it in
`MixedCylinderFourier` **and** a duplicate `MixedCoeff` in `MixedFrequencyWeights`, two
names for `LatticeVec d → X n → ℂ`. One name on the way in (staging plan §5: fix
paper-internal and duplicated names during migration).

## Representation choice: `Seps` defined pointwise

The source defines `Seps ε a = mixedFourierMultiplierCoeffs (fun k η => sepsSymbol ε k η) a`
and then proves `Seps_apply : Seps ε a k η = sepsSymbol ε k η * a k η` by `rfl`.
`mixedFourierMultiplierCoeffs` is **not** in `AnalysisBase`, and carrying it would mean
quarantining a second module for a definition used in exactly one place. **Signed off at
the Stage-4 gate (Q1): define `Seps` directly as the pointwise product.** `Seps_apply`
remains `rfl`, every downstream rewrite is unaffected, and the multiplier abstraction is
simply not introduced. Recorded here because it is a representation change, not a
transcription.

## Provenance

Migrated from `PDE/HarmonicAnalysis/FieldTrace/Defs.lean` (lines 101-240) at TestProject
tag `phase4-volterra-split` (`adf5841`). All 26 declarations carried over under their own
names, in source order; statements verbatim modulo the re-typing and the `Seps` choice
above.
-/

open MeasureTheory
open CylinderFourier
open PeriodicBox
open scoped BigOperators ENNReal NNReal

namespace FieldTrace

/-- A mixed coefficient field: a lattice-indexed family of functions of the velocity
frequency. Sole spelling in this repo for what the source called both `MixedCoeffField`
(in `MixedCylinderFourier`) and `MixedCoeff` (in `MixedFrequencyWeights`). -/
abbrev MixedCoeffField (d n : ℕ) := LatticeVec d → EuclideanSpace ℝ (Fin n) → ℂ

/-! ## D2 -- the mixed Plancherel constant `c_d` -/

/-- **D2**: the mixed Plancherel constant `c_d := (2π)^(d-n)`. Kept abstract and named
(`Q-LA-1`); at `n = d` it is `1`, but no consumer reads its value -- only `cd_pos`.

Regime: every `(d, n)`. Note `d - n` is **truncated** natural subtraction, so at `n > d`
this is `(2π)^0 = 1` rather than a negative power; that is the source's behaviour and no
consumer distinguishes the cases. -/
noncomputable def cd (d n : ℕ) : ℝ := (2 * Real.pi) ^ (d - n)

theorem cd_def (d n : ℕ) : cd d n = (2 * Real.pi) ^ (d - n) := rfl

/-- `c_d > 0` -- the only fact any consumer uses about `c_d`. -/
theorem cd_pos (d n : ℕ) : 0 < cd d n :=
  pow_pos (by positivity) _

/-! ## D4 -- the Gaussian Fourier multiplier `S_ε`

The symbol is `e^{-ε²⟨k,η⟩²}` with `⟨k,η⟩` the base's mixed bracket
`√(1 + |k|² + ‖η‖²)` (`Q-LA-7`). -/

/-- **D4 symbol**: `Ŝ_ε`'s Gaussian multiplier `e^{-ε²⟨k,η⟩²}`.

Regime: every `ε` (no sign hypothesis -- `ε` enters only as `ε²`), every `k`, every `η`. -/
noncomputable def sepsSymbol {d n : ℕ} (ε : ℝ) (k : LatticeVec d)
    (η : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.exp (-(ε ^ 2) * mixedBracket k η ^ 2)

theorem sepsSymbol_def {d n : ℕ} (ε : ℝ) (k : LatticeVec d)
    (η : EuclideanSpace ℝ (Fin n)) :
    sepsSymbol ε k η = Real.exp (-(ε ^ 2) * mixedBracket k η ^ 2) :=
  rfl

theorem sepsSymbol_pos {d n : ℕ} (ε : ℝ) (k : LatticeVec d)
    (η : EuclideanSpace ℝ (Fin n)) :
    0 < sepsSymbol ε k η :=
  Real.exp_pos _

theorem sepsSymbol_nonneg {d n : ℕ} (ε : ℝ) (k : LatticeVec d)
    (η : EuclideanSpace ℝ (Fin n)) :
    0 ≤ sepsSymbol ε k η :=
  (sepsSymbol_pos ε k η).le

/-- The Gaussian symbol is bounded by `1`, since its exponent `-ε²⟨k,η⟩²` is `≤ 0`. -/
theorem sepsSymbol_le_one {d n : ℕ} (ε : ℝ) (k : LatticeVec d)
    (η : EuclideanSpace ℝ (Fin n)) :
    sepsSymbol ε k η ≤ 1 := by
  rw [sepsSymbol, Real.exp_le_one_iff, neg_mul]
  exact neg_nonpos.mpr (by positivity)

/-- **D4**: the Gaussian Fourier multiplier `S_ε` on a mixed coefficient field,
`(Ŝ_ε h)_k(η) = e^{-ε²⟨k,η⟩²} ĥ_k(η)`.

Defined as the pointwise product (Stage-4 decision Q1) rather than through a multiplier
combinator; see the module docstring. Regime: every `ε`, every `(d, n)`, every field `a`. -/
noncomputable def Seps {d n : ℕ} (ε : ℝ) (a : MixedCoeffField d n) : MixedCoeffField d n :=
  fun k η => (sepsSymbol ε k η : ℂ) * a k η

theorem Seps_apply {d n : ℕ} (ε : ℝ) (a : MixedCoeffField d n)
    (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin n)) :
    Seps ε a k η = (sepsSymbol ε k η : ℂ) * a k η :=
  rfl

/-! ## D5 -- the velocity Gaussian `ϑ_ε`, its `η`-transform, and the composite `J_ε` -/

/-- **D5**: the velocity Gaussian `ϑ_ε(v) = e^{-ε²‖v‖²}`.

Regime: every `ε` and every `v`; `‖v‖²` is the Euclidean squared length, which is the
source's `etaFreqSq v = ∑ vᵢ²` under the re-typing. -/
noncomputable def thetaeps {n : ℕ} (ε : ℝ) (v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.exp (-(ε ^ 2) * ‖v‖ ^ 2)

theorem thetaeps_def {n : ℕ} (ε : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    thetaeps ε v = Real.exp (-(ε ^ 2) * ‖v‖ ^ 2) :=
  rfl

theorem thetaeps_pos {n : ℕ} (ε : ℝ) (v : EuclideanSpace ℝ (Fin n)) : 0 < thetaeps ε v :=
  Real.exp_pos _

theorem thetaeps_nonneg {n : ℕ} (ε : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    0 ≤ thetaeps ε v :=
  (thetaeps_pos ε v).le

/-- `ϑ_ε(v) ≤ 1`, its exponent being `≤ 0`. -/
theorem thetaeps_le_one {n : ℕ} (ε : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    thetaeps ε v ≤ 1 := by
  rw [thetaeps, Real.exp_le_one_iff, neg_mul]
  exact neg_nonpos.mpr (mul_nonneg (sq_nonneg ε) (sq_nonneg ‖v‖))

/-- The `η`-Fourier transform of `ϑ_ε` under the D1 forward convention `∫ e^{-iv·η}(·) dv`:
`ϑ̂_ε(η) = (π/ε²)^{n/2} e^{-‖η‖²/(4ε²)}`.

Regime: the *definition* is unconditional, but positivity needs `0 < ε` (at `ε = 0` the
base `π/ε²` is a division by zero and the `rpow` degenerates), which is why
`thetaepsFourier_pos`/`_nonneg` carry `hε` while `_def` does not. -/
noncomputable def thetaepsFourier {n : ℕ} (ε : ℝ) (η : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (Real.pi / ε ^ 2) ^ ((n : ℝ) / 2) * Real.exp (-(‖η‖ ^ 2) / (4 * ε ^ 2))

theorem thetaepsFourier_def {n : ℕ} (ε : ℝ) (η : EuclideanSpace ℝ (Fin n)) :
    thetaepsFourier ε η
      = (Real.pi / ε ^ 2) ^ ((n : ℝ) / 2) * Real.exp (-(‖η‖ ^ 2) / (4 * ε ^ 2)) :=
  rfl

theorem thetaepsFourier_pos {n : ℕ} {ε : ℝ} (hε : 0 < ε) (η : EuclideanSpace ℝ (Fin n)) :
    0 < thetaepsFourier ε η := by
  rw [thetaepsFourier]
  exact mul_pos
    (Real.rpow_pos_of_pos (div_pos Real.pi_pos (pow_pos hε 2)) _)
    (Real.exp_pos _)

theorem thetaepsFourier_nonneg {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    (η : EuclideanSpace ℝ (Fin n)) :
    0 ≤ thetaepsFourier ε η :=
  (thetaepsFourier_pos hε η).le

/-! ## `def:P11-Pi` -- the mode cutoff `Π_ε` (P11 item 24)

`Π_ε(k) = 1` when `|k| ≤ 1/ε` and `0` otherwise. It is the *only* `k`-dependence the repaired
`J^♭_ε` has, and its job is the one the old Gaussian factor `e^{-ε²(1+|k|²)}` used to do: make
the eventual lattice sum converge. It does that job by a strictly stronger route --
**finite support** (`finite_support_Pieps`) rather than decay. -/

/-- **`def:P11-Pi`**: the mode cutoff `Π_ε(k) = 1_{|k| ≤ 1/ε}`.

Regime: every `ε` and every `k`; the definition is unconditional, but only `0 < ε` makes the
support finite (at `ε ≤ 0` the condition `latticeNorm k ≤ ε⁻¹` holds for no `k ≠ 0` and the
cutoff degenerates, which is harmless but useless). `{0,1}`-valued, even in `k`, idempotent. -/
noncomputable def Pieps {d : ℕ} (ε : ℝ) (k : LatticeVec d) : ℝ :=
  if latticeNorm k ≤ ε⁻¹ then 1 else 0

theorem Pieps_def {d : ℕ} (ε : ℝ) (k : LatticeVec d) :
    Pieps ε k = if latticeNorm k ≤ ε⁻¹ then 1 else 0 :=
  rfl

theorem Pieps_nonneg {d : ℕ} (ε : ℝ) (k : LatticeVec d) : 0 ≤ Pieps ε k := by
  rw [Pieps]
  split <;> norm_num

theorem Pieps_le_one {d : ℕ} (ε : ℝ) (k : LatticeVec d) : Pieps ε k ≤ 1 := by
  rw [Pieps]
  split <;> norm_num

/-- `Π_ε` is even in `k` -- the fact that keeps the repaired `J^♭_ε` conjugate-symmetric
(`Nonlinear.conjSymmetric_Jeps`), together with the evenness of `Θ_ε`. -/
theorem Pieps_neg {d : ℕ} (ε : ℝ) (k : LatticeVec d) : Pieps ε (-k) = Pieps ε k := by
  have hnorm : latticeNorm (-k) = latticeNorm k := by
    simp only [latticeNorm_eq_sqrt_sum, Pi.neg_apply, Int.cast_neg, neg_sq]
  rw [Pieps, Pieps, hnorm]

/-- `Π_ε` is idempotent, being `{0,1}`-valued. -/
theorem Pieps_mul_self {d : ℕ} (ε : ℝ) (k : LatticeVec d) :
    Pieps ε k * Pieps ε k = Pieps ε k := by
  rw [Pieps]
  split <;> norm_num

theorem Pieps_eq_zero_of_lt {d : ℕ} {ε : ℝ} {k : LatticeVec d} (h : ε⁻¹ < latticeNorm k) :
    Pieps ε k = 0 := by
  rw [Pieps, if_neg (not_le.mpr h)]

theorem Pieps_eq_one_of_le {d : ℕ} {ε : ℝ} {k : LatticeVec d} (h : latticeNorm k ≤ ε⁻¹) :
    Pieps ε k = 1 := by
  rw [Pieps, if_pos h]

/-- **The property the repair actually buys.** For `0 < ε` the cutoff has **finite support**:
the lattice points with `|k| ≤ 1/ε` lie in the cube of side `2/ε` about the origin, since each
coordinate satisfies `|kⱼ| ≤ |k|`.

This is what replaces the retired Gaussian factor `e^{-ε²(1+|k|²)}` in every lattice-summability
argument downstream: a finite sum needs no decay at all.

`0 < ε` is carried because the blueprint's signature (P11 item 24) carries it and because it is
the only regime in which the statement has content; **it is not used** -- for `ε ≤ 0` the cutoff
is supported in `{k | latticeNorm k ≤ ε⁻¹} ⊆ {0}` or empty, which is finite for the same
coordinate reason. Named `_hε` accordingly. -/
theorem finite_support_Pieps {d : ℕ} {ε : ℝ} (_hε : 0 < ε) :
    {k : LatticeVec d | Pieps ε k ≠ 0}.Finite := by
  obtain ⟨N, hN⟩ := exists_nat_ge (ε⁻¹)
  refine Set.Finite.subset
    (Finset.finite_toSet
      (Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(N : ℤ)) (N : ℤ)))) ?_
  intro k hk
  have hle : latticeNorm k ≤ ε⁻¹ := by
    by_contra hcon
    exact hk (Pieps_eq_zero_of_lt (not_le.mp hcon))
  simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc]
  intro i
  have hcoord : |((k i : ℝ))| ≤ latticeNorm k := by
    have hsq : ((k i : ℝ)) ^ 2 ≤ latticeNorm k ^ 2 := by
      rw [latticeNorm_sq]
      exact Finset.single_le_sum (f := fun j : Fin d => ((k j : ℝ)) ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    calc |((k i : ℝ))| = Real.sqrt (((k i : ℝ)) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (latticeNorm k ^ 2) := Real.sqrt_le_sqrt hsq
      _ = latticeNorm k := Real.sqrt_sq (latticeNorm_nonneg k)
  have hZ : |k i| ≤ (N : ℤ) := by
    have hb : |((k i : ℝ))| ≤ (N : ℝ) := hcoord.trans (hle.trans hN)
    rw [← Int.cast_abs] at hb
    exact_mod_cast hb
  exact ⟨(abs_le.mp hZ).1, (abs_le.mp hZ).2⟩

/-- **D5 / `lem:P11-Jflat`**: the *flat* regularizer coefficient

    Ĵ^♭_ε h_k(η) = Π_ε(k) · ∫ Θ_ε(η − ξ) ĥ_k(ξ) dξ,

the mode cutoff `Π_ε` times convolution in the velocity frequency `η` against the **unit-mass**
heat kernel `Θ_ε = thetaepsHeat ε`. The lattice index `k` is untouched by the integral.

**This body is the P11 repair** (blueprint item 24); the pre-repair body was
`ϑ̂_ε *_η (Ŝ_ε h)_k`. See the module docstring for the two decisions it encodes -- `Seps` is
kept, and the kernel is the normalized `thetaepsHeat` rather than the `(2π)^n`-heavy
`thetaepsFourier`.

Regime: every `ε`, `(d, n)` and field `a`. **This is a definition only** -- the integral is
Bochner, so it is junk (zero) where the integrand is not integrable, and nothing here asserts
integrability or continuity of the fiber `η ↦ Ĵ^♭_ε h_k(η)`. Those are proved downstream in
`FiberSobolev/HeatConv.lean`, from `Θ_ε ∈ L²` and `ĥ_k ∈ L²` alone. -/
noncomputable def Jeps {d n : ℕ} (ε : ℝ) (a : MixedCoeffField d n) : MixedCoeffField d n :=
  fun k η => (Pieps ε k : ℂ)
    * ∫ ξ : EuclideanSpace ℝ (Fin n), (thetaepsHeat ε (η - ξ) : ℂ) * a k ξ

theorem Jeps_apply {d n : ℕ} (ε : ℝ) (a : MixedCoeffField d n)
    (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin n)) :
    Jeps ε a k η
      = (Pieps ε k : ℂ)
        * ∫ ξ : EuclideanSpace ℝ (Fin n), (thetaepsHeat ε (η - ξ) : ℂ) * a k ξ :=
  rfl

/-! ## D6 -- the regularized density trace `ρ̂_ε[h]` -/

/-- **D6**: the regularized density trace `ρ̂_ε[h](t,k) = Ĵ_ε h_k(kt)`, the pointwise value
of the fiber `η ↦ Ĵ_ε h_k(η)` at `η = t·k`.

Regime: velocity space is `ℝ^d`, so **this is where `n = d` is imposed** -- the coefficient
field is `MixedCoeffField d d`, because evaluating at `η = t·k` requires the velocity
frequency to live in the same dimension as the lattice. Everything above is generic in
independent `(d, n)`. Legitimacy of the pointwise evaluation (fiber continuity) is `L2`,
downstream; here this is a definition only. -/
noncomputable def densityTrace {d : ℕ} (ε : ℝ) (a : MixedCoeffField d d) (t : ℝ)
    (k : LatticeVec d) : ℂ :=
  Jeps ε a k (t • latticeToEuclidean k)

theorem densityTrace_def {d : ℕ} (ε : ℝ) (a : MixedCoeffField d d) (t : ℝ)
    (k : LatticeVec d) :
    densityTrace ε a t k = Jeps ε a k (t • latticeToEuclidean k) :=
  rfl

/-! ## D8 -- the field Fourier coefficient `Ê_ε[h]`

`ℂ^d`-valued (`Fin d → ℂ`); reality is not asserted (`Q-H-1` default). `Ŵ` is the
externally supplied kernel symbol. The field itself (`field`, the torus Fourier series) is
deliberately not migrated -- see the module docstring. -/

/-- **D8**: the field Fourier coefficient `Ê_ε[h](t,k) = -i k Ŵ(k) ρ̂_ε[h](t,k)`, with
`j`-th component `-i kⱼ Ŵ(k) ρ̂_ε[h](t,k)`.

Regime: `n = d` (inherited from `densityTrace`), every `ε`, `t`, `k` and kernel symbol `W`.
The `-i k` prefactor vanishes at `k = 0`, so the coefficient is automatically `0` there
(`fieldCoeff_zero`) with no hypothesis needed. -/
noncomputable def fieldCoeff {d : ℕ} (ε : ℝ) (W : LatticeVec d → ℂ)
    (a : MixedCoeffField d d) (t : ℝ) (k : LatticeVec d) : Fin d → ℂ :=
  fun j => -Complex.I * (k j : ℂ) * W k * densityTrace ε a t k

theorem fieldCoeff_apply {d : ℕ} (ε : ℝ) (W : LatticeVec d → ℂ)
    (a : MixedCoeffField d d) (t : ℝ) (k : LatticeVec d) (j : Fin d) :
    fieldCoeff ε W a t k j = -Complex.I * (k j : ℂ) * W k * densityTrace ε a t k :=
  rfl

/-- **D8**: the field coefficient vanishes at the zero mode, the `-i k` prefactor being
zero there. Unconditional -- no hypothesis on `ε`, `W`, `a` or `t`. -/
theorem fieldCoeff_zero {d : ℕ} (ε : ℝ) (W : LatticeVec d → ℂ)
    (a : MixedCoeffField d d) (t : ℝ) :
    fieldCoeff ε W a t (0 : LatticeVec d) = 0 := by
  funext j
  simp [fieldCoeff_apply]

end FieldTrace
