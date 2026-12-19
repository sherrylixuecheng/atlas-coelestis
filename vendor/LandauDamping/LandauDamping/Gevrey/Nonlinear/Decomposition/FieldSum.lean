import Mathlib
import AnalysisBase.HarmonicAnalysis.Cylinder.SourceNormalized.FrequencyLine
import LandauDamping.Base.FieldTrace.FieldBound.LatticeSummability
import LandauDamping.Base.FieldTrace.FiberSobolev.DensityTraceBound

/-!
# P08 slice 10, item 68 Step 1 — `eq:P08-Xi`, the field weight is absolutely summable

Step 1 of the proof of `lem:P08-L2` in
`IntakeTex/P08_energy_nonlinear_commutator_pedantic.tex` (tex 1876–1907):

    Ξ_ε(t) := ∑_{ℓ ≠ 0} e^{λ(t)⟨Z⟩^s} ⟨Z⟩^{σ+1} |Ê_ε(t,ℓ)|  <  ∞,   Z = (ℓ, tℓ).

`eq:P08-Xi` is the *only* quantitative input the rest of `lem:P08-L2` needs, and it is where the
`ε`-dependence of `rem:P08-eps-dep` enters: the series converges because the **Gaussian**
`e^{-cε²|ℓ|²}` of `eq:P08-P04trace` beats `e^{λ(0)⟨t⟩^s⟨ℓ⟩^s}` times any power of `⟨ℓ⟩`, and the
rate degenerates as `ε ↓ 0`.

## The route is the tex's, in three inequalities

1. `⟨Z⟩ ≤ ⟨ℓ⟩⟨t⟩` — already in `AnalysisBase` as
   `CylinderFourier.mixedBracket_onLine_le_latticeBracket_mul`, so the tex's
   `⟨Z⟩² = 1+|ℓ|²⟨t⟩² ≤ ⟨ℓ⟩²⟨t⟩²` is not re-derived here.
2. `ass:P08-W` in the form the tex's Step 1 uses it, `|Ê_ε(t,ℓ)| ≤ C_W |ρ̂_ε(t,ℓ)|`, carried as the
   hypothesis `hE`. (`LandauDamping.Background.norm_fieldSymbol_le_mul_norm` is the repository's
   proof of exactly this inequality for `Ê = -ikŴρ̂`; it is not imported, so the statements below
   hold for *any* field family satisfying the bound.)
3. `eq:P08-P04trace`, i.e. `FieldTrace.densityTrace_bound`, carried as the hypothesis `hρ` in the
   verbatim shape that lemma concludes — and `summable_symbolBOnLine_mul_norm_densityTrace` below
   discharges `hρ` from `densityTrace_bound` itself, so the citation is resolved rather than
   asserted.

`λ(t) ≤ λ(0)` does not appear: P08 is `LDParameters`-free (§0.3 of the blueprint), so `lam` is a
single free real and the monotonicity step of the tex is vacuous here.

## Why `lem:P07-field-l1` is *not* used

The blueprint's dependency list for item 68 names `field_l1_le`. It is not needed and not imported:
`field_l1_le` proves `∑_ℓ ‖Ê(ℓ)‖ < ∞` by the weighted `ℓ¹ ⊆ ℓ²` embedding at exponent `σ`, which
costs the hypothesis `d/2 < σ`. Step 1 of `lem:P08-L2` needs the *`⟨Z⟩^{σ+1}`-weighted* sum, and for
that the Gaussian of `eq:P08-P04trace` alone is enough — with no lower bound on `σ` at all, and with
no `ℓ ≠ 0`. The tex's own Step 1 argues the same way; this is a deviation from the blueprint's
`deps:` list, not from any statement.

## The `ℓ`-sum runs over all of `ℤ^d`

The source sums over `𝒦* = ℤ^d ∖ {0}`; the sums here run over all of `ℤ^d`. That is a
*strengthening* of a summability claim (more terms), it agrees with the source's sum at the packet's
own field because `eq:P08-rhoE` sets `Ê_ε(t,0) = 0`, and it is the convention of
`Nonlinear/Interface.lean` and `Nonlinear/Trilinear.lean` (`LBL-P07-F4`). Unlike the trilinear
estimates, nothing here needs `ℓ ≠ 0`: `latticeBracket ℓ ≥ 1` everywhere, so the negative power
`(1+|ℓ|)^{-q}` of `eq:P08-P04trace` is harmless at the origin.

## `summable_gevrey_gaussian_lattice` is a promotion candidate, not P08 content

`summable_gevrey_gaussian_lattice` mentions no Landau-damping object: it is
`∑_{ℓ∈ℤ^d} e^{a⟨ℓ⟩^s}⟨ℓ⟩^p e^{-b|ℓ|²} < ∞` for `a ≥ 0`, `s ≤ 1`, `p ∈ ℝ`, `b > 0` — the
Gevrey-weighted sibling of `FieldTrace.poly_gaussian_lattice_summable`
(`Base/FieldTrace/FieldBound/LatticeSummability.lean`), whose completed-square proof it copies with
the single extra step `⟨ℓ⟩^s ≤ ⟨ℓ⟩ ≤ 1 + |ℓ|`. It lives here because item 68 is its only consumer
and the `Base/` file it belongs beside is written to a promotion standard; it travels with that
file's promotion batch.

## Source

`IntakeTex/P08_energy_nonlinear_commutator_pedantic.tex`: `lem:P08-L2` Step 1 (`eq:P08-Xi`,
`eq:P08-P04trace`), `ass:P08-W`, `rem:P08-eps-dep`.
-/

namespace LandauDamping.Nonlinear

open MeasureTheory CylinderFourier
open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-! ## The Gaussian beats the Gevrey weight -/

/-- **`∑_{ℓ ∈ ℤ^d} e^{a⟨ℓ⟩^s} ⟨ℓ⟩^p e^{-b|ℓ|²} < ∞`** for `a ≥ 0`, `s ≤ 1`, any real `p`, and
`b > 0`.

This is the analytic content of the tex's "since `s < 1 < 2`, the Gaussian factor `e^{-cε²|ℓ|²}`
dominates `e^{λ(0)⟨t⟩^s⟨ℓ⟩^s}` times any power of `⟨ℓ⟩`" — note that only `s ≤ 1` is used, not
`s < 1`: the Gaussian has exponent `2`, so any subquadratic Gevrey exponent is beaten and the
borderline `s = 1` is already fine.

Route, exactly `FieldTrace.poly_gaussian_lattice_summable`'s: collapse `⟨ℓ⟩^s ≤ ⟨ℓ⟩ ≤ 1 + |ℓ|` and
`⟨ℓ⟩^p ≤ (1+|ℓ|)^{|p|} ≤ e^{|p||ℓ|}`, so the summand is at most `e^{a}·e^{A|ℓ| - b|ℓ|²}` with
`A = a + |p|`; the completed square `(A - b|ℓ|)² ≥ 0` turns that into a fixed multiple of the
half-strength Gaussian `e^{-(b/2)|ℓ|²}`, summable by
`FieldTrace.summable_exp_neg_mul_latticeNormSq`.

Regime: every `d` (including `d = 0`), every `a ≥ 0`, every `s ≤ 1` (no lower bound: the exponent
`s` is only ever raised against a base `⟨ℓ⟩ ≥ 1`), every real `p` — the whole lattice is allowed
because `⟨ℓ⟩ ≥ 1` there — and every `b > 0`. No Landau-damping content; see the module
docstring. -/
theorem summable_gevrey_gaussian_lattice {a s p b : ℝ} (ha : 0 ≤ a) (hs1 : s ≤ 1) (hb : 0 < b) :
    Summable fun ℓ : Fin d → ℤ =>
      Real.exp (a * latticeBracket ℓ ^ s) * latticeBracket ℓ ^ p
        * Real.exp (-b * latticeNorm ℓ ^ 2) := by
  set A : ℝ := a + |p| with hA
  have hA0 : (0 : ℝ) ≤ A := by rw [hA]; exact add_nonneg ha (abs_nonneg p)
  have hmaster : Summable fun ℓ : Fin d → ℤ => Real.exp (-(b / 2) * latticeNorm ℓ ^ 2) :=
    FieldTrace.summable_exp_neg_mul_latticeNormSq (by positivity)
  have hmaj : Summable fun ℓ : Fin d → ℤ =>
      Real.exp (a + A ^ 2 / (2 * b)) * Real.exp (-(b / 2) * latticeNorm ℓ ^ 2) :=
    hmaster.mul_left _
  refine hmaj.of_nonneg_of_le (fun ℓ => ?_) (fun ℓ => ?_)
  · have hu0 : (0 : ℝ) ≤ latticeBracket (d := d) ℓ :=
      mixedBracket_nonneg ℓ (0 : EuclideanSpace ℝ (Fin 0))
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hu0 p))
      (Real.exp_pos _).le
  · have hL0 : (0 : ℝ) ≤ latticeNorm ℓ := latticeNorm_nonneg ℓ
    have hu1 : (1 : ℝ) ≤ latticeBracket (d := d) ℓ :=
      one_le_mixedBracket ℓ (0 : EuclideanSpace ℝ (Fin 0))
    have hu0 : (0 : ℝ) ≤ latticeBracket (d := d) ℓ := le_trans zero_le_one hu1
    -- `⟨ℓ⟩ = √(1+|ℓ|²) ≤ 1 + |ℓ|`
    have huL : latticeBracket (d := d) ℓ ≤ 1 + latticeNorm ℓ := by
      rw [latticeBracket_eq_sqrt]
      have hsq : 1 + latticeNorm ℓ ^ 2 ≤ (1 + latticeNorm ℓ) ^ 2 := by nlinarith
      calc Real.sqrt (1 + latticeNorm ℓ ^ 2) ≤ Real.sqrt ((1 + latticeNorm ℓ) ^ 2) :=
            Real.sqrt_le_sqrt hsq
        _ = 1 + latticeNorm ℓ := Real.sqrt_sq (by linarith)
    -- `⟨ℓ⟩^s ≤ ⟨ℓ⟩`
    have hus : latticeBracket (d := d) ℓ ^ s ≤ latticeBracket (d := d) ℓ := by
      have h := Real.rpow_le_rpow_of_exponent_le hu1 hs1
      rwa [Real.rpow_one] at h
    have h1 : Real.exp (a * latticeBracket (d := d) ℓ ^ s)
        ≤ Real.exp (a * (1 + latticeNorm ℓ)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_trans hus huL) ha)
    -- `⟨ℓ⟩^p ≤ (1+|ℓ|)^{|p|} ≤ e^{|p||ℓ|}`
    have h2 : latticeBracket (d := d) ℓ ^ p ≤ Real.exp (|p| * latticeNorm ℓ) := by
      have hb1 : latticeBracket (d := d) ℓ ^ p ≤ latticeBracket (d := d) ℓ ^ |p| :=
        Real.rpow_le_rpow_of_exponent_le hu1 (le_abs_self p)
      have hb2 : latticeBracket (d := d) ℓ ^ |p| ≤ (1 + latticeNorm ℓ) ^ |p| :=
        Real.rpow_le_rpow hu0 huL (abs_nonneg p)
      have hb3 : (1 + latticeNorm ℓ) ^ |p| ≤ Real.exp (latticeNorm ℓ) ^ |p| := by
        refine Real.rpow_le_rpow (by linarith) ?_ (abs_nonneg p)
        have := Real.add_one_le_exp (latticeNorm ℓ)
        linarith
      have hb4 : Real.exp (latticeNorm ℓ) ^ |p| = Real.exp (|p| * latticeNorm ℓ) := by
        rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_comm]
      calc latticeBracket (d := d) ℓ ^ p ≤ latticeBracket (d := d) ℓ ^ |p| := hb1
        _ ≤ (1 + latticeNorm ℓ) ^ |p| := hb2
        _ ≤ Real.exp (latticeNorm ℓ) ^ |p| := hb3
        _ = Real.exp (|p| * latticeNorm ℓ) := hb4
    -- the completed square `A|ℓ| - b|ℓ|² ≤ A²/(2b) - (b/2)|ℓ|²`
    have hcs : A * latticeNorm ℓ - b * latticeNorm ℓ ^ 2
        ≤ A ^ 2 / (2 * b) - (b / 2) * latticeNorm ℓ ^ 2 := by
      rw [← sub_nonneg]
      have heq : A ^ 2 / (2 * b) - (b / 2) * latticeNorm ℓ ^ 2
            - (A * latticeNorm ℓ - b * latticeNorm ℓ ^ 2)
          = (A - b * latticeNorm ℓ) ^ 2 / (2 * b) := by field_simp; ring
      rw [heq]
      positivity
    calc Real.exp (a * latticeBracket (d := d) ℓ ^ s) * latticeBracket (d := d) ℓ ^ p
            * Real.exp (-b * latticeNorm ℓ ^ 2)
        ≤ Real.exp (a * (1 + latticeNorm ℓ)) * Real.exp (|p| * latticeNorm ℓ)
            * Real.exp (-b * latticeNorm ℓ ^ 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          exact mul_le_mul h1 h2 (Real.rpow_nonneg hu0 p) (Real.exp_pos _).le
      _ = Real.exp (a + (A * latticeNorm ℓ - b * latticeNorm ℓ ^ 2)) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          rw [hA]
          ring
      _ ≤ Real.exp (a + (A ^ 2 / (2 * b) - (b / 2) * latticeNorm ℓ ^ 2)) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (a + A ^ 2 / (2 * b)) * Real.exp (-(b / 2) * latticeNorm ℓ ^ 2) := by
          rw [← Real.exp_add]
          congr 1
          ring

/-! ## `eq:P08-Xi` -/

/-- **`eq:P08-Xi`, Step 1 of `lem:P08-L2`.** The field weight is absolutely summable against the
full multiplier:

    ∑_{ℓ ∈ ℤ^d} B(t; ℓ, tℓ) ‖Ê_ε(t,ℓ)‖ < ∞,   B = sobolevGevreyWeight (σ+1) lam s,

i.e. `Ξ_ε(t) < ∞`.

The two hypotheses are the tex's two inputs, verbatim: `hE` is `ass:P08-W` as Step 1 uses it
(`|Ê_ε(t,ℓ)| ≤ C_W|ρ̂_ε(t,ℓ)|`), and `hρ` is the conclusion of `eq:P08-P04trace` =
`FieldTrace.densityTrace_bound` — a polynomial decay `(1+|ℓ|)^{-q}` times the **Gaussian**
`e^{-b|ℓ|²}` times a profile norm `M`. Only the Gaussian is used; `q ≥ 0` is allowed to be `0` and
the polynomial factor is discarded.

⚠️ **The constants here are `ε`- and `T`-dependent and that is legitimate** (`rem:P08-eps-dep`).
`b` is the Gaussian rate `cε²` of `eq:P08-P04trace` and `Cρ` is its `C_{ε,r,T}`; both degenerate as
`ε ↓ 0`, and no `ε`-uniform version of this statement is true, because at fixed `ε` the sum is
finite only through the Gaussian. `lem:P08-L2` licenses identities and appears in no constant of
`eq:P08-Csharp`.

Regime: every `d`, every `t` (no sign condition — `t` enters only through `⟨t⟩`, and the conclusion
is at the given `t`), every `σ ≥ 0`, `lam ≥ 0`, `0 ≤ s ≤ 1`, every `q ≥ 0`, every Gaussian rate
`b > 0`, and every field/density pair satisfying `hE`, `hρ`. **No lower bound on `σ`** (contrast
`lem:P07-field-l1`, which needs `d/2 < σ`) and **no `ℓ ≠ 0`**. -/
theorem summable_symbolBOnLine_mul_norm_field {σ lam s : ℝ} (hσ : 0 ≤ σ) (hlam : 0 ≤ lam)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {q b C_W Cρ M : ℝ} (hb : 0 < b) (hM : 0 ≤ M) (hC_W : 0 ≤ C_W)
    (hCρ : 0 ≤ Cρ) (hq : 0 ≤ q) (t : ℝ) (E : (Fin d → ℤ) → EuclideanSpace ℂ (Fin d))
    (ρ : (Fin d → ℤ) → ℂ)
    (hE : ∀ ℓ : Fin d → ℤ, ‖E ℓ‖ ≤ C_W * ‖ρ ℓ‖)
    (hρ : ∀ ℓ : Fin d → ℤ, ‖ρ ℓ‖
      ≤ Cρ * (1 + latticeNorm ℓ) ^ (-q) * Real.exp (-b * latticeNorm ℓ ^ 2) * M) :
    Summable fun ℓ : Fin d → ℤ =>
      sobolevGevreyWeight (σ + 1) lam s ℓ (t • latticeToEuclidean ℓ) * ‖E ℓ‖ := by
  have hJ1 : (1 : ℝ) ≤ Real.sqrt (1 + t ^ 2) := by
    have h := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + t ^ 2 by nlinarith [sq_nonneg t])
    simpa using h
  have hJ0 : (0 : ℝ) ≤ Real.sqrt (1 + t ^ 2) := Real.sqrt_nonneg _
  have hσ1 : (0 : ℝ) ≤ σ + 1 := by linarith
  have ha0 : (0 : ℝ) ≤ lam * Real.sqrt (1 + t ^ 2) ^ s :=
    mul_nonneg hlam (Real.rpow_nonneg hJ0 s)
  have hK0 : (0 : ℝ) ≤ C_W * Cρ * M * Real.sqrt (1 + t ^ 2) ^ (σ + 1) :=
    mul_nonneg (mul_nonneg (mul_nonneg hC_W hCρ) hM) (Real.rpow_nonneg hJ0 _)
  have hmaj : Summable fun ℓ : Fin d → ℤ =>
      C_W * Cρ * M * Real.sqrt (1 + t ^ 2) ^ (σ + 1)
        * (Real.exp (lam * Real.sqrt (1 + t ^ 2) ^ s * latticeBracket ℓ ^ s)
            * latticeBracket ℓ ^ (σ + 1) * Real.exp (-b * latticeNorm ℓ ^ 2)) :=
    (summable_gevrey_gaussian_lattice (d := d) ha0 hs1 hb).mul_left _
  refine hmaj.of_nonneg_of_le (fun ℓ => ?_) (fun ℓ => ?_)
  · exact mul_nonneg (sobolevGevreyWeight_nonneg _ _ _ _ _) (norm_nonneg _)
  · have hL0 : (0 : ℝ) ≤ latticeNorm ℓ := latticeNorm_nonneg ℓ
    have hu1 : (1 : ℝ) ≤ latticeBracket (d := d) ℓ :=
      one_le_mixedBracket ℓ (0 : EuclideanSpace ℝ (Fin 0))
    have hu0 : (0 : ℝ) ≤ latticeBracket (d := d) ℓ := le_trans zero_le_one hu1
    have hZ0 : (0 : ℝ) ≤ mixedBracket ℓ (t • latticeToEuclidean (d := d) ℓ) :=
      mixedBracket_nonneg _ _
    -- `⟨Z⟩ ≤ ⟨ℓ⟩⟨t⟩`, from `AnalysisBase`
    have hZle : mixedBracket ℓ (t • latticeToEuclidean (d := d) ℓ)
        ≤ latticeBracket ℓ * Real.sqrt (1 + t ^ 2) :=
      mixedBracket_onLine_le_latticeBracket_mul t ℓ
    -- the weight `B(t; ℓ, tℓ) = ⟨Z⟩^{σ+1}e^{λ⟨Z⟩^s}`, split off the `⟨t⟩` factors
    have hwt : sobolevGevreyWeight (σ + 1) lam s ℓ (t • latticeToEuclidean (d := d) ℓ)
        ≤ Real.sqrt (1 + t ^ 2) ^ (σ + 1)
            * (Real.exp (lam * Real.sqrt (1 + t ^ 2) ^ s * latticeBracket ℓ ^ s)
              * latticeBracket ℓ ^ (σ + 1)) := by
      have hpow : mixedBracket ℓ (t • latticeToEuclidean (d := d) ℓ) ^ (σ + 1)
          ≤ latticeBracket ℓ ^ (σ + 1) * Real.sqrt (1 + t ^ 2) ^ (σ + 1) := by
        calc mixedBracket ℓ (t • latticeToEuclidean (d := d) ℓ) ^ (σ + 1)
            ≤ (latticeBracket ℓ * Real.sqrt (1 + t ^ 2)) ^ (σ + 1) :=
              Real.rpow_le_rpow hZ0 hZle hσ1
          _ = latticeBracket ℓ ^ (σ + 1) * Real.sqrt (1 + t ^ 2) ^ (σ + 1) :=
              Real.mul_rpow hu0 hJ0
      have hexp : Real.exp (lam * mixedBracket ℓ (t • latticeToEuclidean (d := d) ℓ) ^ s)
          ≤ Real.exp (lam * Real.sqrt (1 + t ^ 2) ^ s * latticeBracket ℓ ^ s) := by
        refine Real.exp_le_exp.mpr ?_
        have hzs : mixedBracket ℓ (t • latticeToEuclidean (d := d) ℓ) ^ s
            ≤ latticeBracket ℓ ^ s * Real.sqrt (1 + t ^ 2) ^ s := by
          calc mixedBracket ℓ (t • latticeToEuclidean (d := d) ℓ) ^ s
              ≤ (latticeBracket ℓ * Real.sqrt (1 + t ^ 2)) ^ s :=
                Real.rpow_le_rpow hZ0 hZle hs0
            _ = latticeBracket ℓ ^ s * Real.sqrt (1 + t ^ 2) ^ s := Real.mul_rpow hu0 hJ0
        nlinarith [Real.rpow_nonneg hu0 s, Real.rpow_nonneg hJ0 s,
          Real.rpow_nonneg hZ0 s]
      rw [sobolevGevreyWeight]
      calc mixedBracket ℓ (t • latticeToEuclidean (d := d) ℓ) ^ (σ + 1)
              * Real.exp (lam * mixedBracket ℓ (t • latticeToEuclidean (d := d) ℓ) ^ s)
          ≤ latticeBracket ℓ ^ (σ + 1) * Real.sqrt (1 + t ^ 2) ^ (σ + 1)
              * Real.exp (lam * Real.sqrt (1 + t ^ 2) ^ s * latticeBracket ℓ ^ s) :=
            mul_le_mul hpow hexp (Real.exp_pos _).le
              (by positivity)
        _ = Real.sqrt (1 + t ^ 2) ^ (σ + 1)
              * (Real.exp (lam * Real.sqrt (1 + t ^ 2) ^ s * latticeBracket ℓ ^ s)
                * latticeBracket ℓ ^ (σ + 1)) := by ring
    -- the field, with the polynomial factor of `eq:P08-P04trace` discarded
    have hone : (1 + latticeNorm ℓ) ^ (-q) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    have hfield : ‖E ℓ‖ ≤ C_W * Cρ * M * Real.exp (-b * latticeNorm ℓ ^ 2) := by
      have h1 : ‖ρ ℓ‖ ≤ Cρ * Real.exp (-b * latticeNorm ℓ ^ 2) * M := by
        refine le_trans (hρ ℓ) ?_
        have h2 : Cρ * (1 + latticeNorm ℓ) ^ (-q) ≤ Cρ * 1 :=
          mul_le_mul_of_nonneg_left hone hCρ
        have h3 : Cρ * (1 + latticeNorm ℓ) ^ (-q) * Real.exp (-b * latticeNorm ℓ ^ 2)
            ≤ Cρ * Real.exp (-b * latticeNorm ℓ ^ 2) := by
          nlinarith [(Real.exp_pos (-b * latticeNorm ℓ ^ 2)).le]
        exact mul_le_mul_of_nonneg_right h3 hM
      calc ‖E ℓ‖ ≤ C_W * ‖ρ ℓ‖ := hE ℓ
        _ ≤ C_W * (Cρ * Real.exp (-b * latticeNorm ℓ ^ 2) * M) :=
            mul_le_mul_of_nonneg_left h1 hC_W
        _ = C_W * Cρ * M * Real.exp (-b * latticeNorm ℓ ^ 2) := by ring
    calc sobolevGevreyWeight (σ + 1) lam s ℓ (t • latticeToEuclidean (d := d) ℓ) * ‖E ℓ‖
        ≤ Real.sqrt (1 + t ^ 2) ^ (σ + 1)
              * (Real.exp (lam * Real.sqrt (1 + t ^ 2) ^ s * latticeBracket ℓ ^ s)
                * latticeBracket ℓ ^ (σ + 1))
            * (C_W * Cρ * M * Real.exp (-b * latticeNorm ℓ ^ 2)) :=
          mul_le_mul hwt hfield (norm_nonneg _) (by positivity)
      _ = C_W * Cρ * M * Real.sqrt (1 + t ^ 2) ^ (σ + 1)
            * (Real.exp (lam * Real.sqrt (1 + t ^ 2) ^ s * latticeBracket ℓ ^ s)
              * latticeBracket ℓ ^ (σ + 1) * Real.exp (-b * latticeNorm ℓ ^ 2)) := by ring

/-- **`eq:P08-Xi` with `eq:P08-P04trace` discharged.** The same conclusion as
`summable_symbolBOnLine_mul_norm_field`, with the density-trace hypothesis obtained from
`FieldTrace.densityTrace_bound` (`= eq:P08-P04trace`) instead of assumed — the resolution of the
citation the blueprint's Step 1 makes.

`q : ℕ` and `d < 2q` are `densityTrace_bound`'s own hypotheses (its Sobolev sup-embedding needs a
supercritical order); the Gaussian rate `c > 0` and the constant `C_{ε,q,T}` are the ones it
produces, and neither appears in the conclusion. `‖f_ε(t)‖_{L²} ≤ ‖B f_ε(t)‖_{L²} ≤ 𝖤(t)` is the
tex's remaining step and is *not* taken here: `mixedL2Norm a` is exactly the source's
`‖f_ε(t)‖_{L²_{z,v}}` and stands in the hypothesis list as the finiteness `MixedCoeffL2 a`, which is
all that Step 1 spends.

Regime: every `d`, `ε > 0`, `q` with `d < 2q`, `T`, every `t ∈ [0,T]`, every `σ ≥ 0`, `lam ≥ 0`,
`0 ≤ s ≤ 1`, `C_W ≥ 0`, every `L²` coefficient field `a` and every field family dominated by
`C_W` times its density trace. -/
theorem summable_symbolBOnLine_mul_norm_densityTrace {σ lam s : ℝ} (hσ : 0 ≤ σ) (hlam : 0 ≤ lam)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {ε : ℝ} (hε : 0 < ε) (q : ℕ) (hq : d < 2 * q) (T : ℝ)
    {C_W : ℝ} (hC_W : 0 ≤ C_W) (a : FieldTrace.MixedCoeffField d d)
    (hmeas : ∀ k : PeriodicBox.LatticeVec d, AEStronglyMeasurable (a k)
      (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (ha : FieldTrace.MixedCoeffL2 a) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T)
    (E : (Fin d → ℤ) → EuclideanSpace ℂ (Fin d))
    (hE : ∀ ℓ : Fin d → ℤ, ‖E ℓ‖ ≤ C_W * ‖FieldTrace.densityTrace ε a t ℓ‖) :
    Summable fun ℓ : Fin d → ℤ =>
      sobolevGevreyWeight (σ + 1) lam s ℓ (t • latticeToEuclidean ℓ) * ‖E ℓ‖ := by
  obtain ⟨C, hC, c, hc, htrace⟩ := FieldTrace.densityTrace_bound (ε := ε) q hε hq T
  refine summable_symbolBOnLine_mul_norm_field (d := d) hσ hlam hs0 hs1
    (b := c * ε ^ 2) (M := FieldTrace.mixedL2Norm a) (Cρ := C) (q := (q : ℝ))
    (by positivity) (FieldTrace.mixedL2Norm_nonneg a) hC_W hC.le (Nat.cast_nonneg q) t E
    (FieldTrace.densityTrace ε a t) hE (fun ℓ => ?_)
  have h := htrace a hmeas ha t ht ℓ
  calc ‖FieldTrace.densityTrace ε a t ℓ‖
      ≤ C * (1 + latticeNorm ℓ) ^ (-(q : ℝ))
          * Real.exp (-(c * ε ^ 2) * latticeNorm ℓ ^ 2) * FieldTrace.mixedL2Norm a := h
    _ = C * (1 + latticeNorm ℓ) ^ (-(q : ℝ))
          * Real.exp (-(c * ε ^ 2) * latticeNorm ℓ ^ 2) * FieldTrace.mixedL2Norm a := rfl

end

end LandauDamping.Nonlinear
