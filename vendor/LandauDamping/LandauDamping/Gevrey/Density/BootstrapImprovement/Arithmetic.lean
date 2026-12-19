/-
# The density bootstrap constant and the two closing arithmetics — P13 item 8 and the `[0,∞]` core

Packet P13 (`IntakeTex/P13_density_bootstrap_improvement_pedantic.tex`), `def:P13-KRho` and the
arithmetic half of `thm:P13-main` / `cor:P13-verbatim`.

Three declarations of substance:

* `KRho` (`def:P13-KRho`, `eq:P13-KRho`) — `K_Ρ := max(1, 2(1+C_res)C_in)`, together with its
  three positivity facts;
* `improvement_arith` — the absorption route: from `eq:P12-assembly`, a bound on `Ener_ε` alone,
  and the smallness `eq:P13-eps0`, conclude `N ≤ ofReal(4(1+C_res)C_in ε₀)`;
* `improvement_arith_singleK` — the substitution route: from `eq:P12-assembly` and bootstrap
  bounds on *both* factors, conclude `N ≤ ofReal(2Kε₀)`.

## Why the two arithmetics are separate, and why the second uses no closure lemma

`rem:P13-no-rho-hyp`.  `improvement_arith` absorbs the self-referential term `μ·N` into the left
side and therefore never needs an a priori bound on `N` itself — which is exactly what lets
`K_Ρ` be fixed before `K_Ener` is known (`DEC-P09-twoK`).  `improvement_arith_singleK` instead
substitutes bootstrap bounds for *both* factors of the product `N·Ener_ε`, which is legitimate
because the product has homogeneity `(1,1)` and so produces `K²ε₀²` against a target `Kε₀`; it
uses **no** closure lemma at all, and that absence is the content of `rem:P13-no-rho-hyp`.

## Everything here is scalar

No integral, no Fourier transform, no `ε`.  The only Landau-damping content is the *names* of the
constants; the statements are about a real `Ener` and an extended-nonnegative `N` and would read
the same for any bootstrap.  The `ℝ≥0∞` closure step is the landed
`Density.le_two_mul_of_le_add_half` (`Assembly.lean:251`); the real-valued sibling of that step,
which the source labels `lem:P13-closure`, is `AnalysisBase.LinearClosure.linear_closure`.

## Regime

`1 ≤ K_Ener` (resp. `1 ≤ K`), `0 ≤ ε₀`, `0 ≤ Ener`, `0 ≤ C_res`, `0 ≤ C_in`, `0 < C_nl`,
`0 ≤ C_HL`.  Strict positivity of `C_nl` is what makes the denominator of `eq:P13-eps0` strictly
positive, so — unlike P09's `energy_improvement` — there is no `1/0 = 0` branch to handle.
-/
import Mathlib
import LandauDamping.Gevrey.Density.Assembly

open MeasureTheory
open FieldTrace
open Geometry
open PeriodicBox
open scoped ENNReal

namespace LandauDamping.Density

variable {d : ℕ}

/-! ## Item 8 — `def:P13-KRho` -/

/-- **`def:P13-KRho` (`eq:P13-KRho`).**  The density-side bootstrap constant

`K_Ρ := max(1, 2(1+C_res)·C_in)`.

**Dependency ledger (`rem:P13-quantifiers`).**  Its arguments are `d, P, C_R, gamma` and nothing
else: no `C_HL`, no `C_nl`, no `K_Ener`, no `ε₀`, no `T`, no `ε`.  That is mechanically visible in
the signature, and it is the whole point of `DEC-P09-twoK` — `K_Ρ` is fixed *before* `K_Ener` is
chosen, and there is no optimization here, `K_Ρ` is simply this number. -/
noncomputable def KRho (d : ℕ) (P : LDParameters d) (C_R gamma : ℝ) : ℝ :=
  max 1 (2 * (1 + Volterra.Resolvent.Cres P C_R gamma) * Cin d (Nat.floor P.m) P)

/-- `1 ≤ K_Ρ`, by construction.  The source's `K ≥ 1` normalization
(`def:P01-bootstrap-interval`) is built into `eq:P13-KRho`'s `max`, so it is a theorem here and
not a hypothesis. -/
theorem one_le_KRho (d : ℕ) (P : LDParameters d) (C_R gamma : ℝ) :
    1 ≤ KRho d P C_R gamma := le_max_left _ _

/-- `0 < K_Ρ`. -/
theorem KRho_pos (d : ℕ) (P : LDParameters d) (C_R gamma : ℝ) : 0 < KRho d P C_R gamma :=
  lt_of_lt_of_le zero_lt_one (one_le_KRho d P C_R gamma)

/-- The half of `eq:P13-KRho` that `thm:P13-main` and `cor:P13-verbatim` actually spend:
`2(1+C_res)·C_in ≤ K_Ρ`.

It needs no hypothesis at all — `le_max_right` — because the `max` in `eq:P13-KRho` is taken with
the constant itself, not with a bound on it. -/
theorem two_mul_one_add_Cres_mul_Cin_le_KRho (d : ℕ) (P : LDParameters d) (C_R gamma : ℝ) :
    2 * (1 + Volterra.Resolvent.Cres P C_R gamma) * Cin d (Nat.floor P.m) P
      ≤ KRho d P C_R gamma := le_max_right _ _

/-! ## The `[0,∞]` arithmetic of `thm:P13-main`: absorption -/

/-- **The `(H3)` arithmetic of `thm:P13-main`, in `[0,∞]`.**

From `eq:P12-assembly`

`N ≤ 2(1+C_res)·[C_in·ε₀ + (C_nl+C_HL)·N·Ener]`,

the *single* bootstrap hypothesis `Ener ≤ 4K_Ener·ε₀` (`eq:P13-Enerboot`), the smallness
`ε₀ ≤ [16K_Ener(1+C_res)(C_nl+C_HL)]⁻¹` (`eq:P13-eps0`) and finiteness `N ≠ ⊤`, conclude

`N ≤ 4(1+C_res)·C_in·ε₀`.

**No hypothesis on `N` is used beyond `N ≠ ⊤`** — that is `rem:P13-no-rho-hyp`, and it is what
lets the resulting constant be fixed independently of `K_Ener`.  The multiplicative coefficient
`μ = 2(1+C_res)(C_nl+C_HL)·Ener` is at most `1/2` exactly at the displayed threshold (the
source's machine-checked residual S2), and the absorption `N ≤ ρ + N/2 ⟹ N ≤ 2ρ` is the landed
`le_two_mul_of_le_add_half`, whose `hfin` is `rem:P11-finiteness-flat`'s hypothesis.

`0 < C_nl` makes the denominator of `eq:P13-eps0` strictly positive, so the division form is safe
and no `1/0 = 0` branch arises. -/
theorem improvement_arith {cres cin cnl chl K_Ener eps0 Ener : ℝ} {N : ℝ≥0∞}
    (hcres : 0 ≤ cres) (_hcin : 0 ≤ cin) (hcnl : 0 < cnl) (hchl : 0 ≤ chl)
    (hKE : 1 ≤ K_Ener) (_heps00 : 0 ≤ eps0) (_hEner0 : 0 ≤ Ener)
    (hEnerBoot : Ener ≤ 4 * K_Ener * eps0)
    (heps0 : eps0 ≤ 1 / (16 * K_Ener * (1 + cres) * (cnl + chl)))
    (hfin : N ≠ ⊤)
    (hmain : N ≤ ENNReal.ofReal (2 * (1 + cres))
      * (ENNReal.ofReal (cin * eps0) + ENNReal.ofReal (cnl + chl) * N * ENNReal.ofReal Ener)) :
    N ≤ ENNReal.ofReal (4 * (1 + cres) * cin * eps0) := by
  have hA : (0 : ℝ) ≤ 2 * (1 + cres) := by linarith
  have hB : (0 : ℝ) ≤ cnl + chl := by linarith
  have hAB : (0 : ℝ) ≤ 2 * (1 + cres) * (cnl + chl) := mul_nonneg hA hB
  -- `eq:P13-eps0` is exactly the threshold `μ ≤ 1/2` (the source's residual S2)
  have hden : (0 : ℝ) < 16 * K_Ener * (1 + cres) * (cnl + chl) :=
    mul_pos (mul_pos (by linarith : (0 : ℝ) < 16 * K_Ener) (by linarith : (0 : ℝ) < 1 + cres))
      (by linarith : (0 : ℝ) < cnl + chl)
  have hprod : eps0 * (16 * K_Ener * (1 + cres) * (cnl + chl)) ≤ 1 :=
    (le_div_iff₀ hden).mp heps0
  have hmuR : 2 * (1 + cres) * (cnl + chl) * Ener ≤ 1 / 2 := by
    have hscale := mul_le_mul_of_nonneg_left hEnerBoot hAB
    linarith [hprod, hscale]
  have hmuE : ENNReal.ofReal (2 * (1 + cres)) * ENNReal.ofReal (cnl + chl)
      * ENNReal.ofReal Ener ≤ (2 : ℝ≥0∞)⁻¹ := by
    have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = (2 : ℝ≥0∞)⁻¹ := by simp
    rw [← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_mul hAB, ← hhalf]
    exact ENNReal.ofReal_le_ofReal hmuR
  -- the self-referential term is at most half of the left-hand side
  have hhalfN : ENNReal.ofReal (2 * (1 + cres)) * ENNReal.ofReal (cnl + chl)
      * ENNReal.ofReal Ener * N ≤ N / 2 := by
    calc ENNReal.ofReal (2 * (1 + cres)) * ENNReal.ofReal (cnl + chl) * ENNReal.ofReal Ener * N
        ≤ (2 : ℝ≥0∞)⁻¹ * N := by gcongr
      _ = N / 2 := (ENNReal.div_eq_inv_mul).symm
  have hstep : N ≤ ENNReal.ofReal (2 * (1 + cres)) * ENNReal.ofReal (cin * eps0) + N / 2 := by
    refine hmain.trans ?_
    calc ENNReal.ofReal (2 * (1 + cres))
            * (ENNReal.ofReal (cin * eps0)
                + ENNReal.ofReal (cnl + chl) * N * ENNReal.ofReal Ener)
        = ENNReal.ofReal (2 * (1 + cres)) * ENNReal.ofReal (cin * eps0)
            + ENNReal.ofReal (2 * (1 + cres)) * ENNReal.ofReal (cnl + chl)
                * ENNReal.ofReal Ener * N := by ring
      _ ≤ ENNReal.ofReal (2 * (1 + cres)) * ENNReal.ofReal (cin * eps0) + N / 2 := by
          gcongr
  have htwo : (2 : ℝ≥0∞) * (ENNReal.ofReal (2 * (1 + cres)) * ENNReal.ofReal (cin * eps0))
      = ENNReal.ofReal (4 * (1 + cres) * cin * eps0) := by
    rw [← ENNReal.ofReal_mul hA,
      show (4 : ℝ) * (1 + cres) * cin * eps0 = 2 * (2 * (1 + cres) * (cin * eps0)) by ring,
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  exact (le_two_mul_of_le_add_half hfin hstep).trans_eq htwo

/-! ## The `[0,∞]` arithmetic of `cor:P13-verbatim`: substitution, with no closure lemma -/

/-- **The arithmetic of `cor:P13-verbatim`, in `[0,∞]`.**

From `eq:P12-assembly`, bootstrap bounds on *both* factors of the product `N·Ener`
(`eq:P13-boot-single`), the normalization `2(1+C_res)C_in ≤ K` and the smallness
`ε₀ ≤ [32K(1+C_res)(C_nl+C_HL)]⁻¹` (`eq:P13-eps0-single`), conclude `N ≤ 2Kε₀`.

**No closure lemma is used, and no finiteness hypothesis is needed** — `rem:P13-no-rho-hyp`'s
point.  Substituting both bounds turns the nonlinear term into `32K²(1+C_res)(C_nl+C_HL)ε₀²`,
which the smallness bounds by `Kε₀`; the initial term is `≤ Kε₀` by the normalization; the two add
to `2Kε₀`. -/
theorem improvement_arith_singleK {cres cin cnl chl K eps0 Ener : ℝ} {N : ℝ≥0∞}
    (hcres : 0 ≤ cres) (hcin : 0 ≤ cin) (hcnl : 0 < cnl) (hchl : 0 ≤ chl)
    (hK1 : 1 ≤ K) (heps00 : 0 ≤ eps0) (hEner0 : 0 ≤ Ener)
    (hKRho : 2 * (1 + cres) * cin ≤ K)
    (hRhoBoot : N ≤ ENNReal.ofReal (4 * K * eps0))
    (hEnerBoot : Ener ≤ 4 * K * eps0)
    (heps0 : eps0 ≤ 1 / (32 * K * (1 + cres) * (cnl + chl)))
    (hmain : N ≤ ENNReal.ofReal (2 * (1 + cres))
      * (ENNReal.ofReal (cin * eps0) + ENNReal.ofReal (cnl + chl) * N * ENNReal.ofReal Ener)) :
    N ≤ ENNReal.ofReal (2 * K * eps0) := by
  have hA : (0 : ℝ) ≤ 2 * (1 + cres) := by linarith
  have hB : (0 : ℝ) ≤ cnl + chl := by linarith
  have hX : (0 : ℝ) ≤ 4 * K * eps0 := by nlinarith
  have hden : (0 : ℝ) < 32 * K * (1 + cres) * (cnl + chl) :=
    mul_pos (mul_pos (by linarith : (0 : ℝ) < 32 * K) (by linarith : (0 : ℝ) < 1 + cres))
      (by linarith : (0 : ℝ) < cnl + chl)
  have hprod : eps0 * (32 * K * (1 + cres) * (cnl + chl)) ≤ 1 :=
    (le_div_iff₀ hden).mp heps0
  -- the real inequality both summands are measured against
  have hreal : 2 * (1 + cres) * (cin * eps0)
      + 2 * (1 + cres) * ((cnl + chl) * ((4 * K * eps0) * (4 * K * eps0))) ≤ 2 * K * eps0 := by
    have h1 : 2 * (1 + cres) * cin * eps0 ≤ K * eps0 :=
      mul_le_mul_of_nonneg_right hKRho heps00
    have hKe : (0 : ℝ) ≤ K * eps0 := mul_nonneg (by linarith) heps00
    have h2 : 2 * (1 + cres) * ((cnl + chl) * ((4 * K * eps0) * (4 * K * eps0))) ≤ K * eps0 := by
      linarith [mul_le_mul_of_nonneg_left hprod hKe]
    linarith
  -- substitute both bootstrap bounds into the (monotone) product
  have hsub : ENNReal.ofReal (2 * (1 + cres))
        * (ENNReal.ofReal (cin * eps0) + ENNReal.ofReal (cnl + chl) * N * ENNReal.ofReal Ener)
      ≤ ENNReal.ofReal (2 * (1 + cres))
        * (ENNReal.ofReal (cin * eps0)
          + ENNReal.ofReal (cnl + chl) * ENNReal.ofReal (4 * K * eps0)
              * ENNReal.ofReal (4 * K * eps0)) := by
    gcongr
  have hn1 : (0 : ℝ) ≤ 2 * (1 + cres) * (cin * eps0) := mul_nonneg hA (mul_nonneg hcin heps00)
  have hn2 : (0 : ℝ)
      ≤ 2 * (1 + cres) * ((cnl + chl) * ((4 * K * eps0) * (4 * K * eps0))) :=
    mul_nonneg hA (mul_nonneg hB (mul_nonneg hX hX))
  have hcollapse : ENNReal.ofReal (2 * (1 + cres) * (cin * eps0)
        + 2 * (1 + cres) * ((cnl + chl) * ((4 * K * eps0) * (4 * K * eps0))))
      = ENNReal.ofReal (2 * (1 + cres))
        * (ENNReal.ofReal (cin * eps0)
          + ENNReal.ofReal (cnl + chl) * ENNReal.ofReal (4 * K * eps0)
              * ENNReal.ofReal (4 * K * eps0)) := by
    rw [ENNReal.ofReal_add hn1 hn2, ENNReal.ofReal_mul hA,
      ENNReal.ofReal_mul hA, ENNReal.ofReal_mul hB, ENNReal.ofReal_mul hX]
    ring
  exact (hmain.trans hsub).trans (hcollapse.symm.trans_le (ENNReal.ofReal_le_ofReal hreal))

end LandauDamping.Density
