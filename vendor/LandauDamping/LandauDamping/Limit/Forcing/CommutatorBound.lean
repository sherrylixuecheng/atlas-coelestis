import LandauDamping.Limit.Forcing.Commutator
import LandauDamping.Limit.CauchyRepair.Symbol
import LandauDamping.Gevrey.Nonlinear.Regions

/-!
# P21 Part B, branch (β) — the pointwise commutator majorant at the Gevrey symbol `B`

`Limit/Forcing/Commutator.lean` (Bβ1–Bβ5) reduced the nonlinear pairing to the commutator
coefficient `Ĉ_B[w] = commCoeffW (symbolB P t) t E w` **exactly**, with no inequality spent. This
module bounds a single lattice term of that `tsum`, pointwise in `(k, η)` and termwise in `ℓ`, in
each of the two frequency regions of `eq:P08-regions`, and then in both at once.

Throughout, at the P08 commutator geometry `X = Y + Z`,

    X = (k, η),   Z = (ℓ, t·ℓ),   Y = X − Z = (k − ℓ, η − t·ℓ),

so `⟨Z⟩` is a **pure lattice factor** (it is `≤ √2⟨t⟩⟨ℓ⟩`) and `⟨Y⟩` is the frequency of the
shifted datum. The two regions are the source's own, and they are complementary:

    Region II (high–low):  ⟨Z⟩ ≤ (1/8)⟨Y⟩      — the mode shift is small; `Bβ6` below
    Region I  (low–high):  ⟨Y⟩ ≤ 8⟨Z⟩          — its complement;         `Bβ7` below

## What each region costs, and why the two answers look different

* **Region II** is where the landed symbol commutator core applies:
  `LandauDamping.abs_symbolB_sub_commutator_le` (`Gevrey/Commutator/FieldBridge.lean:164`,
  `lem:B-core` = `lem:P08-core`) bounds `|B(X) − B(Y)|` by
  `C_{s,σ}⟨Z⟩(λ/⟨Y⟩^{1−s} + 1/⟨Y⟩)e^{c₀λ⟨Z⟩^s}B(Y)` with `c₀ = s·8^{s−1}`. Multiplying by the
  streaming symbol (`Limit.norm_dtSymbol_le`, `‖p_j‖ ≤ (1+|t|)⟨X⟩`) and using the region's own
  bracket comparison `⟨X⟩ ≤ (9/8)⟨Y⟩` (`CylinderFourier.regionII_mixedBracket_bounds`,
  `eq:P08-regionII-brackets`) collapses the two `⟨Y⟩`-powers into
  `⟨X⟩(λ/⟨Y⟩^{1−s} + 1/⟨Y⟩) ≤ (9/8)(λ⟨Y⟩^s + 1)`. **One derivative is lost on the `Y` side**, in
  the single summand `λ⟨Y⟩^s`: that summand is what becomes the dissipation term `𝖣(t)` of
  `eq:P08-main` downstream (via the symmetric split `lem:P08-split-s`), and the summand `1` is what
  becomes the energy term. Nothing on the `ℓ` side grows beyond `⟨Z⟩e^{c₀λ⟨Z⟩^s}`.

* **Region I** is the complement, where the core estimate's support hypothesis fails and there is
  no smallness to exploit. The bound there is the crude one and it is the right one: both symbols
  are positive, so `|B(X) − B(Y)| ≤ B(X) + B(Y)`, and the Gevrey triangle inequality
  `LandauDamping.symbolB_prod_le` (`lem:P07-split`/`eq:A-prodB`) absorbs the first summand into the
  second at the cost of a **pure lattice factor**,
  `B(X) ≤ 2^{(σ+1)/2}·B(Y)·e^{λ⟨Z⟩^s}·⟨Z⟩^{σ+1}`. The streaming symbol is then converted to the
  lattice side as well, by `⟨X⟩ ≤ ⟨Y⟩ + ⟨Z⟩ ≤ 9⟨Z⟩` (`eq:P08-regionI`). **No derivative is lost on
  the `Y` side at all** — the shifted datum appears as `B(Y)ŵ(Y)` and nothing else — and the entire
  price is paid in the `ℓ`-factor `⟨Z⟩^{σ+2}e^{λ⟨Z⟩^s}`, i.e. by the field's Gevrey-weighted
  density norm (`Limit.traceR`) and the `⟨ℓ⟩^{-2}` decay of `Ŵ`, which is where it belongs.

That asymmetry is the whole content of the region split: the region where the commutator is small
is the region where a derivative may be spent, and in the region where it is not small the
commutator is bounded by the symbol itself and paid for on the field side.

## The route this module takes in Region I differs from the source's — and it was the WRONG choice

⚠️ **REFUTED, 2026-08-29, by `Limit/Forcing/Region.lean` (`DEC-P21-region-dichotomy-unusable`).**
The paragraph below is kept because its measurements stand and because the reasoning is what a
later reader needs in order not to repeat it, but **its central claim is false and the route it
argues for is not the one the assembly uses.** Read the correction first.

**The correction.** The surplus this module says does not exist does exist, and the estimate that
spends it is the very one being cited. `lem:P08-T2`'s `⟨ℓ⟩^q` is the **Cauchy–Schwarz weight for
the lattice sum**, not the pairing weight, and it is paid out of the shifted datum's *bare* Gevrey
factor `e^{λ⟨Y⟩^s}ŵ(Y)`, which on this carrier still has `σ + 1` unused polynomial powers
(`Limit.l1L2Norm_gevreyMul_zero_le` is exactly that payment). The argument below conflates the two
weights, concludes from the pairing weight that the source's route is unavailable, and is wrong on
that account. The consequence is not cosmetic: absorbing through `symbolB_prod_le` puts `B(t; Z)`
wholly on the lattice side at polynomial order `σ + 2`, while `Limit.traceR` carries only `σ + 1`,
so the `⟨t⟩^{−κ}` refund of `lem:P08-Zlower` — the packet's only source of time decay — is
overdrawn and `GlobalData09.forcingPre` becomes unattainable **at any constant**. `Region.lean`
therefore re-derives Region I along the **source's own** route
(`Nonlinear.regionI_sobolevGevreyWeight_le` + `lem:P08-T2`), inside
`Limit.norm_commCoeff_symbolB_term_le_three`. The three declarations of this module that only the
refuted route produces — `abs_symbolB_sub_le_lowHigh`,
`norm_commCoeff_symbolB_lattice_term_le_lowHigh` and
`norm_commCoeff_symbolB_lattice_term_le_dichotomy` — are correct as stated and have **no consumer
in the tree**. Region II's sharp form `norm_commCoeff_symbolB_lattice_term_le` is unaffected and
*is* what the assembly consumes.

**The refuted paragraph, kept verbatim.** `lem:P08-T2`'s proof absorbs `B(X)` the other way, by
`B(X) ≤ 9^{σ+1}e^{λ⟨Y⟩^s}B(Z)` (`lem:P08-regionI`), which puts the Gevrey growth on the *datum*
side and then pays for it out of the surplus `κ = σ − q` of Sobolev weight that P08's trilinear
estimates carry. *There is no such surplus on this carrier*: the outer weight of `eq:P08-main` on
the coefficient carrier *is* `B`, with no separate `⟨∇⟩^q`, so the source's route would leave an
unabsorbed `⟨Y⟩`-power. Absorbing through `symbolB_prod_le` instead keeps the datum factor exactly
`B(Y)ŵ(Y)`, needs no region hypothesis for that step, and improves the constant from `9^{σ+1}` to
`2^{(σ+1)/2}`. The two agree on the shape of the `ℓ`-factor, `e^{λ⟨Z⟩^s}⟨Z⟩^{σ+1}`, which is
`B(t; Z)` in either spelling. — Of these, only the last sentence and the constant comparison
survive the refutation; the middle claim, italicized above, is the false one.

## What was checked, and how

The two majorants were checked numerically before they were stated, on 300 000 random
configurations `(s, σ, λ, t, ⟨X⟩, ⟨Y⟩, ⟨Z⟩)` with `⟨X⟩` ranging over the whole geometrically
admissible interval `[|⟨Y⟩−⟨Z⟩|, ⟨Y⟩+⟨Z⟩]`: zero violations in either region, and the Region-II
constant `9/8` is *sharp* for this argument (worst-case slack `3·10⁻⁴` in the log). `estimate-lint`
was not used, for the reason the blueprint's own §0 gives: neither of these is an estimate chain in
its vocabulary, and `TOOL-estimate-lint-bracket` records two of its rules as false under this
project's bracket convention.

## Interval and regime

Every real `t`, with **no sign condition** — the `t`-dependence is carried as `1 + |t|`, inherited
from `Limit.norm_dtSymbol_le` (planner finding M1, where the source writes `⟨t⟩`). Every `d`, every
`k, ℓ, η`, every field coefficient `E` and every coefficient field `w`; no summability, since these
are single terms of the lattice series. The parameter side conditions (`0 ≤ σ`, `0 < s ≤ 1`,
`0 ≤ λ(t)`) are **derived** from the `LDParameters` hierarchy, never assumed. All powers are
`Real.rpow`.

## Source

`IntakeTex/P08_energy_nonlinear_commutator_pedantic.tex`: `eq:P08-XYZ`, `eq:P08-regions`,
`lem:P08-T4`'s pointwise step (Region II), `lem:P08-T2`/`lem:P08-T3`'s pointwise steps (Region I).

**Provenance correction, recorded here because it changes an `alignment:` row.** The blueprint
(`_formalization/p21_p08_carrier_bridge.blueprint.md` §7, item Bβ7) cites the complement region as
`lem:P08-V`/`lem:P08-S`. Those labels were resolved against the tex and they are **different
lemmas** — `lem:P08-V` (line 1979) is the velocity-moment commutator `𝒱_α` and `lem:P08-S`
(line 2031) the two regularizer-mismatch terms `𝒮^out_α`, `𝒮^in_α`; neither is region-split and
neither concerns `|B(X) − B(Y)|`. The complement region `⟨Y⟩ ≤ 8⟨Z⟩` is `eq:P08-regions`' Region I,
whose two estimates are `lem:P08-T2` and `lem:P08-T3`. The rows below cite those.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MultiIndex PeriodicBox

noncomputable section

variable {d : ℕ}

/-! ## The two region constants -/

/-- **The Region-II (high–low) commutator constant.** `(9/8)·C_{s,σ}`, where
`C_{s,σ} = profileDerivConst s σ = (9/8)^{σ+1}·max(s, σ+1)` is the constant of the landed symbol
commutator core `lem:B-core`. The extra `9/8` is the region's bracket comparison
`⟨X⟩ ≤ (9/8)⟨Y⟩`, spent once, on the streaming symbol.

Depends on `(s, σ)` alone: not on `t`, not on `d`, not on the field, not on `λ`. -/
def commSymbolBConst (P : LDParameters d) : ℝ := (9 / 8 : ℝ) * profileDerivConst P.s P.sigma

theorem commSymbolBConst_pos (P : LDParameters d) : 0 < commSymbolBConst P := by
  have h := Nonlinear.profileDerivConst_pos (s := P.s) (σ := P.sigma) (s_pos P) (sigma_nonneg P)
  rw [commSymbolBConst]
  linarith

theorem commSymbolBConst_nonneg (P : LDParameters d) : 0 ≤ commSymbolBConst P :=
  (commSymbolBConst_pos P).le

/-- **The Region-I (low–high) commutator constant.** `9·(2^{(σ+1)/2} + 1)`: the `9` is
`⟨X⟩ ≤ 9⟨Z⟩` (`eq:P08-regionI`), spent on the streaming symbol, and `2^{(σ+1)/2} + 1` is the two
summands of `|B(X) − B(Y)| ≤ B(X) + B(Y)` after the Gevrey triangle inequality
`symbolB_prod_le` has absorbed the first into the second.

Depends on `σ` alone. -/
def commSymbolBLowHighConst (P : LDParameters d) : ℝ := 9 * ((2 : ℝ) ^ ((P.sigma + 1) / 2) + 1)

theorem commSymbolBLowHighConst_pos (P : LDParameters d) : 0 < commSymbolBLowHighConst P := by
  have h : (0 : ℝ) < (2 : ℝ) ^ ((P.sigma + 1) / 2) := Real.rpow_pos_of_pos (by norm_num) _
  rw [commSymbolBLowHighConst]
  linarith

theorem commSymbolBLowHighConst_nonneg (P : LDParameters d) : 0 ≤ commSymbolBLowHighConst P :=
  (commSymbolBLowHighConst_pos P).le

/-- **The region-free commutator constant**, the larger of the two: what a statement valid on the
whole lattice must pay. -/
def commSymbolBRegionConst (P : LDParameters d) : ℝ :=
  max (commSymbolBConst P) (commSymbolBLowHighConst P)

theorem commSymbolBRegionConst_pos (P : LDParameters d) : 0 < commSymbolBRegionConst P :=
  lt_of_lt_of_le (commSymbolBConst_pos P) (le_max_left _ _)

theorem commSymbolBRegionConst_nonneg (P : LDParameters d) : 0 ≤ commSymbolBRegionConst P :=
  (commSymbolBRegionConst_pos P).le

/-! ## The Region-II scalar collapse -/

/-- **The two `⟨Y⟩`-powers of the core estimate collapse into `λ⟨Y⟩^s + 1`.** As pure real
arithmetic: for `Y ≥ 1`, `λ ≥ 0`, `X ≥ 0` with `X ≤ (9/8)Y`,

    X·(λ/Y^{1−s} + 1/Y) ≤ (9/8)·(λ·Y^s + 1) .

The identity behind it is `Y/Y^{1−s} = Y^s`, i.e. the one derivative the commutator loses in the
high–low region; the inequality is then monotonicity in `X`, the bracketed factor being
nonnegative.

Stated on abstract reals: no frequency, no shear, no `d`. `s` is free — no bound on it is used. -/
theorem commB_polyFactor_bound {X Y lam s : ℝ} (hY1 : 1 ≤ Y) (hlam : 0 ≤ lam)
    (hXY : X ≤ (9 / 8) * Y) :
    X * (lam / Y ^ (1 - s) + 1 / Y) ≤ (9 / 8) * (lam * Y ^ s + 1) := by
  have hYpos : (0 : ℝ) < Y := lt_of_lt_of_le zero_lt_one hY1
  have hden : (0 : ℝ) < Y ^ (1 - s) := Real.rpow_pos_of_pos hYpos _
  -- the one derivative lost: `Y / Y^{1−s} = Y^s`
  have hYs : Y / Y ^ (1 - s) = Y ^ s := by
    rw [div_eq_iff (ne_of_gt hden), ← Real.rpow_add hYpos,
      show s + (1 - s) = (1 : ℝ) by ring, Real.rpow_one]
  have hpoly_nn : (0 : ℝ) ≤ lam / Y ^ (1 - s) + 1 / Y :=
    add_nonneg (div_nonneg hlam hden.le) (by positivity)
  have hkey : Y * (lam / Y ^ (1 - s) + 1 / Y) = lam * Y ^ s + 1 := by
    have h2 : Y * (1 / Y) = 1 := by field_simp
    calc Y * (lam / Y ^ (1 - s) + 1 / Y)
        = lam * (Y / Y ^ (1 - s)) + Y * (1 / Y) := by ring
      _ = lam * Y ^ s + 1 := by rw [hYs, h2]
  calc X * (lam / Y ^ (1 - s) + 1 / Y)
      ≤ (9 / 8 * Y) * (lam / Y ^ (1 - s) + 1 / Y) := mul_le_mul_of_nonneg_right hXY hpoly_nn
    _ = 9 / 8 * (Y * (lam / Y ^ (1 - s) + 1 / Y)) := by ring
    _ = 9 / 8 * (lam * Y ^ s + 1) := by rw [hkey]

/-! ## The Region-I symbol difference -/

/-- **The crude symbol bound of Region I, valid everywhere.** Both symbols are positive, so the
difference is at most their sum, and the Gevrey triangle inequality absorbs the outer symbol into
the shifted one at the price of a pure lattice factor:

    |B(t;X) − B(t;Y)| ≤ (2^{(σ+1)/2} + 1)·⟨Z⟩^{σ+1}·e^{λ(t)⟨Z⟩^s}·B(t;Y) .

**No region hypothesis** — this is the estimate that replaces the commutator structure where the
commutator has none, and it holds at every `(k, ℓ, η)`. The `B(t;Y)` summand is padded up to the
same lattice factor using `1 ≤ ⟨Z⟩^{σ+1}` and `1 ≤ e^{λ⟨Z⟩^s}`, which is what makes the constant
`2^{(σ+1)/2} + 1` rather than a pair of constants.

Route: `LandauDamping.symbolB_prod_le` at `ξ := t·ℓ`, which is `lem:P07-split` (`eq:A-prodB`) —
the mixed-bracket Peetre bound raised to the power `σ+1` together with the `s`-power subadditivity
`⟨X⟩^s ≤ ⟨Y⟩^s + ⟨Z⟩^s`, the latter needing `s ≤ 1`.

Regime: every real `t`, every `k, ℓ, η`, every `d`; `0 ≤ σ`, `0 < s ≤ 1`, `0 ≤ λ(t)` derived from
the hierarchy. -/
theorem abs_symbolB_sub_le_lowHigh (P : LDParameters d) (t : ℝ) (k l : LatticeVec d)
    (η : EuclideanSpace ℝ (Fin d)) :
    |symbolB P t k η - symbolB P t (k - l) (η - t • latticeToEuclidean l)|
      ≤ ((2 : ℝ) ^ ((P.sigma + 1) / 2) + 1)
          * (mixedBracket l (t • latticeToEuclidean l) ^ (P.sigma + 1)
              * Real.exp (lam P t * mixedBracket l (t • latticeToEuclidean l) ^ P.s))
          * symbolB P t (k - l) (η - t • latticeToEuclidean l) := by
  have hσ : (0 : ℝ) ≤ P.sigma := sigma_nonneg P
  have hlam : (0 : ℝ) ≤ lam P t := (lam_pos P t).le
  have hBX : 0 < symbolB P t k η := symbolB_pos P t k η
  have hBY : 0 < symbolB P t (k - l) (η - t • latticeToEuclidean l) :=
    symbolB_pos P t (k - l) (η - t • latticeToEuclidean l)
  have hZ1 : (1 : ℝ) ≤ mixedBracket l (t • latticeToEuclidean l) :=
    one_le_mixedBracket_onLine t l
  have hZpow : (1 : ℝ) ≤ mixedBracket l (t • latticeToEuclidean l) ^ (P.sigma + 1) := by
    calc (1 : ℝ) = mixedBracket l (t • latticeToEuclidean l) ^ (0 : ℝ) :=
          (Real.rpow_zero _).symm
      _ ≤ mixedBracket l (t • latticeToEuclidean l) ^ (P.sigma + 1) :=
          Real.rpow_le_rpow_of_exponent_le hZ1 (by linarith)
  have hexp1 : (1 : ℝ)
      ≤ Real.exp (lam P t * mixedBracket l (t • latticeToEuclidean l) ^ P.s) := by
    have harg : (0 : ℝ) ≤ lam P t * mixedBracket l (t • latticeToEuclidean l) ^ P.s :=
      mul_nonneg hlam (Real.rpow_nonneg (by linarith) _)
    calc (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
      _ ≤ _ := Real.exp_le_exp.mpr harg
  have hlat : (1 : ℝ) ≤ mixedBracket l (t • latticeToEuclidean l) ^ (P.sigma + 1)
      * Real.exp (lam P t * mixedBracket l (t • latticeToEuclidean l) ^ P.s) := by
    nlinarith [hZpow, hexp1]
  -- the difference is at most the sum of the two positive symbols
  have habs : |symbolB P t k η - symbolB P t (k - l) (η - t • latticeToEuclidean l)|
      ≤ symbolB P t k η + symbolB P t (k - l) (η - t • latticeToEuclidean l) := by
    rw [abs_le]
    constructor <;> linarith
  -- the Gevrey triangle inequality absorbs the outer symbol into the shifted one
  have hprod := symbolB_prod_le P t k l η (t • latticeToEuclidean l)
  -- and the shifted symbol is padded up to the same lattice factor
  have hpad : symbolB P t (k - l) (η - t • latticeToEuclidean l)
      ≤ (mixedBracket l (t • latticeToEuclidean l) ^ (P.sigma + 1)
          * Real.exp (lam P t * mixedBracket l (t • latticeToEuclidean l) ^ P.s))
        * symbolB P t (k - l) (η - t • latticeToEuclidean l) :=
    le_mul_of_one_le_left hBY.le hlat
  calc |symbolB P t k η - symbolB P t (k - l) (η - t • latticeToEuclidean l)|
      ≤ symbolB P t k η + symbolB P t (k - l) (η - t • latticeToEuclidean l) := habs
    _ ≤ ((2 : ℝ) ^ ((P.sigma + 1) / 2)
            * symbolB P t (k - l) (η - t • latticeToEuclidean l)
            * Real.exp (lam P t * mixedBracket l (t • latticeToEuclidean l) ^ P.s)
            * mixedBracket l (t • latticeToEuclidean l) ^ (P.sigma + 1))
          + (mixedBracket l (t • latticeToEuclidean l) ^ (P.sigma + 1)
              * Real.exp (lam P t * mixedBracket l (t • latticeToEuclidean l) ^ P.s))
            * symbolB P t (k - l) (η - t • latticeToEuclidean l) := add_le_add hprod hpad
    _ = ((2 : ℝ) ^ ((P.sigma + 1) / 2) + 1)
          * (mixedBracket l (t • latticeToEuclidean l) ^ (P.sigma + 1)
              * Real.exp (lam P t * mixedBracket l (t • latticeToEuclidean l) ^ P.s))
          * symbolB P t (k - l) (η - t • latticeToEuclidean l) := by ring

/-! ## Bβ6 — the pointwise majorant in Region II (high–low) -/

/-- **The pointwise commutator majorant in the high–low region `⟨Z⟩ ≤ (1/8)⟨Y⟩`.**

At every `(k, η)` and every `ℓ` with `⟨ℓ, t·ℓ⟩ ≤ (1/8)⟨k−ℓ, η−t·ℓ⟩`, writing
`Ψ(k,η) := B(t;k,η)·ŵ(k,η)` for the `B`-weighted datum (`Limit.weightMulCoeff (symbolB P t) w`),

    ‖Σ_j E(ℓ)_j·p_j(k,η)·(B(t;X) − B(t;Y))·ŵ(Y)‖
      ≤ (9/8)C_{s,σ}·(1+|t|)·(λ(t)⟨Y⟩^s + 1)·(⟨Z⟩e^{c₀λ(t)⟨Z⟩^s})·(Σ_j‖E(ℓ)_j‖)·‖Ψ(Y)‖ ,

with `c₀ = s·8^{s−1}` and `C_{s,σ} = profileDerivConst s σ` — **no new constant appears**.

This is the term-by-term shape the `ℓ²_kL²_η` assembly needs: the `Y`-factor is the weighted datum
`Ψ` at the *shifted* frequency (so the `ℓ`-sum is a plain `ℓ¹`-convolution) and the `ℓ`-factor
`⟨Z⟩e^{c₀λ⟨Z⟩^s}` is pure lattice data, paired downstream against the Gevrey-weighted density norm
`Limit.traceR` through `⟨Z⟩‖Ê(ℓ)‖ ≤ √2C_W⟨t⟩‖ρ̂(ℓ)‖`
(`mixedBracket_onLine_mul_norm_fieldCoeff_le`).

The one factor that is **not** pure lattice data is `λ(t)⟨Y⟩^s + 1`, and that is exactly the
derivative the commutator loses in this region. Its two summands separate the two terms of
`eq:P08-main`: `1` pairs into the energy `𝖤(t)²` and `λ(t)⟨Y⟩^s` into the dissipation `𝖣(t)`, the
`⟨Y⟩^s` being split symmetrically between the two arguments of the pairing by `lem:P08-split-s`.
Keeping the two summands *unseparated here* is deliberate: splitting them is the assembly's job,
and doing it pointwise would fix the split before the pairing is known.

Composed inputs: `abs_symbolB_sub_commutator_le` (`lem:B-core`), `norm_dtSymbol_le`,
`regionII_mixedBracket_bounds` (`eq:P08-regionII-brackets`), `commB_polyFactor_bound`. The `j`-sum
costs only `Σ_j‖E(ℓ)_j‖`, the symbol bound being uniform in `j`.

Regime: every real `t` (no sign condition), every `k, ℓ, η`, every `E`, `w`, every `d`. No
summability: this is a single term of the lattice series. -/
theorem norm_commCoeff_symbolB_lattice_term_le (P : LDParameters d) (t : ℝ)
    (E : LatticeVec d → Fin d → ℂ) (w : MixedCoeffField d d)
    (k l : LatticeVec d) (η : EuclideanSpace ℝ (Fin d))
    (hZ : mixedBracket l (t • latticeToEuclidean l)
        ≤ (1 / 8) * mixedBracket (k - l) (η - t • latticeToEuclidean l)) :
    ‖∑ j : Fin d, E l j * Nonlinear.dtSymbol t k η j
          * ((symbolB P t k η
              - symbolB P t (k - l) (η - t • latticeToEuclidean l) : ℝ) : ℂ)
          * w (k - l) (η - t • latticeToEuclidean l)‖
      ≤ commSymbolBConst P * (1 + |t|)
          * (lam P t * mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ P.s + 1)
          * (mixedBracket l (t • latticeToEuclidean l)
              * Real.exp (P.s * (8 : ℝ) ^ (P.s - 1) * lam P t
                  * mixedBracket l (t • latticeToEuclidean l) ^ P.s))
          * (∑ j : Fin d, ‖E l j‖)
          * ‖weightMulCoeff (symbolB P t) w (k - l) (η - t • latticeToEuclidean l)‖ := by
  classical
  have hσ : (0 : ℝ) ≤ P.sigma := sigma_nonneg P
  have hlam : (0 : ℝ) ≤ lam P t := (lam_pos P t).le
  have ht0 : (0 : ℝ) ≤ 1 + |t| := by positivity
  have hY1 : (1 : ℝ) ≤ mixedBracket (k - l) (η - t • latticeToEuclidean l) :=
    one_le_mixedBracket _ _
  have hZnn : (0 : ℝ) ≤ mixedBracket l (t • latticeToEuclidean l) := mixedBracket_nonneg _ _
  have hBYpos : 0 < symbolB P t (k - l) (η - t • latticeToEuclidean l) :=
    symbolB_pos P t (k - l) (η - t • latticeToEuclidean l)
  have hAnn : (0 : ℝ) ≤ profileDerivConst P.s P.sigma :=
    (Nonlinear.profileDerivConst_pos (s_pos P) hσ).le
  have hexpnn : (0 : ℝ) ≤ Real.exp (P.s * (8 : ℝ) ^ (P.s - 1) * lam P t
      * mixedBracket l (t • latticeToEuclidean l) ^ P.s) := (Real.exp_pos _).le
  -- the region's bracket comparison, `eq:P08-regionII-brackets`
  have hXle : mixedBracket k η
      ≤ 9 / 8 * mixedBracket (k - l) (η - t • latticeToEuclidean l) :=
    (Nonlinear.regionII_mixedBracket_bounds t k l η hZ).2
  -- the landed symbol commutator core, `lem:B-core`
  have hcore := abs_symbolB_sub_commutator_le P t k l η hZ
  have hpoly := commB_polyFactor_bound (X := mixedBracket k η)
    (Y := mixedBracket (k - l) (η - t • latticeToEuclidean l)) (lam := lam P t) (s := P.s)
    hY1 hlam hXle
  -- `‖Ψ‖` is the shifted symbol times `‖ŵ‖`
  have hPsi : ‖weightMulCoeff (symbolB P t) w (k - l) (η - t • latticeToEuclidean l)‖
      = symbolB P t (k - l) (η - t • latticeToEuclidean l)
          * ‖w (k - l) (η - t • latticeToEuclidean l)‖ := by
    rw [weightMulCoeff_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hBYpos]
  have hMnn : (0 : ℝ) ≤ profileDerivConst P.s P.sigma * (1 + |t|)
      * (mixedBracket l (t • latticeToEuclidean l)
          * Real.exp (P.s * (8 : ℝ) ^ (P.s - 1) * lam P t
              * mixedBracket l (t • latticeToEuclidean l) ^ P.s))
      * symbolB P t (k - l) (η - t • latticeToEuclidean l) :=
    mul_nonneg (mul_nonneg (mul_nonneg hAnn ht0) (mul_nonneg hZnn hexpnn)) hBYpos.le
  -- the frequency-side collapse: the streaming symbol times the symbol difference
  have hmid : ∀ j : Fin d,
      ‖Nonlinear.dtSymbol t k η j‖
          * |symbolB P t k η - symbolB P t (k - l) (η - t • latticeToEuclidean l)|
        ≤ commSymbolBConst P * (1 + |t|)
            * (lam P t * mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ P.s + 1)
            * (mixedBracket l (t • latticeToEuclidean l)
                * Real.exp (P.s * (8 : ℝ) ^ (P.s - 1) * lam P t
                    * mixedBracket l (t • latticeToEuclidean l) ^ P.s))
            * symbolB P t (k - l) (η - t • latticeToEuclidean l) := by
    intro j
    have hsym := norm_dtSymbol_le t k η j
    have hXnn : (0 : ℝ) ≤ (1 + |t|) * mixedBracket k η :=
      mul_nonneg ht0 (mixedBracket_nonneg k η)
    calc ‖Nonlinear.dtSymbol t k η j‖
            * |symbolB P t k η - symbolB P t (k - l) (η - t • latticeToEuclidean l)|
        ≤ ((1 + |t|) * mixedBracket k η)
            * (profileDerivConst P.s P.sigma * mixedBracket l (t • latticeToEuclidean l)
                * (lam P t / mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ (1 - P.s)
                    + 1 / mixedBracket (k - l) (η - t • latticeToEuclidean l))
                * Real.exp (P.s * (8 : ℝ) ^ (P.s - 1) * lam P t
                    * mixedBracket l (t • latticeToEuclidean l) ^ P.s)
                * symbolB P t (k - l) (η - t • latticeToEuclidean l)) :=
          mul_le_mul hsym hcore (abs_nonneg _) hXnn
      _ = (profileDerivConst P.s P.sigma * (1 + |t|)
              * (mixedBracket l (t • latticeToEuclidean l)
                  * Real.exp (P.s * (8 : ℝ) ^ (P.s - 1) * lam P t
                      * mixedBracket l (t • latticeToEuclidean l) ^ P.s))
              * symbolB P t (k - l) (η - t • latticeToEuclidean l))
            * (mixedBracket k η
                * (lam P t / mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ (1 - P.s)
                    + 1 / mixedBracket (k - l) (η - t • latticeToEuclidean l))) := by ring
      _ ≤ (profileDerivConst P.s P.sigma * (1 + |t|)
              * (mixedBracket l (t • latticeToEuclidean l)
                  * Real.exp (P.s * (8 : ℝ) ^ (P.s - 1) * lam P t
                      * mixedBracket l (t • latticeToEuclidean l) ^ P.s))
              * symbolB P t (k - l) (η - t • latticeToEuclidean l))
            * (9 / 8 * (lam P t
                * mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ P.s + 1)) :=
          mul_le_mul_of_nonneg_left hpoly hMnn
      _ = commSymbolBConst P * (1 + |t|)
            * (lam P t * mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ P.s + 1)
            * (mixedBracket l (t • latticeToEuclidean l)
                * Real.exp (P.s * (8 : ℝ) ^ (P.s - 1) * lam P t
                    * mixedBracket l (t • latticeToEuclidean l) ^ P.s))
            * symbolB P t (k - l) (η - t • latticeToEuclidean l) := by
          rw [commSymbolBConst]; ring
  -- the per-`j` bound
  have hj : ∀ j : Fin d,
      ‖E l j * Nonlinear.dtSymbol t k η j
          * ((symbolB P t k η
              - symbolB P t (k - l) (η - t • latticeToEuclidean l) : ℝ) : ℂ)
          * w (k - l) (η - t • latticeToEuclidean l)‖
        ≤ (commSymbolBConst P * (1 + |t|)
              * (lam P t * mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ P.s + 1)
              * (mixedBracket l (t • latticeToEuclidean l)
                  * Real.exp (P.s * (8 : ℝ) ^ (P.s - 1) * lam P t
                      * mixedBracket l (t • latticeToEuclidean l) ^ P.s))
              * ‖weightMulCoeff (symbolB P t) w (k - l) (η - t • latticeToEuclidean l)‖)
            * ‖E l j‖ := by
    intro j
    have hprod : ‖E l j * Nonlinear.dtSymbol t k η j
          * ((symbolB P t k η
              - symbolB P t (k - l) (η - t • latticeToEuclidean l) : ℝ) : ℂ)
          * w (k - l) (η - t • latticeToEuclidean l)‖
        = ‖E l j‖ * ‖Nonlinear.dtSymbol t k η j‖
            * |symbolB P t k η - symbolB P t (k - l) (η - t • latticeToEuclidean l)|
            * ‖w (k - l) (η - t • latticeToEuclidean l)‖ := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [hprod, hPsi]
    have hE0 : (0 : ℝ) ≤ ‖E l j‖ := norm_nonneg _
    have hw0 : (0 : ℝ) ≤ ‖w (k - l) (η - t • latticeToEuclidean l)‖ := norm_nonneg _
    calc ‖E l j‖ * ‖Nonlinear.dtSymbol t k η j‖
            * |symbolB P t k η - symbolB P t (k - l) (η - t • latticeToEuclidean l)|
            * ‖w (k - l) (η - t • latticeToEuclidean l)‖
        = ‖E l j‖ * (‖Nonlinear.dtSymbol t k η j‖
              * |symbolB P t k η - symbolB P t (k - l) (η - t • latticeToEuclidean l)|)
            * ‖w (k - l) (η - t • latticeToEuclidean l)‖ := by ring
      _ ≤ ‖E l j‖ * (commSymbolBConst P * (1 + |t|)
              * (lam P t * mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ P.s + 1)
              * (mixedBracket l (t • latticeToEuclidean l)
                  * Real.exp (P.s * (8 : ℝ) ^ (P.s - 1) * lam P t
                      * mixedBracket l (t • latticeToEuclidean l) ^ P.s))
              * symbolB P t (k - l) (η - t • latticeToEuclidean l))
            * ‖w (k - l) (η - t • latticeToEuclidean l)‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hmid j) hE0) hw0
      _ = (commSymbolBConst P * (1 + |t|)
              * (lam P t * mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ P.s + 1)
              * (mixedBracket l (t • latticeToEuclidean l)
                  * Real.exp (P.s * (8 : ℝ) ^ (P.s - 1) * lam P t
                      * mixedBracket l (t • latticeToEuclidean l) ^ P.s))
              * (symbolB P t (k - l) (η - t • latticeToEuclidean l)
                  * ‖w (k - l) (η - t • latticeToEuclidean l)‖))
            * ‖E l j‖ := by ring
  -- the `j`-sum
  calc ‖∑ j : Fin d, E l j * Nonlinear.dtSymbol t k η j
            * ((symbolB P t k η
                - symbolB P t (k - l) (η - t • latticeToEuclidean l) : ℝ) : ℂ)
            * w (k - l) (η - t • latticeToEuclidean l)‖
      ≤ ∑ j : Fin d, ‖E l j * Nonlinear.dtSymbol t k η j
            * ((symbolB P t k η
                - symbolB P t (k - l) (η - t • latticeToEuclidean l) : ℝ) : ℂ)
            * w (k - l) (η - t • latticeToEuclidean l)‖ := norm_sum_le _ _
    _ ≤ ∑ j : Fin d, (commSymbolBConst P * (1 + |t|)
            * (lam P t * mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ P.s + 1)
            * (mixedBracket l (t • latticeToEuclidean l)
                * Real.exp (P.s * (8 : ℝ) ^ (P.s - 1) * lam P t
                    * mixedBracket l (t • latticeToEuclidean l) ^ P.s))
            * ‖weightMulCoeff (symbolB P t) w (k - l) (η - t • latticeToEuclidean l)‖)
          * ‖E l j‖ := Finset.sum_le_sum fun j _ => hj j
    _ = (commSymbolBConst P * (1 + |t|)
            * (lam P t * mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ P.s + 1)
            * (mixedBracket l (t • latticeToEuclidean l)
                * Real.exp (P.s * (8 : ℝ) ^ (P.s - 1) * lam P t
                    * mixedBracket l (t • latticeToEuclidean l) ^ P.s))
            * ‖weightMulCoeff (symbolB P t) w (k - l) (η - t • latticeToEuclidean l)‖)
          * ∑ j : Fin d, ‖E l j‖ := (Finset.mul_sum _ _ _).symm
    _ = commSymbolBConst P * (1 + |t|)
            * (lam P t * mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ P.s + 1)
            * (mixedBracket l (t • latticeToEuclidean l)
                * Real.exp (P.s * (8 : ℝ) ^ (P.s - 1) * lam P t
                    * mixedBracket l (t • latticeToEuclidean l) ^ P.s))
            * (∑ j : Fin d, ‖E l j‖)
            * ‖weightMulCoeff (symbolB P t) w (k - l) (η - t • latticeToEuclidean l)‖ := by ring

/-! ## Bβ7 — the pointwise majorant in Region I (low–high), the complement -/

/-- **The pointwise commutator majorant in the low–high region `⟨Y⟩ ≤ 8⟨Z⟩`** — the complement of
Bβ6's support hypothesis, and the item the blueprint flags as branch (β)'s price-variance risk.

At every `(k, η)` and every `ℓ` for which `⟨ℓ, t·ℓ⟩ ≤ (1/8)⟨k−ℓ, η−t·ℓ⟩` **fails**, with
`Ψ(k,η) := B(t;k,η)·ŵ(k,η)`,

    ‖Σ_j E(ℓ)_j·p_j(k,η)·(B(t;X) − B(t;Y))·ŵ(Y)‖
      ≤ 9(2^{(σ+1)/2}+1)·(1+|t|)·(⟨Z⟩^{σ+2}e^{λ(t)⟨Z⟩^s})·(Σ_j‖E(ℓ)_j‖)·‖Ψ(Y)‖ .

**The datum side is bare `Ψ(Y)`: this region costs no derivative and no `⟨Y⟩`-growth of any kind.**
Everything is paid on the `ℓ` side, in `⟨Z⟩^{σ+2}e^{λ(t)⟨Z⟩^s}` — one power of `⟨Z⟩` from the
streaming symbol and `⟨Z⟩^{σ+1}e^{λ⟨Z⟩^s} = B(t;Z)` from the Gevrey triangle inequality. Downstream
the extra power over `B(t;Z)` is refunded by the field-to-density conversion
`⟨Z⟩‖Ê_ε(t,ℓ)‖ ≤ √2C_W⟨t⟩‖ρ̂_ε(t,ℓ)‖` (`mixedBracket_onLine_mul_norm_fieldCoeff_le`, whose `Ŵ`
decay `‖Ŵ(ℓ)‖ ≤ C_W|ℓ|^{-2}` is what supplies it), leaving exactly the Gevrey-weighted density
norm `Limit.traceR` — so the lattice sum converges on the same budget Region II uses, with no
surplus weight demanded of the datum.

## The three steps, and what each one is

1. `|B(t;X) − B(t;Y)| ≤ (2^{(σ+1)/2}+1)⟨Z⟩^{σ+1}e^{λ⟨Z⟩^s}B(t;Y)` — `abs_symbolB_sub_le_lowHigh`
   above, i.e. positivity of both symbols plus `symbolB_prod_le`. Valid everywhere; the region is
   not used here.
2. `‖p_j(k,η)‖ ≤ (1+|t|)⟨X⟩ ≤ 9(1+|t|)⟨Z⟩` — `norm_dtSymbol_le` composed with
   `⟨X⟩ ≤ ⟨Y⟩ + ⟨Z⟩` (`mixedBracket_le_shifted_add_onLine`) and the region hypothesis `⟨Y⟩ ≤ 8⟨Z⟩`.
   **This is the only step that uses the region**, and it is `eq:P08-regionI`'s own bracket bound.
3. `⟨Z⟩·⟨Z⟩^{σ+1} = ⟨Z⟩^{σ+2}`, then the `j`-sum, exactly as in Bβ6.

Regime: every real `t` (no sign condition), every `k, ℓ, η`, every `E`, `w`, every `d`. No
summability. `0 ≤ σ`, `0 < s ≤ 1`, `0 ≤ λ(t)` are derived from the hierarchy.

**Faithfulness: weaker.** The source treats this region as two trilinear estimates, `lem:P08-T2`
(outer multiplier at `X`) and `lem:P08-T3` (outer multiplier at `Y`), each already summed and
integrated and each stated with the source's own constants `9^{σ+1}√2S_qC_W⟨t⟩²` and
`8√2S_qC_W⟨t⟩^{2−κ}`. The statement here is their common **pointwise** content on the coefficient
carrier, before any summation; its constant `9(2^{(σ+1)/2}+1)` is this packet's and does not
reproduce either of the source's character for character, and its `t`-factor is `1 + |t|` rather
than `⟨t⟩` (inherited from `norm_dtSymbol_le`, planner finding M1). It also does not reproduce
`lem:P08-T3`'s `⟨t⟩^{−κ}` refund, which is a property of the *summed* estimate at the surplus
`κ = σ − q` that this carrier does not carry. -/
theorem norm_commCoeff_symbolB_lattice_term_le_lowHigh (P : LDParameters d) (t : ℝ)
    (E : LatticeVec d → Fin d → ℂ) (w : MixedCoeffField d d)
    (k l : LatticeVec d) (η : EuclideanSpace ℝ (Fin d))
    (hZ : ¬ (mixedBracket l (t • latticeToEuclidean l)
        ≤ (1 / 8) * mixedBracket (k - l) (η - t • latticeToEuclidean l))) :
    ‖∑ j : Fin d, E l j * Nonlinear.dtSymbol t k η j
          * ((symbolB P t k η
              - symbolB P t (k - l) (η - t • latticeToEuclidean l) : ℝ) : ℂ)
          * w (k - l) (η - t • latticeToEuclidean l)‖
      ≤ commSymbolBLowHighConst P * (1 + |t|)
          * (mixedBracket l (t • latticeToEuclidean l) ^ (P.sigma + 2)
              * Real.exp (lam P t * mixedBracket l (t • latticeToEuclidean l) ^ P.s))
          * (∑ j : Fin d, ‖E l j‖)
          * ‖weightMulCoeff (symbolB P t) w (k - l) (η - t • latticeToEuclidean l)‖ := by
  classical
  have hσ : (0 : ℝ) ≤ P.sigma := sigma_nonneg P
  have hlam : (0 : ℝ) ≤ lam P t := (lam_pos P t).le
  have ht0 : (0 : ℝ) ≤ 1 + |t| := by positivity
  have hZ1 : (1 : ℝ) ≤ mixedBracket l (t • latticeToEuclidean l) :=
    one_le_mixedBracket_onLine t l
  have hZpos : (0 : ℝ) < mixedBracket l (t • latticeToEuclidean l) :=
    lt_of_lt_of_le zero_lt_one hZ1
  have hBYpos : 0 < symbolB P t (k - l) (η - t • latticeToEuclidean l) :=
    symbolB_pos P t (k - l) (η - t • latticeToEuclidean l)
  -- the region hypothesis, read forwards: `⟨Y⟩ ≤ 8⟨Z⟩`
  have hYle : mixedBracket (k - l) (η - t • latticeToEuclidean l)
      ≤ 8 * mixedBracket l (t • latticeToEuclidean l) := by
    have h := not_le.mp hZ
    linarith
  -- hence `⟨X⟩ ≤ ⟨Y⟩ + ⟨Z⟩ ≤ 9⟨Z⟩`, which is `eq:P08-regionI`'s bracket bound
  have hX9 : mixedBracket k η ≤ 9 * mixedBracket l (t • latticeToEuclidean l) := by
    have h := Nonlinear.mixedBracket_le_shifted_add_onLine t k l η
    linarith
  -- the crude symbol bound, Gevrey triangle inequality already applied
  have hdiff := abs_symbolB_sub_le_lowHigh P t k l η
  have hZsplit : mixedBracket l (t • latticeToEuclidean l) ^ (P.sigma + 2)
      = mixedBracket l (t • latticeToEuclidean l)
          * mixedBracket l (t • latticeToEuclidean l) ^ (P.sigma + 1) := by
    rw [show P.sigma + 2 = 1 + (P.sigma + 1) by ring, Real.rpow_add hZpos, Real.rpow_one]
  have hPsi : ‖weightMulCoeff (symbolB P t) w (k - l) (η - t • latticeToEuclidean l)‖
      = symbolB P t (k - l) (η - t • latticeToEuclidean l)
          * ‖w (k - l) (η - t • latticeToEuclidean l)‖ := by
    rw [weightMulCoeff_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hBYpos]
  -- the frequency-side collapse: everything lands on the lattice factor
  have hmid : ∀ j : Fin d,
      ‖Nonlinear.dtSymbol t k η j‖
          * |symbolB P t k η - symbolB P t (k - l) (η - t • latticeToEuclidean l)|
        ≤ commSymbolBLowHighConst P * (1 + |t|)
            * (mixedBracket l (t • latticeToEuclidean l) ^ (P.sigma + 2)
                * Real.exp (lam P t * mixedBracket l (t • latticeToEuclidean l) ^ P.s))
            * symbolB P t (k - l) (η - t • latticeToEuclidean l) := by
    intro j
    have hsym := norm_dtSymbol_le t k η j
    have h1 : ‖Nonlinear.dtSymbol t k η j‖
        ≤ (1 + |t|) * (9 * mixedBracket l (t • latticeToEuclidean l)) :=
      le_trans hsym (mul_le_mul_of_nonneg_left hX9 ht0)
    have hRnn : (0 : ℝ) ≤ (1 + |t|) * (9 * mixedBracket l (t • latticeToEuclidean l)) :=
      mul_nonneg ht0 (by linarith)
    calc ‖Nonlinear.dtSymbol t k η j‖
            * |symbolB P t k η - symbolB P t (k - l) (η - t • latticeToEuclidean l)|
        ≤ ((1 + |t|) * (9 * mixedBracket l (t • latticeToEuclidean l)))
            * (((2 : ℝ) ^ ((P.sigma + 1) / 2) + 1)
                * (mixedBracket l (t • latticeToEuclidean l) ^ (P.sigma + 1)
                    * Real.exp (lam P t * mixedBracket l (t • latticeToEuclidean l) ^ P.s))
                * symbolB P t (k - l) (η - t • latticeToEuclidean l)) :=
          mul_le_mul h1 hdiff (abs_nonneg _) hRnn
      _ = (9 * ((2 : ℝ) ^ ((P.sigma + 1) / 2) + 1)) * (1 + |t|)
            * ((mixedBracket l (t • latticeToEuclidean l)
                * mixedBracket l (t • latticeToEuclidean l) ^ (P.sigma + 1))
              * Real.exp (lam P t * mixedBracket l (t • latticeToEuclidean l) ^ P.s))
            * symbolB P t (k - l) (η - t • latticeToEuclidean l) := by ring
      _ = commSymbolBLowHighConst P * (1 + |t|)
            * (mixedBracket l (t • latticeToEuclidean l) ^ (P.sigma + 2)
                * Real.exp (lam P t * mixedBracket l (t • latticeToEuclidean l) ^ P.s))
            * symbolB P t (k - l) (η - t • latticeToEuclidean l) := by
          rw [commSymbolBLowHighConst, hZsplit]
  -- the per-`j` bound
  have hj : ∀ j : Fin d,
      ‖E l j * Nonlinear.dtSymbol t k η j
          * ((symbolB P t k η
              - symbolB P t (k - l) (η - t • latticeToEuclidean l) : ℝ) : ℂ)
          * w (k - l) (η - t • latticeToEuclidean l)‖
        ≤ (commSymbolBLowHighConst P * (1 + |t|)
              * (mixedBracket l (t • latticeToEuclidean l) ^ (P.sigma + 2)
                  * Real.exp (lam P t * mixedBracket l (t • latticeToEuclidean l) ^ P.s))
              * ‖weightMulCoeff (symbolB P t) w (k - l) (η - t • latticeToEuclidean l)‖)
            * ‖E l j‖ := by
    intro j
    have hprod : ‖E l j * Nonlinear.dtSymbol t k η j
          * ((symbolB P t k η
              - symbolB P t (k - l) (η - t • latticeToEuclidean l) : ℝ) : ℂ)
          * w (k - l) (η - t • latticeToEuclidean l)‖
        = ‖E l j‖ * ‖Nonlinear.dtSymbol t k η j‖
            * |symbolB P t k η - symbolB P t (k - l) (η - t • latticeToEuclidean l)|
            * ‖w (k - l) (η - t • latticeToEuclidean l)‖ := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [hprod, hPsi]
    have hE0 : (0 : ℝ) ≤ ‖E l j‖ := norm_nonneg _
    have hw0 : (0 : ℝ) ≤ ‖w (k - l) (η - t • latticeToEuclidean l)‖ := norm_nonneg _
    calc ‖E l j‖ * ‖Nonlinear.dtSymbol t k η j‖
            * |symbolB P t k η - symbolB P t (k - l) (η - t • latticeToEuclidean l)|
            * ‖w (k - l) (η - t • latticeToEuclidean l)‖
        = ‖E l j‖ * (‖Nonlinear.dtSymbol t k η j‖
              * |symbolB P t k η - symbolB P t (k - l) (η - t • latticeToEuclidean l)|)
            * ‖w (k - l) (η - t • latticeToEuclidean l)‖ := by ring
      _ ≤ ‖E l j‖ * (commSymbolBLowHighConst P * (1 + |t|)
              * (mixedBracket l (t • latticeToEuclidean l) ^ (P.sigma + 2)
                  * Real.exp (lam P t * mixedBracket l (t • latticeToEuclidean l) ^ P.s))
              * symbolB P t (k - l) (η - t • latticeToEuclidean l))
            * ‖w (k - l) (η - t • latticeToEuclidean l)‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hmid j) hE0) hw0
      _ = (commSymbolBLowHighConst P * (1 + |t|)
              * (mixedBracket l (t • latticeToEuclidean l) ^ (P.sigma + 2)
                  * Real.exp (lam P t * mixedBracket l (t • latticeToEuclidean l) ^ P.s))
              * (symbolB P t (k - l) (η - t • latticeToEuclidean l)
                  * ‖w (k - l) (η - t • latticeToEuclidean l)‖))
            * ‖E l j‖ := by ring
  -- the `j`-sum
  calc ‖∑ j : Fin d, E l j * Nonlinear.dtSymbol t k η j
            * ((symbolB P t k η
                - symbolB P t (k - l) (η - t • latticeToEuclidean l) : ℝ) : ℂ)
            * w (k - l) (η - t • latticeToEuclidean l)‖
      ≤ ∑ j : Fin d, ‖E l j * Nonlinear.dtSymbol t k η j
            * ((symbolB P t k η
                - symbolB P t (k - l) (η - t • latticeToEuclidean l) : ℝ) : ℂ)
            * w (k - l) (η - t • latticeToEuclidean l)‖ := norm_sum_le _ _
    _ ≤ ∑ j : Fin d, (commSymbolBLowHighConst P * (1 + |t|)
            * (mixedBracket l (t • latticeToEuclidean l) ^ (P.sigma + 2)
                * Real.exp (lam P t * mixedBracket l (t • latticeToEuclidean l) ^ P.s))
            * ‖weightMulCoeff (symbolB P t) w (k - l) (η - t • latticeToEuclidean l)‖)
          * ‖E l j‖ := Finset.sum_le_sum fun j _ => hj j
    _ = (commSymbolBLowHighConst P * (1 + |t|)
            * (mixedBracket l (t • latticeToEuclidean l) ^ (P.sigma + 2)
                * Real.exp (lam P t * mixedBracket l (t • latticeToEuclidean l) ^ P.s))
            * ‖weightMulCoeff (symbolB P t) w (k - l) (η - t • latticeToEuclidean l)‖)
          * ∑ j : Fin d, ‖E l j‖ := (Finset.mul_sum _ _ _).symm
    _ = commSymbolBLowHighConst P * (1 + |t|)
            * (mixedBracket l (t • latticeToEuclidean l) ^ (P.sigma + 2)
                * Real.exp (lam P t * mixedBracket l (t • latticeToEuclidean l) ^ P.s))
            * (∑ j : Fin d, ‖E l j‖)
            * ‖weightMulCoeff (symbolB P t) w (k - l) (η - t • latticeToEuclidean l)‖ := by ring

/-! ## The dichotomy — one majorant valid on the whole lattice -/

/-- **The two regions in one statement.** At every `(k, ℓ, η)`, with no support hypothesis,

    ‖Σ_j E(ℓ)_j·p_j(k,η)·(B(t;X) − B(t;Y))·ŵ(Y)‖
      ≤ C(P)·(1+|t|)·(λ(t)⟨Y⟩^s + 1)·(⟨Z⟩^{σ+2}e^{λ(t)⟨Z⟩^s})·(Σ_j‖E(ℓ)_j‖)·‖Ψ(Y)‖ ,

`C(P) = max` of the two region constants. The two majorants are padded to a common shape by the
only two comparisons available: `⟨Z⟩ ≤ ⟨Z⟩^{σ+2}` and `c₀ = s·8^{s−1} ≤ 1` in Region II (the
`⟨Z⟩`-factor and the exponential rate), and `1 ≤ λ(t)⟨Y⟩^s + 1` in Region I (the derivative factor
that region does not spend). Both paddings are lossy, which is why the sharp per-region forms above
are the ones to reach for when the assembly can afford to case-split; this form exists so that a
consumer that cannot is not forced to.

Regime and hypotheses: the union of Bβ6's and Bβ7's, i.e. none beyond the parameter hierarchy. -/
theorem norm_commCoeff_symbolB_lattice_term_le_dichotomy (P : LDParameters d) (t : ℝ)
    (E : LatticeVec d → Fin d → ℂ) (w : MixedCoeffField d d)
    (k l : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    ‖∑ j : Fin d, E l j * Nonlinear.dtSymbol t k η j
          * ((symbolB P t k η
              - symbolB P t (k - l) (η - t • latticeToEuclidean l) : ℝ) : ℂ)
          * w (k - l) (η - t • latticeToEuclidean l)‖
      ≤ commSymbolBRegionConst P * (1 + |t|)
          * (lam P t * mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ P.s + 1)
          * (mixedBracket l (t • latticeToEuclidean l) ^ (P.sigma + 2)
              * Real.exp (lam P t * mixedBracket l (t • latticeToEuclidean l) ^ P.s))
          * (∑ j : Fin d, ‖E l j‖)
          * ‖weightMulCoeff (symbolB P t) w (k - l) (η - t • latticeToEuclidean l)‖ := by
  have hσ : (0 : ℝ) ≤ P.sigma := sigma_nonneg P
  have hlam : (0 : ℝ) ≤ lam P t := (lam_pos P t).le
  have ht0 : (0 : ℝ) ≤ 1 + |t| := by positivity
  have hY1 : (1 : ℝ) ≤ mixedBracket (k - l) (η - t • latticeToEuclidean l) :=
    one_le_mixedBracket _ _
  have hZ1 : (1 : ℝ) ≤ mixedBracket l (t • latticeToEuclidean l) :=
    one_le_mixedBracket_onLine t l
  have hZpos : (0 : ℝ) < mixedBracket l (t • latticeToEuclidean l) :=
    lt_of_lt_of_le zero_lt_one hZ1
  have hpoly_nn : (0 : ℝ)
      ≤ lam P t * mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ P.s + 1 := by
    have h := Real.rpow_nonneg (le_of_lt (lt_of_lt_of_le zero_lt_one hY1)) P.s
    nlinarith
  have hSnn : (0 : ℝ) ≤ ∑ j : Fin d, ‖E l j‖ :=
    Finset.sum_nonneg fun j _ => norm_nonneg _
  have hPsinn : (0 : ℝ)
      ≤ ‖weightMulCoeff (symbolB P t) w (k - l) (η - t • latticeToEuclidean l)‖ := norm_nonneg _
  have hZpownn : (0 : ℝ) ≤ mixedBracket l (t • latticeToEuclidean l) ^ (P.sigma + 2) :=
    Real.rpow_nonneg hZpos.le _
  have hexpnn : (0 : ℝ)
      ≤ Real.exp (lam P t * mixedBracket l (t • latticeToEuclidean l) ^ P.s) :=
    (Real.exp_pos _).le
  by_cases hreg : mixedBracket l (t • latticeToEuclidean l)
      ≤ 1 / 8 * mixedBracket (k - l) (η - t • latticeToEuclidean l)
  · -- Region II: pad `⟨Z⟩ ≤ ⟨Z⟩^{σ+2}` and the exponential rate `c₀ ≤ 1`
    refine le_trans (norm_commCoeff_symbolB_lattice_term_le P t E w k l η hreg) ?_
    have hZle : mixedBracket l (t • latticeToEuclidean l)
        ≤ mixedBracket l (t • latticeToEuclidean l) ^ (P.sigma + 2) := by
      calc mixedBracket l (t • latticeToEuclidean l)
          = mixedBracket l (t • latticeToEuclidean l) ^ (1 : ℝ) :=
            (Real.rpow_one _).symm
        _ ≤ mixedBracket l (t • latticeToEuclidean l) ^ (P.sigma + 2) :=
            Real.rpow_le_rpow_of_exponent_le hZ1 (by linarith)
    have hc0 : P.s * (8 : ℝ) ^ (P.s - 1) ≤ 1 := by
      have h8 : (8 : ℝ) ^ (P.s - 1) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith [s_le_one P])
      have h8nn : (0 : ℝ) ≤ (8 : ℝ) ^ (P.s - 1) := Real.rpow_nonneg (by norm_num) _
      nlinarith [s_pos P, s_le_one P]
    have hexple : Real.exp (P.s * (8 : ℝ) ^ (P.s - 1) * lam P t
          * mixedBracket l (t • latticeToEuclidean l) ^ P.s)
        ≤ Real.exp (lam P t * mixedBracket l (t • latticeToEuclidean l) ^ P.s) := by
      refine Real.exp_le_exp.mpr ?_
      have hZs : (0 : ℝ) ≤ mixedBracket l (t • latticeToEuclidean l) ^ P.s :=
        Real.rpow_nonneg hZpos.le _
      have hprodnn : (0 : ℝ) ≤ lam P t * mixedBracket l (t • latticeToEuclidean l) ^ P.s :=
        mul_nonneg hlam hZs
      nlinarith [mul_nonneg (sub_nonneg.mpr hc0) hprodnn]
    have hfac : commSymbolBConst P * (mixedBracket l (t • latticeToEuclidean l)
          * Real.exp (P.s * (8 : ℝ) ^ (P.s - 1) * lam P t
              * mixedBracket l (t • latticeToEuclidean l) ^ P.s))
        ≤ commSymbolBRegionConst P
          * (mixedBracket l (t • latticeToEuclidean l) ^ (P.sigma + 2)
              * Real.exp (lam P t * mixedBracket l (t • latticeToEuclidean l) ^ P.s)) :=
      mul_le_mul (le_max_left _ _)
        (mul_le_mul hZle hexple (Real.exp_pos _).le hZpownn)
        (mul_nonneg hZpos.le (Real.exp_pos _).le) (commSymbolBRegionConst_nonneg P)
    have hrest : (0 : ℝ) ≤ (1 + |t|)
        * (lam P t * mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ P.s + 1)
        * (∑ j : Fin d, ‖E l j‖)
        * ‖weightMulCoeff (symbolB P t) w (k - l) (η - t • latticeToEuclidean l)‖ :=
      mul_nonneg (mul_nonneg (mul_nonneg ht0 hpoly_nn) hSnn) hPsinn
    calc commSymbolBConst P * (1 + |t|)
            * (lam P t * mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ P.s + 1)
            * (mixedBracket l (t • latticeToEuclidean l)
                * Real.exp (P.s * (8 : ℝ) ^ (P.s - 1) * lam P t
                    * mixedBracket l (t • latticeToEuclidean l) ^ P.s))
            * (∑ j : Fin d, ‖E l j‖)
            * ‖weightMulCoeff (symbolB P t) w (k - l) (η - t • latticeToEuclidean l)‖
        = (commSymbolBConst P * (mixedBracket l (t • latticeToEuclidean l)
              * Real.exp (P.s * (8 : ℝ) ^ (P.s - 1) * lam P t
                  * mixedBracket l (t • latticeToEuclidean l) ^ P.s)))
            * ((1 + |t|)
              * (lam P t * mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ P.s + 1)
              * (∑ j : Fin d, ‖E l j‖)
              * ‖weightMulCoeff (symbolB P t) w (k - l)
                  (η - t • latticeToEuclidean l)‖) := by ring
      _ ≤ (commSymbolBRegionConst P
              * (mixedBracket l (t • latticeToEuclidean l) ^ (P.sigma + 2)
                  * Real.exp (lam P t * mixedBracket l (t • latticeToEuclidean l) ^ P.s)))
            * ((1 + |t|)
              * (lam P t * mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ P.s + 1)
              * (∑ j : Fin d, ‖E l j‖)
              * ‖weightMulCoeff (symbolB P t) w (k - l)
                  (η - t • latticeToEuclidean l)‖) :=
          mul_le_mul_of_nonneg_right hfac hrest
      _ = commSymbolBRegionConst P * (1 + |t|)
            * (lam P t * mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ P.s + 1)
            * (mixedBracket l (t • latticeToEuclidean l) ^ (P.sigma + 2)
                * Real.exp (lam P t * mixedBracket l (t • latticeToEuclidean l) ^ P.s))
            * (∑ j : Fin d, ‖E l j‖)
            * ‖weightMulCoeff (symbolB P t) w (k - l)
                (η - t • latticeToEuclidean l)‖ := by ring
  · -- Region I: pad by the derivative factor this region does not spend, `1 ≤ λ⟨Y⟩^s + 1`
    refine le_trans (norm_commCoeff_symbolB_lattice_term_le_lowHigh P t E w k l η hreg) ?_
    have hone : (1 : ℝ)
        ≤ lam P t * mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ P.s + 1 := by
      have h := Real.rpow_nonneg (le_of_lt (lt_of_lt_of_le zero_lt_one hY1)) P.s
      nlinarith
    have hfac : commSymbolBLowHighConst P * 1
        ≤ commSymbolBRegionConst P
          * (lam P t * mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ P.s + 1) :=
      mul_le_mul (le_max_right _ _) hone zero_le_one (commSymbolBRegionConst_nonneg P)
    have hrest : (0 : ℝ) ≤ (1 + |t|)
        * (mixedBracket l (t • latticeToEuclidean l) ^ (P.sigma + 2)
            * Real.exp (lam P t * mixedBracket l (t • latticeToEuclidean l) ^ P.s))
        * (∑ j : Fin d, ‖E l j‖)
        * ‖weightMulCoeff (symbolB P t) w (k - l) (η - t • latticeToEuclidean l)‖ :=
      mul_nonneg (mul_nonneg (mul_nonneg ht0 (mul_nonneg hZpownn hexpnn)) hSnn) hPsinn
    calc commSymbolBLowHighConst P * (1 + |t|)
            * (mixedBracket l (t • latticeToEuclidean l) ^ (P.sigma + 2)
                * Real.exp (lam P t * mixedBracket l (t • latticeToEuclidean l) ^ P.s))
            * (∑ j : Fin d, ‖E l j‖)
            * ‖weightMulCoeff (symbolB P t) w (k - l) (η - t • latticeToEuclidean l)‖
        = (commSymbolBLowHighConst P * 1)
            * ((1 + |t|)
              * (mixedBracket l (t • latticeToEuclidean l) ^ (P.sigma + 2)
                  * Real.exp (lam P t * mixedBracket l (t • latticeToEuclidean l) ^ P.s))
              * (∑ j : Fin d, ‖E l j‖)
              * ‖weightMulCoeff (symbolB P t) w (k - l)
                  (η - t • latticeToEuclidean l)‖) := by ring
      _ ≤ (commSymbolBRegionConst P
              * (lam P t * mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ P.s + 1))
            * ((1 + |t|)
              * (mixedBracket l (t • latticeToEuclidean l) ^ (P.sigma + 2)
                  * Real.exp (lam P t * mixedBracket l (t • latticeToEuclidean l) ^ P.s))
              * (∑ j : Fin d, ‖E l j‖)
              * ‖weightMulCoeff (symbolB P t) w (k - l)
                  (η - t • latticeToEuclidean l)‖) :=
          mul_le_mul_of_nonneg_right hfac hrest
      _ = commSymbolBRegionConst P * (1 + |t|)
            * (lam P t * mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ P.s + 1)
            * (mixedBracket l (t • latticeToEuclidean l) ^ (P.sigma + 2)
                * Real.exp (lam P t * mixedBracket l (t • latticeToEuclidean l) ^ P.s))
            * (∑ j : Fin d, ‖E l j‖)
            * ‖weightMulCoeff (symbolB P t) w (k - l)
                (η - t • latticeToEuclidean l)‖ := by ring

end

end Limit

end LandauDamping
