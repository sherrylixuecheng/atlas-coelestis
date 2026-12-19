/-
# The `HL` weight transfer, the prefactor split and the reaction term — P12 items 12–18

Layer C of the reaction packet, the *pointwise* half. Everything here is an inequality between
real numbers (or an algebraic identity in `ℝ^d`); no integral, no `[0,∞]`, no `ε`.

Four independent groups:

* **items 12–13** — the two forced coefficients `c_* = 1 − s2^{s−1}` and `θ₀ = (2/3)^s`
  (`eq:P12-cstar`, `eq:P12-thz`), and the *strict* subadditivity of the mixed bracket
  (`eq:P12-strict-subadd-bracket`) that produces the first of them;
* **item 14** (`lem:P12-transfer`, `eq:P12-KL` + `eq:P12-transfer`) — **the packet's key pointwise
  estimate**: on the `HL` region the bootstrap symbol at `(t; k, ξ)` transfers to the *density*
  symbol at `(τ; ℓ, τℓ)`, at polynomial cost `(3/2)^σ`, at the price of a Gevrey rate `c_* < 1` on
  the small bracket `⟨M⟩` and of a gain coefficient `θ₀ < 1` on the time gap `Δ = λ(τ) − λ(t)`;
* **items 15–16** (`eq:P12-prefactor-id`, `lem:P12-prefactor`) — the amplitude identity
  `ξ − kτ = k(t−τ) − w`, `w = kt − ξ`, and the bound it yields on the field pairing;
* **items 17–18** (`eq:P12-Phiinfty`/`lem:P12-profiles`, `def:P12-THL`) — the sup-profile `Φ_∞` of
  the distribution factor and its energy bound, and the definition of the reaction term `T_HL`.

## This is the `HL` sibling of `Density.symbolA_le_of_not_HL`, and reuses none of it

`Gevrey/Density/Splitting.lean:177` is P11's transfer off the `HL` region: there `⟨M⟩ ≥ ½⟨L⟩`, so
`⟨K_ξ⟩ ≤ 3⟨M⟩`, the polynomial cost is `3^σ` and the retained gain coefficient is `3^{-s}`. Item 14
is the mirror: on `HL` we have `⟨M⟩ < ½⟨L⟩`, so `⟨K_ξ⟩ ≤ (3/2)⟨L⟩`, the polynomial cost is
`(3/2)^σ` and the gain coefficient is `θ₀ = (2/3)^s`. **The constants genuinely differ and neither
statement implies the other** — the two regions are complementary, and the whole point of the split
is that the weight lands on a different factor in each.

## `s < 1` is used sharply, and is a theorem, not a hypothesis

`rem:P12-why-strict`: at `s = 1` the coefficient `ϑ_s = s2^{s−1}` equals `1`, `c_* = 1 − ϑ_s`
collapses to `0`, and the surviving Gevrey decay `e^{−c_*λ(τ)⟨M⟩^s}` of item 14 disappears — the
`ℓ`-sum of the reaction term then has nothing to converge by. So `s < 1` is not decoration. It is
nevertheless **not** a hypothesis of the `P.s`-instantiated statements below: `LDParameters` carries
`hs : s < sstar` and `hsstar : sstar ≤ 1`, so `Density.s_lt_one` derives it in one step. The
*generic* items 12 and 13, stated for a free real `s`, keep it explicitly.

## Correction C6 is carried as a named hypothesis

Item 16 uses `|Ŵ(ℓ)| ≤ C_W'|ℓ|^{-2}` (`eq:P12-HW`), which is **strictly stronger** than P11's
`eq:P11-HW` (`|ℓ|·‖Ŵ(ℓ)‖ ≤ C_W`). It appears as the explicit hypothesis `hW` on the one theorem
that needs it and is never a standing assumption of the module.

⚠ `rem:P12-prefactor-alt`: `Density.norm_sub_smul_le_two_mul` (`Splitting.lean:273`, P11's
`‖ξ−τk‖ ≤ 2⟨L⟩⟨M⟩`) is **not** the route taken here, and must not be substituted for item 16. On the
`HL` region it is strictly worse near the diagonal — at `ℓ = k`, `τ ↑ t` it tends to `⟨t⟩/|k|` while
the true amplitude tends to `0` — and the resulting kernel has an **unbounded row sum**.

## Regime

`0 ≤ τ ≤ t` throughout item 14 (antitonicity of `λ` on `[0,∞)`), `ℓ ≠ 0` in item 16 (the bound
divides by `|ℓ|`), and the `HL` region is taken at the **integration variable `ξ`**, never at
`η = kt` — correction C1, inherited verbatim from `Density.HLregion`.
-/
import Mathlib
import AnalysisBase.FunctionSpaces.GevreyScalarInequalities
import LandauDamping.Echo.Defs
import LandauDamping.Gevrey.Density.Pairing
import LandauDamping.Gevrey.Density.Profiles

open MeasureTheory
open CylinderFourier
open FieldTrace
open Geometry
open MultiIndex
open PeriodicBox
open scoped ENNReal

namespace LandauDamping.Density

variable {d : ℕ}

/-! ## Item 14a — `s < 1` for the packet's parameters -/

/-- **`P.s < 1`.** `LDParameters` carries `hs : s < sstar` and `hsstar : sstar ≤ 1`, so the
strict inequality the whole of Layer C needs is one term away. Flag F5 of the source predicts that
"nothing upstream will supply it"; P01 does.

Stated here rather than beside `LandauDamping.s_le_one` deliberately: editing
`LandauDamping/Parameters.lean` fires the `LBL-P11-a-lt-s` deferral trigger, and this packet has no
business re-opening that decision. -/
theorem s_lt_one (P : LDParameters d) : P.s < 1 := P.hs.trans_le P.hsstar

/-! ## Item 12 — the two forced coefficients -/

/-- **`eq:P12-cstar`.** `c_* = 1 − s·2^{s−1}`, the Gevrey rate that survives on the small bracket
after the `HL` transfer.

A `def`, not a parameter: the source's `\formal`(ii) records that this coefficient is **forced, not
free**. It is `1` minus the coefficient of
`GevreyScalarInequalities.rpow_add_le_add_coeff_mul_rpow`, and no smaller loss is available from
that inequality. -/
noncomputable def cstar (s : ℝ) : ℝ := 1 - s * (2 : ℝ) ^ (s - 1)

/-- **`eq:P12-thz`.** `θ₀ = (2/3)^s`, the fraction of the time gap `Δ` that survives the transfer.

Forced in the same sense as `cstar`: it comes from `⟨L⟩ ≥ (2/3)⟨K_ξ⟩` of `eq:P12-KL`, which is the
triangle inequality on the `HL` region and nothing else. -/
noncomputable def thetazero (s : ℝ) : ℝ := (2 / 3 : ℝ) ^ s

/-- `0 < c_*` for `0 < s < 1` — `sub_pos` applied to the upper half of
`GevreyScalarInequalities.strictSubaddCoeff_mem_Ioo`. **This is where `s < 1` is spent**: at `s = 1`
the coefficient is exactly `1` and `c_*` is `0`. -/
theorem cstar_pos {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) : 0 < cstar s := by
  rw [cstar, sub_pos]
  exact (GevreyScalarInequalities.strictSubaddCoeff_mem_Ioo hs0 hs1).2

/-- `c_* < 1` for `0 < s < 1`, from the lower half of `strictSubaddCoeff_mem_Ioo`. -/
theorem cstar_lt_one {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) : cstar s < 1 := by
  rw [cstar]
  exact sub_lt_self 1 (GevreyScalarInequalities.strictSubaddCoeff_mem_Ioo hs0 hs1).1

/-- `0 < θ₀` at every real `s` — the base `2/3` is positive. -/
theorem thetazero_pos (s : ℝ) : 0 < thetazero s :=
  Real.rpow_pos_of_pos (by norm_num) s

/-- `θ₀ ≤ 1` for `s ≥ 0`, since the base `2/3` is at most `1`. -/
theorem thetazero_le_one {s : ℝ} (hs0 : 0 ≤ s) : thetazero s ≤ 1 :=
  Real.rpow_le_one (by norm_num) (by norm_num) hs0

/-! ## Item 13 — strict subadditivity of the mixed bracket -/

/-- **`eq:P12-strict-subadd-bracket`.** If the second frequency pair is dominated by half the
first, the `s`-power of the mixed bracket is subadditive **with a coefficient strictly below `1`**
on the small term:

`⟨ℓ+m, η+ζ⟩^s ≤ ⟨ℓ,η⟩^s + ϑ_s·⟨m,ζ⟩^s`,   `ϑ_s = s·2^{s−1} ∈ (0,1)`.

Two steps: the triangle inequality `CylinderFourier.mixedBracket_add_le` and monotonicity of
`r ↦ r^s`, then `GevreyScalarInequalities.rpow_add_le_add_coeff_mul_rpow` at
`A = ⟨ℓ,η⟩ ≥ 1 > 0`, `B = ⟨m,ζ⟩`.

Generic in `s`, so `hs1 : s < 1` is carried explicitly here (contrast the `P.s`-instantiated
item 14, where `Density.s_lt_one` supplies it). -/
theorem mixedBracket_rpow_add_le_of_half {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (l m : LatticeVec d) (eta zeta : EuclideanSpace ℝ (Fin d))
    (hhalf : mixedBracket m zeta ≤ (1 / 2) * mixedBracket l eta) :
    mixedBracket (l + m) (eta + zeta) ^ s
      ≤ mixedBracket l eta ^ s + (s * (2 : ℝ) ^ (s - 1)) * mixedBracket m zeta ^ s := by
  have hL0 : (0 : ℝ) < mixedBracket l eta := mixedBracket_pos _ _
  have hM0 : (0 : ℝ) ≤ mixedBracket m zeta := (mixedBracket_pos _ _).le
  have hS0 : (0 : ℝ) ≤ mixedBracket (l + m) (eta + zeta) := (mixedBracket_pos _ _).le
  have htri : mixedBracket (l + m) (eta + zeta) ≤ mixedBracket l eta + mixedBracket m zeta :=
    mixedBracket_add_le l m eta zeta
  have hstep : mixedBracket (l + m) (eta + zeta) ^ s
      ≤ (mixedBracket l eta + mixedBracket m zeta) ^ s :=
    Real.rpow_le_rpow hS0 htri hs0.le
  exact hstep.trans
    (GevreyScalarInequalities.rpow_add_le_add_coeff_mul_rpow hs0 hs1 hL0 hM0 (by linarith))

/-! ## Item 14 — the mirrored weight transfer on the `HL` region -/

/-- **`eq:P12-KL`.** On the `HL` region the total bracket is controlled by the *large* one:

`⟨k,ξ⟩ ≤ ⟨ℓ,τℓ⟩ + ⟨k−ℓ, ξ−τℓ⟩ ≤ (3/2)·⟨ℓ,τℓ⟩`.

The triangle inequality `mixedBracket_add_le` at the split `k = ℓ + (k−ℓ)`, `ξ = τℓ + (ξ−τℓ)`,
together with `⟨M⟩ < ½⟨L⟩`, which is exactly `HLregion`. **Not Peetre** — the polynomial cost of
item 14 is therefore `(3/2)^σ` with no exponential constant. -/
theorem mixedBracket_le_three_halves_mul_of_HL {k l : LatticeVec d} {tau : ℝ}
    {xi : EuclideanSpace ℝ (Fin d)} (hHL : HLregion k l tau xi) :
    mixedBracket k xi ≤ (3 / 2) * mixedBracket l (tau • latticeToEuclidean l) := by
  rw [HLregion] at hHL
  have hsplitk : l + (k - l) = k := by abel
  have hsplitx : tau • latticeToEuclidean l + (xi - tau • latticeToEuclidean l) = xi := by abel
  have htri := mixedBracket_add_le l (k - l) (tau • latticeToEuclidean l)
    (xi - tau • latticeToEuclidean l)
  rw [hsplitk, hsplitx] at htri
  linarith

/-- **`lem:P12-transfer` (`eq:P12-KL` + `eq:P12-transfer`).** On the `HL` region, for `0 ≤ τ ≤ t`,

`𝖠(t; k, ξ)·e^{−λ(τ)⟨M⟩^s} ≤ (3/2)^σ·𝖠(τ; ℓ, τℓ)·e^{−c_*λ(τ)⟨M⟩^s}·e^{−θ₀Δ(t,τ)⟨k,ξ⟩^s}`,

with `𝖠 = symbolA` the bootstrap symbol `e^{λ(t)⟨·⟩^s}⟨·⟩^σ`, `⟨M⟩ = ⟨k−ℓ, ξ−τℓ⟩`,
`Δ(t,τ) = λ(τ) − λ(t) ≥ 0`, `c_* = cstar P.s` and `θ₀ = thetazero P.s`.

Stated in the **multiplied-through** form of `eq:P12-transfer`: the factor `e^{−λ(τ)⟨M⟩^s}` that the
source carries on the left is the Gevrey decay the equation's inner distribution factor supplies,
and keeping it there is what makes `c_*` — rather than `ϑ_s` — the visible coefficient.

Three moves, the source's own three paragraphs:

1. the **polynomial** factor: `⟨K_ξ⟩^σ ≤ (3/2)^σ⟨L⟩^σ` by `eq:P12-KL` and `σ ≥ 0`;
2. the **exponential** factor: strict subadditivity (item 13) gives `⟨K_ξ⟩^s ≤ ⟨L⟩^s + ϑ_s⟨M⟩^s`,
   and `λ(t) ≥ 0` with `λ(t) ≤ λ(τ)` (antitonicity on `[0,∞)`) runs the `M` leg at `λ(τ)`;
3. the **retained gain**: `λ(t)⟨L⟩^s = λ(τ)⟨L⟩^s − Δ⟨L⟩^s` and `⟨L⟩^s ≥ θ₀⟨K_ξ⟩^s`, the latter
   from `⟨L⟩ ≥ (2/3)⟨K_ξ⟩` of `eq:P12-KL`.

Collecting, `e^{ϑ_sλ(τ)⟨M⟩^s}·e^{−λ(τ)⟨M⟩^s} = e^{−c_*λ(τ)⟨M⟩^s}`, which is where `c_* = 1 − ϑ_s`
enters and why `s < 1` is used sharply (`rem:P12-transfer-why`, `find:II`/`find:III`: neither `c_*`
nor `θ₀` can be improved to `1` by re-running the proof).

Contrast `Density.symbolA_le_of_not_HL`, the `¬HL` sibling: there the weight lands on the
distribution symbol `𝖠(τ; k−ℓ, ξ−τℓ)` at cost `3^σ` and gain coefficient `3^{-s}`. Here it lands on
the **density** symbol `𝖠(τ; ℓ, τℓ)`,
which is `MATH-P11-THL`(i)'s prediction and what makes the reaction term a Schur operator on `ϱ`. -/
theorem transfer_HL (P : LDParameters d) {t tau : ℝ} (h0 : 0 ≤ tau) (hle : tau ≤ t)
    (k l : LatticeVec d) (xi : EuclideanSpace ℝ (Fin d)) (hHL : HLregion k l tau xi) :
    symbolA P t k xi
        * Real.exp (-(lam P tau)
            * mixedBracket (k - l) (xi - tau • latticeToEuclidean l) ^ P.s)
      ≤ (3 / 2 : ℝ) ^ P.sigma * symbolA P tau l (tau • latticeToEuclidean l)
          * Real.exp (-(cstar P.s * lam P tau)
              * mixedBracket (k - l) (xi - tau • latticeToEuclidean l) ^ P.s)
          * Real.exp (-(thetazero P.s * (lam P tau - lam P t)) * mixedBracket k xi ^ P.s) := by
  have hσ : (0 : ℝ) ≤ P.sigma := sigma_nonneg P
  have hs0 : (0 : ℝ) < P.s := s_pos P
  have hs1 : P.s < 1 := s_lt_one P
  have hlamt0 : (0 : ℝ) ≤ lam P t := (lam_pos P t).le
  have hgap : (0 : ℝ) ≤ lam P tau - lam P t := by
    have := (antitoneOn_lam P) (Set.mem_Ici.mpr h0) (Set.mem_Ici.mpr (le_trans h0 hle)) hle
    linarith
  -- (a) `eq:P12-KL`, and the half-bound the `HL` region *is*
  have hKL : mixedBracket k xi ≤ (3 / 2) * mixedBracket l (tau • latticeToEuclidean l) :=
    mixedBracket_le_three_halves_mul_of_HL hHL
  -- (b) strict subadditivity at the split `k = ℓ + (k−ℓ)`, `ξ = τℓ + (ξ−τℓ)`
  have hsub' := mixedBracket_rpow_add_le_of_half (d := d) hs0 hs1 l (k - l)
    (tau • latticeToEuclidean l) (xi - tau • latticeToEuclidean l) (le_of_lt hHL)
  have hsplitk : l + (k - l) = k := by abel
  have hsplitx : tau • latticeToEuclidean l + (xi - tau • latticeToEuclidean l) = xi := by abel
  rw [hsplitk, hsplitx] at hsub'
  simp only [symbolA]
  set K := mixedBracket k xi with hKdef
  set L := mixedBracket l (tau • latticeToEuclidean l) with hLdef
  set M := mixedBracket (k - l) (xi - tau • latticeToEuclidean l) with hMdef
  have hK0 : (0 : ℝ) < K := mixedBracket_pos _ _
  have hL0 : (0 : ℝ) < L := mixedBracket_pos _ _
  have hM0 : (0 : ℝ) < M := mixedBracket_pos _ _
  -- the polynomial factor
  have hpoly : K ^ P.sigma ≤ (3 / 2 : ℝ) ^ P.sigma * L ^ P.sigma := by
    calc K ^ P.sigma ≤ ((3 / 2 : ℝ) * L) ^ P.sigma := Real.rpow_le_rpow hK0.le hKL hσ
      _ = (3 / 2 : ℝ) ^ P.sigma * L ^ P.sigma := Real.mul_rpow (by norm_num) hL0.le
  -- (c) the leg that pays for the retained gain: `⟨L⟩^s ≥ θ₀⟨K_ξ⟩^s`
  have hLK : thetazero P.s * K ^ P.s ≤ L ^ P.s := by
    have h23 : (2 / 3 : ℝ) * K ≤ L := by linarith
    have hstep : ((2 / 3 : ℝ) * K) ^ P.s ≤ L ^ P.s :=
      Real.rpow_le_rpow (by positivity) h23 hs0.le
    have hthz : thetazero P.s = (2 / 3 : ℝ) ^ P.s := rfl
    rwa [Real.mul_rpow (by norm_num) hK0.le, ← hthz] at hstep
  -- the exponent inequality, all of it inside one `exp`
  have hKs : (0 : ℝ) ≤ K ^ P.s := Real.rpow_nonneg hK0.le _
  have hMs : (0 : ℝ) ≤ M ^ P.s := Real.rpow_nonneg hM0.le _
  have hϑ0 : (0 : ℝ) ≤ P.s * (2 : ℝ) ^ (P.s - 1) :=
    (GevreyScalarInequalities.strictSubaddCoeff_mem_Ioo hs0 hs1).1.le
  have hexparg : lam P t * K ^ P.s + -(lam P tau) * M ^ P.s
      ≤ lam P tau * L ^ P.s + -(cstar P.s * lam P tau) * M ^ P.s
          + -(thetazero P.s * (lam P tau - lam P t)) * K ^ P.s := by
    have e1 : lam P t * K ^ P.s
        ≤ lam P t * (L ^ P.s + (P.s * (2 : ℝ) ^ (P.s - 1)) * M ^ P.s) :=
      mul_le_mul_of_nonneg_left hsub' hlamt0
    have e2 : (0 : ℝ) ≤ (P.s * (2 : ℝ) ^ (P.s - 1)) * M ^ P.s * (lam P tau - lam P t) :=
      mul_nonneg (mul_nonneg hϑ0 hMs) hgap
    have e3 : (0 : ℝ) ≤ (lam P tau - lam P t) * (L ^ P.s - thetazero P.s * K ^ P.s) :=
      mul_nonneg hgap (by linarith)
    simp only [cstar]
    nlinarith [e1, e2, e3]
  have hexp : Real.exp (lam P t * K ^ P.s) * Real.exp (-(lam P tau) * M ^ P.s)
      ≤ Real.exp (lam P tau * L ^ P.s) * Real.exp (-(cstar P.s * lam P tau) * M ^ P.s)
          * Real.exp (-(thetazero P.s * (lam P tau - lam P t)) * K ^ P.s) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr hexparg
  calc Real.exp (lam P t * K ^ P.s) * K ^ P.sigma * Real.exp (-(lam P tau) * M ^ P.s)
      = (Real.exp (lam P t * K ^ P.s) * Real.exp (-(lam P tau) * M ^ P.s)) * K ^ P.sigma := by
        ring
    _ ≤ (Real.exp (lam P tau * L ^ P.s) * Real.exp (-(cstar P.s * lam P tau) * M ^ P.s)
            * Real.exp (-(thetazero P.s * (lam P tau - lam P t)) * K ^ P.s))
          * ((3 / 2 : ℝ) ^ P.sigma * L ^ P.sigma) := by
        refine mul_le_mul hexp hpoly (Real.rpow_nonneg hK0.le _) ?_
        positivity
    _ = (3 / 2 : ℝ) ^ P.sigma * (Real.exp (lam P tau * L ^ P.s) * L ^ P.sigma)
          * Real.exp (-(cstar P.s * lam P tau) * M ^ P.s)
          * Real.exp (-(thetazero P.s * (lam P tau - lam P t)) * K ^ P.s) := by ring

/-! ## Items 15–16 — the prefactor -/

/-- **`eq:P12-prefactor-id`.** With `w := tk − ξ`,

`ξ − τk = (t−τ)·k − w`.

Pure vector algebra in `ℝ^d`.

The source's second identity `ξ − τk = (ξ − τℓ) − τ(k−ℓ)` is **deliberately not** recorded as a
declaration: it is P11's route (`Density.norm_sub_smul_le_two_mul`), and `rem:P12-prefactor-alt`
records that on the `HL` region it is strictly worse near the diagonal and yields an unbounded row
sum. The first identity is the right one because the `HL` region controls `⟨M⟩` and does **not**
control `t − τ`. -/
theorem prefactor_split (k : LatticeVec d) (t tau : ℝ) (xi : EuclideanSpace ℝ (Fin d)) :
    xi - tau • latticeToEuclidean k
      = (t - tau) • latticeToEuclidean k - (t • latticeToEuclidean k - xi) := by
  rw [sub_smul]
  abel

/-- The amplitude of `Echo.amp`, written on plain lattice vectors: `|k·ℓ| / |ℓ|²`.

`Echo.amp` is stated on `SchurTest.Lat d = {k // k ≠ 0}`; this is the same real number spelled on
`LatticeVec d`, which is the shape items 16 and 20 meet it in (the `ℓ`-sum of `def:P12-THL` is
indexed by the subtype, the outer mode `k` is not). `latticeNorm_sq` is the whole proof. -/
theorem amp_val_eq (k l : SchurTest.Lat d) :
    Echo.amp k l
      = |∑ i : Fin d, (k.val i : ℝ) * (l.val i : ℝ)| / latticeNorm l.val ^ 2 := by
  rw [Echo.amp, latticeNorm_sq]

/-- The pairing against a field symbol, computed exactly.

`fieldSymbol W ρ ℓ = −iℓŴ(ℓ)ρ̂(ℓ)` has the *fixed* vector `ℓ` in every coordinate, so the bilinear
`cdot` factors completely:

`‖(v)·Ê(ℓ)‖ = |∑ⱼ vⱼℓⱼ|·‖Ŵ(ℓ)‖·‖ρ̂(ℓ)‖`.

An **identity**, not `norm_cdot_le`: Cauchy–Schwarz here would replace `|k·ℓ|` by `|k||ℓ|` and lose
exactly the cancellation that makes the amplitude of `eq:P12-prefactor` P06's `|k·ℓ|/|ℓ|²`. -/
theorem norm_cdot_cvec_fieldSymbol (W rho : LatticeVec d → ℂ) (l : LatticeVec d)
    (v : EuclideanSpace ℝ (Fin d)) :
    ‖cdot (cvec v) (fieldSymbol W rho l)‖
      = |∑ i : Fin d, v i * (l i : ℝ)| * (‖W l‖ * ‖rho l‖) := by
  have hsum : cdot (cvec v) (fieldSymbol W rho l)
      = ((∑ i : Fin d, v i * (l i : ℝ) : ℝ) : ℂ) * (-Complex.I * W l * rho l) := by
    rw [cdot, Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [cvec_apply, fieldSymbol_apply]
    push_cast
    ring
  have hfac : ‖(-Complex.I * W l * rho l : ℂ)‖ = ‖W l‖ * ‖rho l‖ := by
    simp
  rw [hsum, norm_mul, Complex.norm_real, Real.norm_eq_abs, hfac]

/-- Discrete Cauchy–Schwarz on `ℝ^d`, in the coordinate spelling items 16 and 20 meet it in.

Not a new inequality: it is the landed `Density.norm_cdot_le` read through the isometry
`Density.norm_cvec`, and it is stated here only because the `w`-leg of `eq:P12-prefactor` pairs two
*real* vectors while `norm_cdot_le` is stated on `ℂ^d`. -/
theorem abs_sum_mul_le (v u : EuclideanSpace ℝ (Fin d)) :
    |∑ i : Fin d, v i * u i| ≤ ‖v‖ * ‖u‖ := by
  have h : cdot (cvec v) (cvec u) = ((∑ i : Fin d, v i * u i : ℝ) : ℂ) := by
    rw [cdot, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [cvec_apply, cvec_apply, Complex.ofReal_mul]
  have h2 := norm_cdot_le (cvec v) (cvec u)
  rwa [h, Complex.norm_real, Real.norm_eq_abs, norm_cvec, norm_cvec] at h2

/-- **`lem:P12-prefactor` (`eq:P12-prefactor`).** For `ℓ ≠ 0` and `τ ≤ t`, with `w := tk − ξ`,

`‖(ξ − τk)·Ê(ℓ)‖ ≤ C_W'·[ (|k·ℓ|/|ℓ|²)(t−τ) + ‖w‖/|ℓ| ]·‖ρ̂(ℓ)‖`,

where `Ê(ℓ) = fieldSymbol W ρ̂ ℓ = −iℓŴ(ℓ)ρ̂(ℓ)`.

The first bracketed term is **exactly P06's amplitude** `Echo.amp k ℓ · (t−τ)` (see `amp_val_eq`);
the second is the `O(‖w‖)` remainder the heat kernel then integrates away. That split is the entire
content of the lemma, and it is why the majorant of item 20 is `SchC + ‖w‖·RemK` and not one kernel.

`hW` is **correction C6**, `|Ŵ(ℓ)| ≤ C_W'|ℓ|^{-2}` (`eq:P12-HW`), strictly stronger than P11's
`eq:P11-HW`; it is named and explicit, never standing. P11 already assumes it for its repair term
(`eq:P11-HW2`), so nothing new enters the packet system.

Route: `cdot (cvec v) (fieldSymbol W ρ ℓ) = −i·Ŵ(ℓ)·ρ̂(ℓ)·∑ⱼ vⱼℓⱼ`, so the norm factors exactly;
then `prefactor_split` and Cauchy–Schwarz give `|⟨v,ℓ⟩| ≤ |k·ℓ|(t−τ) + ‖w‖·|ℓ|`, and `hW` divides by
`|ℓ|²`. -/
theorem prefactor_le {C_W' : ℝ} (W rho : LatticeVec d → ℂ)
    (hW : ∀ l : LatticeVec d, l ≠ 0 → latticeNorm l ^ 2 * ‖W l‖ ≤ C_W')
    {k l : LatticeVec d} (hl : l ≠ 0) {t tau : ℝ} (htau : tau ≤ t)
    (xi : EuclideanSpace ℝ (Fin d)) :
    ‖cdot (cvec (xi - tau • latticeToEuclidean k)) (fieldSymbol W rho l)‖
      ≤ C_W' * (|∑ i : Fin d, (k i : ℝ) * (l i : ℝ)| / latticeNorm l ^ 2 * (t - tau)
          + ‖t • latticeToEuclidean k - xi‖ / latticeNorm l) * ‖rho l‖ := by
  have hl0 : (0 : ℝ) < latticeNorm l := latticeNorm_pos hl
  have hrho0 : (0 : ℝ) ≤ ‖rho l‖ := norm_nonneg _
  have hCW : latticeNorm l ^ 2 * ‖W l‖ ≤ C_W' := hW l hl
  -- `eq:P12-prefactor-id`, paired against `ℓ`
  have hS : ∑ i : Fin d, (xi - tau • latticeToEuclidean k) i * (l i : ℝ)
      = (t - tau) * (∑ i : Fin d, (k i : ℝ) * (l i : ℝ))
        - ∑ i : Fin d, (t • latticeToEuclidean k - xi) i * (l i : ℝ) := by
    rw [prefactor_split k t tau xi, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, latticeToEuclidean_apply]
    ring
  -- Cauchy–Schwarz on the `w` leg
  have hCS : |∑ i : Fin d, (t • latticeToEuclidean k - xi) i * (l i : ℝ)|
      ≤ ‖t • latticeToEuclidean k - xi‖ * latticeNorm l := by
    have h := abs_sum_mul_le (t • latticeToEuclidean k - xi) (latticeToEuclidean l)
    rw [latticeNorm]
    refine le_trans (le_of_eq ?_) h
    exact congrArg abs (Finset.sum_congr rfl fun i _ => by rw [latticeToEuclidean_apply])
  -- the triangle inequality on the paired identity
  have habs : |∑ i : Fin d, (xi - tau • latticeToEuclidean k) i * (l i : ℝ)|
      ≤ (t - tau) * |∑ i : Fin d, (k i : ℝ) * (l i : ℝ)|
        + ‖t • latticeToEuclidean k - xi‖ * latticeNorm l := by
    rw [hS]
    have htri : |(t - tau) * (∑ i : Fin d, (k i : ℝ) * (l i : ℝ))
          - ∑ i : Fin d, (t • latticeToEuclidean k - xi) i * (l i : ℝ)|
        ≤ |(t - tau) * (∑ i : Fin d, (k i : ℝ) * (l i : ℝ))|
          + |∑ i : Fin d, (t • latticeToEuclidean k - xi) i * (l i : ℝ)| := by
      simpa [Real.norm_eq_abs] using
        norm_sub_le ((t - tau) * (∑ i : Fin d, (k i : ℝ) * (l i : ℝ)))
          (∑ i : Fin d, (t • latticeToEuclidean k - xi) i * (l i : ℝ))
    have hmul : |(t - tau) * (∑ i : Fin d, (k i : ℝ) * (l i : ℝ))|
        = (t - tau) * |∑ i : Fin d, (k i : ℝ) * (l i : ℝ)| := by
      rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ t - tau)]
    linarith [htri, hCS, hmul.le, hmul.ge]
  -- assemble
  have hQ0 : (0 : ℝ) ≤ |∑ i : Fin d, (k i : ℝ) * (l i : ℝ)| / latticeNorm l ^ 2 * (t - tau)
      + ‖t • latticeToEuclidean k - xi‖ / latticeNorm l :=
    add_nonneg (mul_nonneg (div_nonneg (abs_nonneg _) (by positivity)) (by linarith))
      (div_nonneg (norm_nonneg _) hl0.le)
  have hkey : (t - tau) * |∑ i : Fin d, (k i : ℝ) * (l i : ℝ)|
        + ‖t • latticeToEuclidean k - xi‖ * latticeNorm l
      = (|∑ i : Fin d, (k i : ℝ) * (l i : ℝ)| / latticeNorm l ^ 2 * (t - tau)
          + ‖t • latticeToEuclidean k - xi‖ / latticeNorm l) * latticeNorm l ^ 2 := by
    field_simp
  calc ‖cdot (cvec (xi - tau • latticeToEuclidean k)) (fieldSymbol W rho l)‖
      = |∑ i : Fin d, (xi - tau • latticeToEuclidean k) i * (l i : ℝ)|
          * (‖W l‖ * ‖rho l‖) :=
        norm_cdot_cvec_fieldSymbol W rho l (xi - tau • latticeToEuclidean k)
    _ ≤ ((t - tau) * |∑ i : Fin d, (k i : ℝ) * (l i : ℝ)|
          + ‖t • latticeToEuclidean k - xi‖ * latticeNorm l) * (‖W l‖ * ‖rho l‖) :=
        mul_le_mul_of_nonneg_right habs (mul_nonneg (norm_nonneg _) hrho0)
    _ = (|∑ i : Fin d, (k i : ℝ) * (l i : ℝ)| / latticeNorm l ^ 2 * (t - tau)
            + ‖t • latticeToEuclidean k - xi‖ / latticeNorm l)
          * (latticeNorm l ^ 2 * ‖W l‖) * ‖rho l‖ := by
        rw [hkey]; ring
    _ ≤ (|∑ i : Fin d, (k i : ℝ) * (l i : ℝ)| / latticeNorm l ^ 2 * (t - tau)
            + ‖t • latticeToEuclidean k - xi‖ / latticeNorm l) * C_W' * ‖rho l‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCW hQ0) hrho0
    _ = C_W' * (|∑ i : Fin d, (k i : ℝ) * (l i : ℝ)| / latticeNorm l ^ 2 * (t - tau)
            + ‖t • latticeToEuclidean k - xi‖ / latticeNorm l) * ‖rho l‖ := by ring

/-! ## Item 17 — the sup-profile of the distribution factor -/

/-- **`eq:P12-Phiinfty`.** `Φ_∞ = sup_{0≤τ≤T} sup_{n∈ℤ^d} Φ^♯(τ,n)`, in `ℝ≥0∞`.

This single scalar is **the only thing P12 does with the distribution factor**
(`rem:P12-trilinear`): it is what collapses the trilinear object into a scalar Schur kernel acting
on `ϱ` alone. No discrete Young inequality, no `ℓ¹` embedding, none of P11's `ℓ`-sum machinery —
the convergence of the `ℓ`-sum is supplied instead by the Gevrey factor `e^{−c_*λ(τ)⟨M'⟩^s}` inside
the kernel. -/
noncomputable def Phiinfty (P : LDParameters d)
    (A : ℝ → (Fin d → ℕ) → FieldTrace.MixedCoeffField d d) (T : ℝ) : ℝ≥0∞ :=
  ⨆ tau : Set.Icc (0 : ℝ) T, ⨆ n : LatticeVec d, Phisharp P (fun t => A t 0) tau.1 n

/-- `ℓ^∞ ≤ ℓ²` at a single mode: `Φ^♯(τ,n) ≤ Φ^♭(τ)`.

One term of the `tsum` (`ENNReal.le_tsum`) and monotonicity of `x ↦ x^{1/2}` on `[0,∞]`. -/
theorem Phisharp_le_Phiflat (P : LDParameters d) (a : ℝ → FieldTrace.MixedCoeffField d d)
    (tau : ℝ) (n : LatticeVec d) : Phisharp P a tau n ≤ Phiflat P a tau := by
  have hterm : Phisharp P a tau n ^ 2 ≤ ∑' m : LatticeVec d, Phisharp P a tau m ^ 2 :=
    le_tsum (fun m : LatticeVec d => Phisharp P a tau m ^ 2) n
  have h2 : (Phisharp P a tau n ^ 2) ^ ((1 : ℝ) / 2) ≤ Phiflat P a tau := by
    rw [Phiflat]
    exact ENNReal.rpow_le_rpow hterm (by norm_num)
  refine le_trans (le_of_eq ?_) h2
  rw [← ENNReal.rpow_natCast (Phisharp P a tau n) 2, ← ENNReal.rpow_mul]
  norm_num

/-- **`lem:P12-profiles`, second claim (`eq:P12-Phiinfty`).** `Φ_∞ ≤ C_sup·Ener_ε(T)`.

Two steps and no new analysis: `ℓ^∞ ≤ ℓ²` at each `(τ,n)` (`Phisharp_le_Phiflat`), then the landed
`Density.Phiflat_le_Ener` at each `τ ∈ [0,T]`, whose constant is already `τ`-free — that
`τ`-freedom is bought by `FieldTrace.Csup_mono_mu`, which freezes the running Gevrey radius `λ(τ)`
at `λ̄ = λ(0)`, and it is exactly what lets the two suprema be taken.

**The hypothesis bundle is P11's, verbatim** (`Density.Nb_easy_flat_le`'s), quantified over
`τ ∈ [0,T]`: `ass:P10-D` is recorded in `Repair.lean:300` as not available to be instantiated, so
P12 carries the measurability/integrability it actually uses as named hypotheses, copied binder for
binder from `Density.Phiflat_le_Ener` — **no stronger** than P11, and no weaker.

**Fidelity.** The constant is the repo's landed `FieldTrace.Csup` (P11 item 11a's `CqCore`-based
one), not the source's closed form of `eq:P11-Csup`. -/
theorem Phiinfty_le_Ener (P : LDParameters d) (hq : d < 2 * Nat.floor P.m) {T : ℝ}
    (A : ℝ → (Fin d → ℕ) → FieldTrace.MixedCoeffField d d)
    (hvel : ∀ tau ∈ Set.Icc (0 : ℝ) T, IsVelocityMomentFamily (A tau))
    (hreg : ∀ tau ∈ Set.Icc (0 : ℝ) T, ∀ k : LatticeVec d,
      S3RegX (Nat.floor P.m) (fun ζ : Geometry.X d =>
        ((sobolevGevreyWeight (P.sigma + 1) (lam P tau) P.s k (xToEuclidean ζ) : ℝ) : ℂ)
          * A tau 0 k (xToEuclidean ζ)))
    (hL2 : ∀ tau ∈ Set.Icc (0 : ℝ) T, ∀ (k : LatticeVec d),
      ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), Integrable
        (fun ξ : EuclideanSpace ℝ (Fin d) =>
          (sobolevGevreyWeight (P.sigma + 1) (lam P tau) P.s k ξ * ‖A tau α k ξ‖) ^ 2))
    (hfin : ∀ tau ∈ Set.Icc (0 : ℝ) T, ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P tau) P.s)
        (mixedCoeffUncurry (A tau α)) ≠ ⊤)
    (hbddE : BddAbove ((fun t => ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      gevreyNormB P t (mixedCoeffUncurry (A t α))) '' Set.Icc 0 T)) :
    Phiinfty P A T
      ≤ ENNReal.ofReal (Csup d (Nat.floor P.m) (lam P 0) P.s (P.sigma + 1)
          * Ener_eps P (fun t α => mixedCoeffUncurry (A t α)) T) := by
  rw [Phiinfty]
  refine iSup_le fun tau => iSup_le fun n => ?_
  refine le_trans (Phisharp_le_Phiflat P (fun t => A t 0) tau.1 n) ?_
  exact Phiflat_le_Ener P hq tau.2.1 tau.2.2 A (hvel tau.1 tau.2) (hreg tau.1 tau.2)
    (hL2 tau.1 tau.2) (hfin tau.1 tau.2) hbddE

/-! ## Item 18 — the reaction term `T_HL` -/

set_option linter.unusedVariables false in
/-- **`def:P12-THL` (`eq:P12-THL`).** The reaction term, i.e. the `HL` summand of the exact source:

`T_HL(t,k) = −∫₀^t ∫_{ℝ^d} Θ_ε(tk−ξ)·r(k,ξ)·i(ξ−kτ)`
`  ·∑_{ℓ≠0} 1_{HL}·Ê(τ,ℓ)·ς_ε(k−ℓ, ξ−τℓ)·f̂_{k−ℓ}(τ, ξ−τℓ) dξ dτ`.

**There is no landed definition of `T_HL` anywhere else**: `Density.assembly_flat` takes it
abstractly, constrained only by its `hsplit`. This is that missing definition, built
character-for-character from `Density.Nb_easy_flat_le`'s `hsplit` integrand, with exactly two
changes:

* `Set.indicator {p | ¬ HLregion k ℓ τ p}` becomes `Set.indicator {p | HLregion k ℓ τ p}` — the two
  are the complementary halves of `lem:P11-partition`, and P11 bounds the *other* one;
* the concrete outer factor `Π_ε(k)·ς_ε(k,ξ)` becomes the **generic** `r k ξ`.

The genericity is **correction C2** and is deliberate: `r` is an arbitrary factor with `‖r k ξ‖ ≤ 1`
(the only property any step uses), so every theorem about `THL` lands once for both instances the
source names — `r = ς_ε(k,·)²` (P11 `eq:P11-Hnl`, the unrepaired model) and `r = Π_ε(k)ς_ε(k,·)`
(P11 `eq:P11-Hnl-flat`, the adopted repair). `Density.Nb_easy_le` already takes its outer factor
generically, so this matches the landed pattern exactly.

The **inner** `ς_ε(k−ℓ, ξ−τℓ)` is untouched: it comes from the equation's inner `S_ε` and is not
part of the regularizer choice.

`ass:P10-D` is *not* assumed here — no hypothesis at all is: this is a definition, and every
theorem about it carries the measurability/summability it uses explicitly (`R9(b)`).

`P` is carried for signature fidelity with `eq:P12-THL`'s ambient packet and for uniformity with
every theorem about `T_HL`; the *integrand* does not mention it, so `linter.unusedVariables` is
switched off for this declaration alone. -/
noncomputable def THL (P : LDParameters d) (eps : ℝ) (W : LatticeVec d → ℂ)
    (rho : ℝ → LatticeVec d → ℂ) (A : ℝ → FieldTrace.MixedCoeffField d d)
    (r : LatticeVec d → EuclideanSpace ℝ (Fin d) → ℂ) (t : ℝ) (k : LatticeVec d) : ℂ :=
  -∫ tau in Set.Ioc (0 : ℝ) t, ∫ xi : EuclideanSpace ℝ (Fin d),
    (thetaepsHeat eps (t • latticeToEuclidean k - xi) : ℂ)
      * r k xi
      * ∑' l : {l : LatticeVec d // l ≠ 0},
          Set.indicator {p : EuclideanSpace ℝ (Fin d) | HLregion k l.1 tau p}
              (1 : EuclideanSpace ℝ (Fin d) → ℂ) xi
            * cdot ((Complex.I : ℂ) • cvec (xi - tau • latticeToEuclidean k))
                (fieldSymbol W (rho tau) l.1)
            * ((sepsSymbol eps (k - l.1) (xi - tau • latticeToEuclidean l.1) : ℝ) : ℂ)
            * A tau (k - l.1) (xi - tau • latticeToEuclidean l.1)

end LandauDamping.Density
