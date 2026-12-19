import Mathlib
import AnalysisBase.HarmonicAnalysis.Cylinder.Trilinear.FieldBound
import LandauDamping.Base.GevreySymbol.Split
import LandauDamping.Gevrey.Symbols
import LandauDamping.Gevrey.Radius
import LandauDamping.Gevrey.Nonlinear.Regions
import LandauDamping.Volterra.Resolvent.Scalars

/-!
# The frequency splitting, the weight transfer and the prefactor — P11 items 15, 16, 17

Layer C of the density source. Three independent facts, all pointwise and all in `ℝ`:

* **item 15** (`def:P11-frequencies`, `def:P11-split`, `lem:P11-partition`) — the three-way
  frequency split of the `ℓ`-sum into `HL`, `LH` and `HH`, and the only fact about it any later
  item uses: `1_{LH} + 1_{HH} = 1_{HL^c}`;
* **item 16** (`lem:P11-transfer`, `eq:P11-KM`, `eq:P11-transfer`) — off the `HL` region the
  bootstrap symbol at time `t` and frequency `(k,ξ)` transfers to the product of the two
  symbols at time `τ`, at cost `3^σ` and **no Gevrey constant**, retaining the gain
  `e^{-3^{-s}Δ⟨k,ξ⟩^s}`;
* **item 17** (`lem:P11-prefactor`, `lem:P11-field`, `eq:P11-HW`) — the two elementary bounds the
  majorant needs: the shifted-argument prefactor and the field symbol.

## Corrections C1 and C2, both binding

**C1.** The regions are defined at the **integration variable `ξ`**, never at `η = kt`. That is
why `HLregion` takes `xi` and not `t`, and it is what P12 inherits for `T_HL`
(`MATH-P11-THL`(iii)).

**C2.** No later item mentions `LH` or `HH` again: everything downstream is stated on the
complement of `HL`, which is exactly what `indicator_LH_add_indicator_HH` is for. Item 16 is
therefore stated with the hypothesis `¬ HLregion …` and not with a disjunction.

## Where the transfer's cost comes from

`rem:P11-one-lemma`: off `HL` we have `⟨M⟩ ≥ (1/2)⟨L⟩`, hence `⟨K⟩ ≤ ⟨L⟩ + ⟨M⟩ ≤ 3⟨M⟩` — the
triangle inequality, not Peetre, so the polynomial cost is `3^σ` and there is **no** exponential
constant. The exponential is handled by subadditivity (`lem:P11-bracket`(iii)) on the `L` leg and
by antitonicity of `λ` on the `M` leg, and the *residual* `e^{-θ_s Δ⟨K⟩^s}` with
`θ_s = 3^{-s}` is kept: it is what `lem:P11-timegap` (item 18) spends.

⚠ `TOOL-estimate-lint-bracket`: two of that server's bracket rules are false under this project's
`⟨x⟩ = (1+|x|²)^{1/2}` convention. Items 16 and 17 must not be closed by citing them, and are not.

## Regime

`P : LDParameters d` throughout; `0 ≤ τ ≤ t` for item 16 (antitonicity of `λ` on `[0,∞)`), and
`ℓ ≠ 0` for item 17's prefactor — that is where `lem:P11-bracket`(vi) is spent and the bound is
false without it.
-/

open CylinderFourier
open LandauDamping
open PeriodicBox

namespace LandauDamping.Density

variable {d : ℕ}

/-! ## Item 15 — the frequency regions and the partition -/

/-- **`def:P11-frequencies`, the `HL` region** (high `L`, low `M`): at time `τ`, mode split
`k = ℓ + (k−ℓ)` and integration variable `ξ`,

`⟨k−ℓ, ξ−τℓ⟩ < (1/2)·⟨ℓ, τℓ⟩`.

**Correction C1 is in the signature**: the region is defined at `ξ`, never at `η = kt`. -/
def HLregion (k l : LatticeVec d) (tau : ℝ) (xi : EuclideanSpace ℝ (Fin d)) : Prop :=
  mixedBracket (k - l) (xi - tau • latticeToEuclidean l)
    < (1 / 2) * mixedBracket l (tau • latticeToEuclidean l)

/-- **`def:P11-frequencies`, the `LH` region** (low `L`, high `M`) — the mirror of `HLregion`. -/
def LHregion (k l : LatticeVec d) (tau : ℝ) (xi : EuclideanSpace ℝ (Fin d)) : Prop :=
  mixedBracket l (tau • latticeToEuclidean l)
    < (1 / 2) * mixedBracket (k - l) (xi - tau • latticeToEuclidean l)

/-- **`def:P11-split`, the `HH` region** — neither `HL` nor `LH`: the two brackets are comparable
within a factor `2`. Named for the record; `lem:P11-partition` is what is actually used. -/
def HHregion (k l : LatticeVec d) (tau : ℝ) (xi : EuclideanSpace ℝ (Fin d)) : Prop :=
  ¬ HLregion k l tau xi ∧ ¬ LHregion k l tau xi

/-- **`HL` and `LH` are disjoint.** If `⟨M⟩ < ½⟨L⟩` and `⟨L⟩ < ½⟨M⟩` then `⟨M⟩ < ¼⟨M⟩`, which
contradicts `⟨M⟩ ≥ 1 > 0`. Note the mixed bracket is `≥ 1` and never `0`, so no degenerate case
survives. -/
theorem not_HL_and_LH (k l : LatticeVec d) (tau : ℝ) (xi : EuclideanSpace ℝ (Fin d)) :
    ¬ (HLregion k l tau xi ∧ LHregion k l tau xi) := by
  rintro ⟨hHL, hLH⟩
  rw [HLregion] at hHL
  rw [LHregion] at hLH
  have hM : (1 : ℝ) ≤ mixedBracket (k - l) (xi - tau • latticeToEuclidean l) :=
    one_le_mixedBracket _ _
  have hL : (1 : ℝ) ≤ mixedBracket l (tau • latticeToEuclidean l) :=
    one_le_mixedBracket _ _
  linarith

/-- **`not_HL_iff`** — the complement of `HL` is `LH ∪ HH`, which is what makes
`lem:P11-partition` an identity of indicators rather than an inequality. -/
theorem not_HL_iff (k l : LatticeVec d) (tau : ℝ) (xi : EuclideanSpace ℝ (Fin d)) :
    ¬ HLregion k l tau xi ↔ (LHregion k l tau xi ∨ HHregion k l tau xi) := by
  constructor
  · intro hHL
    by_cases hLH : LHregion k l tau xi
    · exact Or.inl hLH
    · exact Or.inr ⟨hHL, hLH⟩
  · rintro (hLH | ⟨hHL, -⟩)
    · intro hHL
      exact not_HL_and_LH k l tau xi ⟨hHL, hLH⟩
    · exact hHL

/-- **`lem:P11-partition` (`eq:P11-partition`).** The two pieces the packet keeps sum to the
indicator of the complement of `HL`:

`1_{LH}(ℓ) + 1_{HH}(ℓ) = 1_{HL^c}(ℓ)`.

This is **correction C2 made usable**: after it, no later item mentions `LH` or `HH` again, and
item 16 can be stated with the single hypothesis `¬ HLregion …`. Disjointness
(`not_HL_and_LH`) is what makes the left side never `2`. -/
theorem indicator_LH_add_indicator_HH (k : LatticeVec d) (tau : ℝ)
    (xi : EuclideanSpace ℝ (Fin d)) (l : LatticeVec d) :
    Set.indicator {q : LatticeVec d | LHregion k q tau xi} (fun _ => (1 : ℝ)) l
        + Set.indicator {q : LatticeVec d | HHregion k q tau xi} (fun _ => (1 : ℝ)) l
      = Set.indicator {q : LatticeVec d | ¬ HLregion k q tau xi} (fun _ => (1 : ℝ)) l := by
  classical
  simp only [Set.indicator_apply, Set.mem_setOf_eq]
  by_cases hHL : HLregion k l tau xi
  · have hLH : ¬ LHregion k l tau xi := fun h => not_HL_and_LH k l tau xi ⟨hHL, h⟩
    have hHH : ¬ HHregion k l tau xi := fun h => h.1 hHL
    rw [if_neg hLH, if_neg hHH, if_neg (not_not_intro hHL)]
    ring
  · by_cases hLH : LHregion k l tau xi
    · have hHH : ¬ HHregion k l tau xi := fun h => h.2 hLH
      rw [if_pos hLH, if_neg hHH, if_pos hHL]
      ring
    · have hHH : HHregion k l tau xi := ⟨hHL, hLH⟩
      rw [if_neg hLH, if_pos hHH, if_pos hHL]
      ring

/-! ## Item 16 — the weight transfer off `HL` -/

/-- **`eq:P11-KM`.** Off the `HL` region the total bracket is controlled by the *small* one:

`⟨k, ξ⟩ ≤ 3·⟨k−ℓ, ξ−τℓ⟩`.

The triangle inequality `⟨K⟩ ≤ ⟨L⟩ + ⟨M⟩` (`mixedBracket_add_le`, at the split
`k = ℓ + (k−ℓ)`, `ξ = τℓ + (ξ−τℓ)`) together with `⟨L⟩ ≤ 2⟨M⟩`, which is exactly the negation
of `HL`. **Not Peetre** — that is why the polynomial cost of the transfer is `3^σ` and there is
no exponential constant (`rem:P11-one-lemma`). -/
theorem mixedBracket_le_three_mul_of_not_HL {k l : LatticeVec d} {tau : ℝ}
    {xi : EuclideanSpace ℝ (Fin d)} (hreg : ¬ HLregion k l tau xi) :
    mixedBracket k xi ≤ 3 * mixedBracket (k - l) (xi - tau • latticeToEuclidean l) := by
  rw [HLregion, not_lt] at hreg
  have hsplitk : l + (k - l) = k := by abel
  have hsplitx : tau • latticeToEuclidean l + (xi - tau • latticeToEuclidean l) = xi := by abel
  have htri := mixedBracket_add_le l (k - l) (tau • latticeToEuclidean l)
    (xi - tau • latticeToEuclidean l)
  rw [hsplitk, hsplitx] at htri
  linarith

/-- **`lem:P11-transfer` (`eq:P11-transfer`).** Off the `HL` region, for `0 ≤ τ ≤ t`,

`𝖠(t; k, ξ) ≤ 3^σ · (𝖠(τ; ℓ, τℓ)/⟨ℓ,τℓ⟩^σ) · 𝖠(τ; k−ℓ, ξ−τℓ) · e^{-3^{-s}(λ(τ)−λ(t))⟨k,ξ⟩^s}`,

with `𝖠 = symbolA` the bootstrap symbol `e^{λ(t)⟨·⟩^s}⟨·⟩^σ`.

Three moves, in the source's order:

1. the **polynomial** factor: `⟨K⟩^σ ≤ 3^σ⟨M⟩^σ` by `eq:P11-KM`;
2. the **exponential** factor at radius `λ(τ)`: subadditivity `⟨K⟩^s ≤ ⟨L⟩^s + ⟨M⟩^s`
   (`lem:P11-bracket`(iii), i.e. the landed `mixedBracket_rpow_add_le`) scaled by `λ(τ) ≥ 0`;
3. the **retained gain**: `λ(t) = λ(τ) − Δ` with `Δ = λ(τ) − λ(t) ≥ 0` by antitonicity of `λ`
   on `[0,∞)` (`antitoneOn_lam`), and `⟨M⟩^s ≥ (⟨K⟩/3)^s = 3^{-s}⟨K⟩^s`, so the `M` leg is run at
   `λ(τ)` and the leftover `−Δ·3^{-s}⟨K⟩^s` is kept.

The division by `⟨ℓ,τℓ⟩^σ` on the right is the source's own normalization: the `L` leg
contributes only its Gevrey factor, its polynomial factor having been absorbed into `3^σ⟨M⟩^σ`.
**The transfer costs `3^σ` and no Gevrey constant.** -/
theorem symbolA_le_of_not_HL (P : LDParameters d) {t tau : ℝ} (h0 : 0 ≤ tau) (hle : tau ≤ t)
    (k l : LatticeVec d) (xi : EuclideanSpace ℝ (Fin d)) (hreg : ¬ HLregion k l tau xi) :
    symbolA P t k xi
      ≤ 3 ^ P.sigma
          * (symbolA P tau l (tau • latticeToEuclidean l)
              / mixedBracket l (tau • latticeToEuclidean l) ^ P.sigma)
          * symbolA P tau (k - l) (xi - tau • latticeToEuclidean l)
          * Real.exp (-((3 : ℝ) ^ (-P.s) * (lam P tau - lam P t) * mixedBracket k xi ^ P.s)) := by
  have hσ : (0 : ℝ) ≤ P.sigma := sigma_nonneg P
  have hs0 : (0 : ℝ) < P.s := s_pos P
  have hs1 : P.s ≤ 1 := s_le_one P
  have hlam : (0 : ℝ) ≤ lam P tau := (lam_pos P tau).le
  simp only [symbolA]
  set K := mixedBracket k xi with hKdef
  set L := mixedBracket l (tau • latticeToEuclidean l) with hLdef
  set M := mixedBracket (k - l) (xi - tau • latticeToEuclidean l) with hMdef
  have hK1 : (1 : ℝ) ≤ K := one_le_mixedBracket _ _
  have hL1 : (1 : ℝ) ≤ L := one_le_mixedBracket _ _
  have hM1 : (1 : ℝ) ≤ M := one_le_mixedBracket _ _
  have hK0 : (0 : ℝ) < K := lt_of_lt_of_le zero_lt_one hK1
  have hL0 : (0 : ℝ) < L := lt_of_lt_of_le zero_lt_one hL1
  have hM0 : (0 : ℝ) < M := lt_of_lt_of_le zero_lt_one hM1
  -- (0) the time gap is nonnegative
  have hgap : 0 ≤ lam P tau - lam P t := by
    have := (antitoneOn_lam P) (Set.mem_Ici.mpr h0) (Set.mem_Ici.mpr (le_trans h0 hle)) hle
    linarith
  -- (1) the polynomial factor
  have hKM : K ≤ 3 * M := mixedBracket_le_three_mul_of_not_HL hreg
  have hpoly : K ^ P.sigma ≤ 3 ^ P.sigma * M ^ P.sigma := by
    calc K ^ P.sigma ≤ (3 * M) ^ P.sigma := Real.rpow_le_rpow hK0.le hKM hσ
      _ = 3 ^ P.sigma * M ^ P.sigma := Real.mul_rpow (by norm_num) hM0.le
  -- (2) `s`-power subadditivity at the split `k = ℓ + (k−ℓ)`, `ξ = τℓ + (ξ−τℓ)`
  have hsub : K ^ P.s ≤ L ^ P.s + M ^ P.s := by
    have hsplitk : l + (k - l) = k := by abel
    have hsplitx : tau • latticeToEuclidean l + (xi - tau • latticeToEuclidean l) = xi := by abel
    have h := mixedBracket_rpow_add_le (d := d) (n := d) hs0.le hs1 l (k - l)
      (tau • latticeToEuclidean l) (xi - tau • latticeToEuclidean l)
    rw [hsplitk, hsplitx] at h
    exact h
  -- (3) `⟨M⟩^s ≥ 3^{-s}⟨K⟩^s`, the leg that pays for the retained gain
  have hMK : (3 : ℝ) ^ (-P.s) * K ^ P.s ≤ M ^ P.s := by
    have h1 : K ^ P.s ≤ (3 * M) ^ P.s := Real.rpow_le_rpow hK0.le hKM hs0.le
    have h2 : ((3 : ℝ) * M) ^ P.s = 3 ^ P.s * M ^ P.s := Real.mul_rpow (by norm_num) hM0.le
    have h3 : (3 : ℝ) ^ (-P.s) * 3 ^ P.s = 1 := by
      rw [← Real.rpow_add (by norm_num)]
      simp
    have h4 : (0 : ℝ) < (3 : ℝ) ^ (-P.s) := Real.rpow_pos_of_pos (by norm_num) _
    calc (3 : ℝ) ^ (-P.s) * K ^ P.s ≤ 3 ^ (-P.s) * (3 ^ P.s * M ^ P.s) := by
          rw [← h2]; exact mul_le_mul_of_nonneg_left h1 h4.le
      _ = ((3 : ℝ) ^ (-P.s) * 3 ^ P.s) * M ^ P.s := by ring
      _ = M ^ P.s := by rw [h3, one_mul]
  -- the exponential comparison, all of it inside one `exp`
  have hexparg : lam P t * K ^ P.s
      ≤ lam P tau * L ^ P.s + lam P tau * M ^ P.s
          + -((3 : ℝ) ^ (-P.s) * (lam P tau - lam P t) * K ^ P.s) := by
    have hstep : lam P tau * K ^ P.s ≤ lam P tau * L ^ P.s + lam P tau * M ^ P.s := by
      calc lam P tau * K ^ P.s ≤ lam P tau * (L ^ P.s + M ^ P.s) :=
            mul_le_mul_of_nonneg_left hsub hlam
        _ = lam P tau * L ^ P.s + lam P tau * M ^ P.s := by ring
    have hθ1 : (3 : ℝ) ^ (-P.s) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
    have hKp0 : (0 : ℝ) ≤ K ^ P.s := Real.rpow_nonneg hK0.le _
    have hDK : (0 : ℝ) ≤ (lam P tau - lam P t) * K ^ P.s := mul_nonneg hgap hKp0
    have hkey : (3 : ℝ) ^ (-P.s) * (lam P tau - lam P t) * K ^ P.s
        ≤ (lam P tau - lam P t) * K ^ P.s := by
      nlinarith [hDK, hθ1]
    nlinarith [hstep, hkey]
  have hexp : Real.exp (lam P t * K ^ P.s)
      ≤ Real.exp (lam P tau * L ^ P.s) * Real.exp (lam P tau * M ^ P.s)
          * Real.exp (-((3 : ℝ) ^ (-P.s) * (lam P tau - lam P t) * K ^ P.s)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr hexparg
  -- assemble; the `L`-leg's polynomial factor cancels against the division
  rw [mul_div_assoc, div_self (Real.rpow_pos_of_pos hL0 P.sigma).ne', mul_one]
  calc Real.exp (lam P t * K ^ P.s) * K ^ P.sigma
      ≤ (Real.exp (lam P tau * L ^ P.s) * Real.exp (lam P tau * M ^ P.s)
            * Real.exp (-((3 : ℝ) ^ (-P.s) * (lam P tau - lam P t) * K ^ P.s)))
          * (3 ^ P.sigma * M ^ P.sigma) := by
        refine mul_le_mul hexp hpoly (Real.rpow_nonneg hK0.le _) ?_
        positivity
    _ = 3 ^ P.sigma * Real.exp (lam P tau * L ^ P.s)
          * (Real.exp (lam P tau * M ^ P.s) * M ^ P.sigma)
          * Real.exp (-((3 : ℝ) ^ (-P.s) * (lam P tau - lam P t) * K ^ P.s)) := by ring

/-! ## Item 17 — the prefactor and the field -/

/-- **`lem:P11-prefactor`.** For `ℓ ≠ 0` and `τ ≥ 0`,

`‖ξ − τk‖ ≤ 2·⟨ℓ, τℓ⟩·⟨k−ℓ, ξ−τℓ⟩`.

Write `ξ − τk = (ξ − τℓ) − τ(k−ℓ)`. Then `‖ξ−τℓ‖ ≤ ⟨M⟩` and `|k−ℓ| ≤ ⟨M⟩`
(`norm_le_mixedBracket`, `latticeNorm_le_mixedBracket`), and `τ ≤ ⟨L⟩` — **this is where
`lem:P11-bracket`(vi) and hence `ℓ ≠ 0` are spent.** With `⟨L⟩ ≥ 1` the two terms combine to
`2⟨L⟩⟨M⟩`.

The bound is false at `ℓ = 0`: there `⟨L⟩ = 1` while the left side grows linearly in `τ`. -/
theorem norm_sub_smul_le_two_mul (k : LatticeVec d) {l : LatticeVec d} (hl : l ≠ 0) {tau : ℝ}
    (htau : 0 ≤ tau) (xi : EuclideanSpace ℝ (Fin d)) :
    ‖xi - tau • latticeToEuclidean k‖
      ≤ 2 * mixedBracket l (tau • latticeToEuclidean l)
          * mixedBracket (k - l) (xi - tau • latticeToEuclidean l) := by
  set L := mixedBracket l (tau • latticeToEuclidean l) with hLdef
  set M := mixedBracket (k - l) (xi - tau • latticeToEuclidean l) with hMdef
  have hL1 : (1 : ℝ) ≤ L := one_le_mixedBracket _ _
  have hM1 : (1 : ℝ) ≤ M := one_le_mixedBracket _ _
  -- the algebraic split `ξ − τk = (ξ − τℓ) − τ(k−ℓ)`
  have hsplit : xi - tau • latticeToEuclidean k
      = (xi - tau • latticeToEuclidean l) - tau • latticeToEuclidean (k - l) := by
    rw [latticeToEuclidean_sub, smul_sub]
    abel
  have htri : ‖xi - tau • latticeToEuclidean k‖
      ≤ ‖xi - tau • latticeToEuclidean l‖ + ‖tau • latticeToEuclidean (k - l)‖ := by
    rw [hsplit]
    exact norm_sub_le _ _
  have hfirst : ‖xi - tau • latticeToEuclidean l‖ ≤ M := norm_le_mixedBracket _ _
  have hsecond : ‖tau • latticeToEuclidean (k - l)‖ ≤ L * M := by
    have hnorm : ‖tau • latticeToEuclidean (k - l)‖ = tau * latticeNorm (k - l) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg htau, latticeNorm]
    have hlat : latticeNorm (k - l) ≤ M := latticeNorm_le_mixedBracket _ _
    have htauL : tau ≤ L := le_mixedBracket_onLine hl tau
    rw [hnorm]
    exact mul_le_mul htauL hlat (latticeNorm_nonneg _) (by linarith)
  nlinarith [htri, hfirst, hsecond]

/-- **`lem:P11-field` (`eq:P11-HW`).** With `(H_W)` in the form
`sup_{ℓ≠0} |ℓ|·‖Ŵ(ℓ)‖ ≤ C_W` — **correction C3, and strictly weaker than both P00's and P03's
hypotheses** — the field symbol obeys

`‖Ê(ℓ)‖ ≤ C_W·‖ρ̂(ℓ)‖`   for every `ℓ ≠ 0`.

`fieldSymbol W ρ ℓ = −i·ℓ·Ŵ(ℓ)·ρ̂(ℓ)`, whose norm is `|ℓ|·‖Ŵ(ℓ)‖·‖ρ̂(ℓ)‖`
(`CylinderFourier.norm_fieldSymbol`), so this is `hW` multiplied by `‖ρ̂(ℓ)‖ ≥ 0` and nothing else.

Compare the landed `LandauDamping.norm_fieldSymbol_le_mul_norm`, which reaches the same
conclusion from P07's `ass:P07-W` decay `‖Ŵ(k)‖ ≤ C_W|k|^{-(1+γ_W)}`: that hypothesis implies
this one (at `γ_W ≥ 0`, via `|k| ≥ 1`) and is not implied by it, so the version here is the
general one and is the one P11 carries. -/
theorem norm_fieldSymbol_le_of_sup {C_W : ℝ} (W rho : LatticeVec d → ℂ)
    (hW : ∀ l : LatticeVec d, l ≠ 0 → latticeNorm l * ‖W l‖ ≤ C_W) {l : LatticeVec d}
    (hl : l ≠ 0) : ‖fieldSymbol W rho l‖ ≤ C_W * ‖rho l‖ := by
  rw [norm_fieldSymbol]
  exact mul_le_mul_of_nonneg_right (hW l hl) (norm_nonneg _)

/-! ## Item 18 — the time gap becomes polynomial decay in `t`

`lem:P11-timegap` is where the transfer's retained gain `e^{-θ_s Δ⟨K_ξ⟩^s}` is spent. The output is
`⟨t⟩^{-2}`, and the `-2` is not a choice: it is forced by

    α = (b+2)/(s-a),      b + aα - sα = b - (s-a)α = b - (b+2) = -2.

⚠ `sec:P11-machine`(5) records the error this replaces: the first draft used `α = (b+1)/(s-a)`,
which passes the **row** Schur supremum of `lem:P11-time-schur-kernels` and **fails the
column** one, because `∫_{2τ}^∞ ⟨t⟩^{-1} dt` diverges. Both Schur directions are
separate items and must not be collapsed.

`a < s` is carried explicitly (`LBL-P11-a-lt-s`, and the source's own `N6` instruction): at `a ≥ s`
no `α` makes `eq:P11-timegap` true, and `LDParameters` does not carry `a < s`. -/

/-- **`eq:P11-alpha`.** `α = (b+2)/(s-a)`. -/
noncomputable def alphaP11 (P : LDParameters d) : ℝ := (P.b + 2) / (P.s - P.a)

theorem alphaP11_pos (P : LDParameters d) (has : P.a < P.s) : 0 < alphaP11 P := by
  rw [alphaP11]
  exact div_pos (by linarith [P.hb]) (by linarith)

/-- The exponent identity that forces `α`: `(s-a)·α = b+2`. -/
theorem sub_mul_alphaP11 (P : LDParameters d) (has : P.a < P.s) :
    (P.s - P.a) * alphaP11 P = P.b + 2 := by
  have hne : P.s - P.a ≠ 0 := sub_ne_zero_of_ne (ne_of_gt has)
  rw [alphaP11]
  field_simp

/-- **`t/⟨t⟩ ≥ 2/√5` for `t > 2`** — the step that turns the landed time-gap lemma's
`(t-τ)/⟨t⟩` into a constant. The content is `4(1+t²) ≤ 5t²`, i.e. `4 ≤ t²`. -/
theorem two_mul_jbr_le_mul_sqrt_five {t : ℝ} (ht : 2 < t) : 2 * jbr t ≤ t * Real.sqrt 5 := by
  have ht0 : (0 : ℝ) < t := by linarith
  have hjt : (0 : ℝ) < jbr t := jbr_pos t
  have h5 : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hjsq : jbr t ^ 2 = 1 + t ^ 2 := by
    rw [jbr_real, Real.sq_sqrt (by positivity)]
  have hA : (0 : ℝ) ≤ 2 * jbr t := by positivity
  have hB : (0 : ℝ) ≤ t * Real.sqrt 5 := by positivity
  have hsq : (2 * jbr t) ^ 2 ≤ (t * Real.sqrt 5) ^ 2 := by
    rw [mul_pow, mul_pow, hjsq, hsq5]
    nlinarith
  have h := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq hA, Real.sqrt_sq hB] at h

/-- **Step 1 of `lem:P11-timegap`.** For `t > 2` and `0 ≤ τ < t/2`, the Gevrey gap is bounded below
by a constant times `⟨τ⟩^{-a}`, with **no `t` left**:

`λ(τ) - λ(t) ≥ (aδ/(4√5))·⟨τ⟩^{-a}`.

Three inputs: the landed `lam_sub_ge_timegap_quarter` (whose `1 ≤ t` gate is supplied by `t > 2`), the
half-time hypothesis `t - τ > t/2`, and `2⟨t⟩ ≤ t√5`. -/
theorem lam_sub_ge_const_mul (P : LDParameters d) {t tau : ℝ} (ht : 2 < t) (h0 : 0 ≤ tau)
    (hhalf : tau < t / 2) :
    P.a * P.delta / (4 * Real.sqrt 5) * jbr tau ^ (-P.a) ≤ lam P tau - lam P t := by
  have ht0 : (0 : ℝ) < t := by linarith
  have htaut : tau ≤ t := by linarith
  have hjt : (0 : ℝ) < jbr t := jbr_pos t
  have hjtau : (0 : ℝ) < jbr tau := jbr_pos tau
  have hjtaua : (0 : ℝ) < jbr tau ^ P.a := Real.rpow_pos_of_pos hjtau _
  have h5 : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have had : (0 : ℝ) < P.a * P.delta := mul_pos P.ha_lo P.hdelta
  have hgap := lam_sub_ge_timegap_quarter P (by linarith : (1 : ℝ) ≤ t) h0 htaut
  refine le_trans ?_ hgap
  -- the `t`-only comparison: `c₂·⟨t⟩ ≤ (aδ/4)(t-τ)`
  have hcross := two_mul_jbr_le_mul_sqrt_five ht
  have hsub : jbr t ≤ Real.sqrt 5 * (t - tau) := by
    nlinarith [mul_nonneg h5.le (by linarith : (0 : ℝ) ≤ 2 * (t - tau) - t), hcross]
  have h3 : P.a * P.delta * jbr t ≤ P.a * P.delta * (Real.sqrt 5 * (t - tau)) :=
    mul_le_mul_of_nonneg_left hsub had.le
  have hstep : P.a * P.delta / (4 * Real.sqrt 5) * jbr t ≤ P.a * P.delta / 4 * (t - tau) := by
    have hmul : P.a * P.delta / (4 * Real.sqrt 5) * jbr t * (4 * Real.sqrt 5)
        ≤ P.a * P.delta / 4 * (t - tau) * (4 * Real.sqrt 5) := by
      have hL : P.a * P.delta / (4 * Real.sqrt 5) * jbr t * (4 * Real.sqrt 5)
          = P.a * P.delta * jbr t := by field_simp
      have hR : P.a * P.delta / 4 * (t - tau) * (4 * Real.sqrt 5)
          = P.a * P.delta * (Real.sqrt 5 * (t - tau)) := by field_simp
      rw [hL, hR]
      exact h3
    exact le_of_mul_le_mul_right hmul (by positivity)
  -- divide by `⟨t⟩`, then transport through `⟨τ⟩^{-a} = (⟨τ⟩^a)⁻¹`
  have hstep' : P.a * P.delta / (4 * Real.sqrt 5)
      ≤ P.a * P.delta / 4 * (t - tau) * (jbr t)⁻¹ := by
    have h := mul_le_mul_of_nonneg_right hstep (by positivity : (0 : ℝ) ≤ (jbr t)⁻¹)
    calc P.a * P.delta / (4 * Real.sqrt 5)
        = P.a * P.delta / (4 * Real.sqrt 5) * jbr t * (jbr t)⁻¹ := by field_simp
      _ ≤ P.a * P.delta / 4 * (t - tau) * (jbr t)⁻¹ := h
  have hinv : jbr tau ^ (-P.a) = (jbr tau ^ P.a)⁻¹ := Real.rpow_neg hjtau.le _
  have hRHS : P.a * P.delta / 4 * (t - tau) / (jbr tau ^ P.a * jbr t)
      = P.a * P.delta / 4 * (t - tau) * (jbr t)⁻¹ * (jbr tau ^ P.a)⁻¹ := by
    field_simp
  rw [hinv, hRHS]
  exact mul_le_mul_of_nonneg_right hstep' (by positivity)

/-- **Step 2 of `lem:P11-timegap`.** The shifted bracket dominates the time bracket up to `⟨w⟩`:

`⟨k, tk - w⟩ ≥ ⟨t⟩ / (√2·⟨w⟩)`.

Peetre at the split `(k, tk) = (k, tk-w) + (0, w)` gives `⟨k,tk⟩ ≤ √2·⟨k,tk-w⟩·⟨w⟩`, the second
bracket being `⟨0,w⟩ = ⟨w⟩` (`mixedBracket_zero_left`), and `lem:P11-bracket`(v) gives
`⟨t⟩ ≤ ⟨k,tk⟩` — which is where `k ≠ 0` is spent. -/
theorem jbr_div_le_mixedBracket_shift (t : ℝ) {k : LatticeVec d} (hk : k ≠ 0)
    (w : EuclideanSpace ℝ (Fin d)) :
    jbr t / (Real.sqrt 2 * jbr w) ≤ mixedBracket k (t • latticeToEuclidean k - w) := by
  have h2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hjw : (0 : ℝ) < jbr w := jbr_pos w
  have hpe := mixedBracket_peetre k 0 (t • latticeToEuclidean k - w) w
  rw [add_zero, sub_add_cancel, mixedBracket_zero_left] at hpe
  have hlow : jbr t ≤ mixedBracket k (t • latticeToEuclidean k) :=
    jbr_le_mixedBracket_onLine t hk
  have hden : (0 : ℝ) < Real.sqrt 2 * jbr w := by positivity
  have hkey : jbr t
      ≤ mixedBracket k (t • latticeToEuclidean k - w) * (Real.sqrt 2 * jbr w) := by
    calc jbr t ≤ mixedBracket k (t • latticeToEuclidean k) := hlow
      _ ≤ Real.sqrt 2 * mixedBracket k (t • latticeToEuclidean k - w) * jbr w := hpe
      _ = mixedBracket k (t • latticeToEuclidean k - w) * (Real.sqrt 2 * jbr w) := by ring
  have hres : jbr t / (Real.sqrt 2 * jbr w) * (Real.sqrt 2 * jbr w) = jbr t := by
    field_simp
  have hmul : jbr t / (Real.sqrt 2 * jbr w) * (Real.sqrt 2 * jbr w)
      ≤ mixedBracket k (t • latticeToEuclidean k - w) * (Real.sqrt 2 * jbr w) := by
    rw [hres]; exact hkey
  exact le_of_mul_le_mul_right hmul hden

/-- **`eq:P11-timegap`'s constant.**

`C_gap = (α/e)^α · 3^{sα} · (aδ/(4√5))^{-α} · 2^{sα/2}`,

one factor per step: `expNegPolyConst α` from `lem:P11-exp-poly`, `3^{sα}` from `θ_s = 3^{-s}`,
`(aδ/(4√5))^{-α}` from step 1, and `2^{sα/2}` from Peetre's `√2` in step 2. -/
noncomputable def Cgap (P : LDParameters d) : ℝ :=
  GevreyScalarInequalities.expNegPolyConst (alphaP11 P) * 3 ^ (P.s * alphaP11 P)
    * (P.a * P.delta / (4 * Real.sqrt 5)) ^ (-alphaP11 P)
    * 2 ^ (P.s * alphaP11 P / 2)

theorem Cgap_pos (P : LDParameters d) (has : P.a < P.s) : 0 < Cgap P := by
  have hal : 0 < alphaP11 P := alphaP11_pos P has
  have h5 : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have had : (0 : ℝ) < P.a * P.delta := mul_pos P.ha_lo P.hdelta
  have hc2 : (0 : ℝ) < P.a * P.delta / (4 * Real.sqrt 5) := by positivity
  have h1 : 0 < GevreyScalarInequalities.expNegPolyConst (alphaP11 P) :=
    GevreyScalarInequalities.expNegPolyConst_pos hal
  have h2 : (0 : ℝ) < (3 : ℝ) ^ (P.s * alphaP11 P) := Real.rpow_pos_of_pos (by norm_num) _
  have h3 : (0 : ℝ) < (P.a * P.delta / (4 * Real.sqrt 5)) ^ (-alphaP11 P) :=
    Real.rpow_pos_of_pos hc2 _
  have h4 : (0 : ℝ) < (2 : ℝ) ^ (P.s * alphaP11 P / 2) := Real.rpow_pos_of_pos (by norm_num) _
  rw [Cgap]
  positivity

/-- **`lem:P11-timegap` (`eq:P11-alpha`, `eq:P11-timegap`) — P11 item 18.**

On the far time branch `0 ≤ τ < t/2`, `t > 2`, at a nonzero mode and every smearing variable `w`,

`⟨t⟩^b · e^{-3^{-s}(λ(τ)-λ(t))⟨k, tk-w⟩^s} ≤ C_gap · ⟨w⟩^{sα} · ⟨t⟩^{-2}`.

Four steps, in the source's order:

1. `lam_sub_ge_const_mul` — the gap is `≥ (aδ/(4√5))⟨τ⟩^{-a}`, with no `t` left;
2. `jbr_div_le_mixedBracket_shift` — `⟨k,tk-w⟩ ≥ ⟨t⟩/(√2⟨w⟩)`;
3. `lem:P11-exp-poly` (item 4) at `y = 3^{-s}(λ(τ)-λ(t))⟨k,tk-w⟩^s` with exponent `α`, which turns
   the exponential into `y^{-α}` and splits into the three factors of `C_gap`;
4. the exponent bookkeeping `b + aα - sα = b - (s-a)α = -2`, using `⟨τ⟩ ≤ ⟨t⟩`.

Both uses of `a < s` are through `α > 0` (step 3, where `lem:P11-exp-poly` needs a positive
exponent) and step 4. -/
theorem jbr_rpow_mul_exp_gap_le (P : LDParameters d) (has : P.a < P.s) {t tau : ℝ} (ht : 2 < t)
    (h0 : 0 ≤ tau) (hhalf : tau < t / 2) {k : LatticeVec d} (hk : k ≠ 0)
    (w : EuclideanSpace ℝ (Fin d)) :
    jbr t ^ P.b
        * Real.exp (-((3 : ℝ) ^ (-P.s) * (lam P tau - lam P t)
            * mixedBracket k (t • latticeToEuclidean k - w) ^ P.s))
      ≤ Cgap P * jbr w ^ (P.s * alphaP11 P) * jbr t ^ (-2 : ℝ) := by
  have hal : 0 < alphaP11 P := alphaP11_pos P has
  have hs0 : (0 : ℝ) < P.s := s_pos P
  have hsa : (0 : ℝ) < P.s * alphaP11 P := mul_pos hs0 hal
  have haa : (0 : ℝ) ≤ P.a * alphaP11 P := mul_nonneg P.ha_lo.le hal.le
  have ht0 : (0 : ℝ) < t := by linarith
  have htaut : tau ≤ t := by linarith
  have hjt : (0 : ℝ) < jbr t := jbr_pos t
  have hjtau : (0 : ℝ) < jbr tau := jbr_pos tau
  have hjw : (0 : ℝ) < jbr w := jbr_pos w
  have h2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h5 : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have had : (0 : ℝ) < P.a * P.delta := mul_pos P.ha_lo P.hdelta
  have hc2 : (0 : ℝ) < P.a * P.delta / (4 * Real.sqrt 5) := by positivity
  set K := mixedBracket k (t • latticeToEuclidean k - w) with hKdef
  have hK0 : (0 : ℝ) < K := lt_of_lt_of_le zero_lt_one (one_le_mixedBracket _ _)
  have hKs0 : (0 : ℝ) < K ^ P.s := Real.rpow_pos_of_pos hK0 _
  set th : ℝ := (3 : ℝ) ^ (-P.s) with hthdef
  have hth0 : (0 : ℝ) < th := Real.rpow_pos_of_pos (by norm_num) _
  set D : ℝ := lam P tau - lam P t with hDdef
  -- Step 1
  have hD1 : P.a * P.delta / (4 * Real.sqrt 5) * jbr tau ^ (-P.a) ≤ D :=
    lam_sub_ge_const_mul P ht h0 hhalf
  have hD0 : (0 : ℝ) < D :=
    lt_of_lt_of_le (mul_pos hc2 (Real.rpow_pos_of_pos hjtau _)) hD1
  -- Step 2
  have hK2 : jbr t / (Real.sqrt 2 * jbr w) ≤ K := jbr_div_le_mixedBracket_shift t hk w
  -- Step 3
  have hy0 : (0 : ℝ) < th * D * K ^ P.s := by positivity
  have hexp := GevreyScalarInequalities.exp_neg_le_expNegPolyConst_mul_rpow_neg hal hy0
  have hsplit : (th * D * K ^ P.s) ^ (-alphaP11 P)
      = th ^ (-alphaP11 P) * D ^ (-alphaP11 P) * (K ^ P.s) ^ (-alphaP11 P) := by
    rw [Real.mul_rpow (by positivity) hKs0.le, Real.mul_rpow hth0.le hD0.le]
  have hf1 : th ^ (-alphaP11 P) = 3 ^ (P.s * alphaP11 P) := by
    rw [hthdef, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
    congr 1
    ring
  have hf2 : D ^ (-alphaP11 P)
      ≤ (P.a * P.delta / (4 * Real.sqrt 5)) ^ (-alphaP11 P)
          * jbr tau ^ (P.a * alphaP11 P) := by
    have hmono : D ^ (-alphaP11 P)
        ≤ (P.a * P.delta / (4 * Real.sqrt 5) * jbr tau ^ (-P.a)) ^ (-alphaP11 P) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hD1 (by linarith)
    refine le_trans hmono (le_of_eq ?_)
    rw [Real.mul_rpow hc2.le (Real.rpow_nonneg hjtau.le _), ← Real.rpow_mul hjtau.le]
    congr 2
    ring
  have hf3 : (K ^ P.s) ^ (-alphaP11 P)
      ≤ 2 ^ (P.s * alphaP11 P / 2) * jbr w ^ (P.s * alphaP11 P)
          * jbr t ^ (-(P.s * alphaP11 P)) := by
    have hKcollect : (K ^ P.s) ^ (-alphaP11 P) = K ^ (-(P.s * alphaP11 P)) := by
      rw [← Real.rpow_mul hK0.le]
      congr 1
      ring
    have hmono : K ^ (-(P.s * alphaP11 P))
        ≤ (jbr t / (Real.sqrt 2 * jbr w)) ^ (-(P.s * alphaP11 P)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hK2 (by linarith)
    rw [hKcollect]
    refine le_trans hmono (le_of_eq ?_)
    rw [Real.div_rpow hjt.le (by positivity), Real.mul_rpow h2.le hjw.le]
    have hsqrt2 : (Real.sqrt 2) ^ (-(P.s * alphaP11 P)) = 2 ^ (-(P.s * alphaP11 P) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      ring
    have hjwneg : jbr w ^ (-(P.s * alphaP11 P)) = (jbr w ^ (P.s * alphaP11 P))⁻¹ :=
      Real.rpow_neg hjw.le _
    have h2neg : (2 : ℝ) ^ (-(P.s * alphaP11 P) / 2)
        = ((2 : ℝ) ^ (P.s * alphaP11 P / 2))⁻¹ := by
      rw [show (-(P.s * alphaP11 P) / 2) = -(P.s * alphaP11 P / 2) by ring,
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hsqrt2, hjwneg, h2neg]
    have hjw2 : (0 : ℝ) < jbr w ^ (P.s * alphaP11 P) := Real.rpow_pos_of_pos hjw _
    have h22 : (0 : ℝ) < (2 : ℝ) ^ (P.s * alphaP11 P / 2) :=
      Real.rpow_pos_of_pos (by norm_num) _
    field_simp
  -- combine the three factors
  have hnn1 : (0 : ℝ) ≤ (3 : ℝ) ^ (P.s * alphaP11 P) :=
    (Real.rpow_pos_of_pos (by norm_num) _).le
  have hnn3 : (0 : ℝ) ≤ (K ^ P.s) ^ (-alphaP11 P) := Real.rpow_nonneg hKs0.le _
  have hnn4 : (0 : ℝ) ≤ (3 : ℝ) ^ (P.s * alphaP11 P)
      * ((P.a * P.delta / (4 * Real.sqrt 5)) ^ (-alphaP11 P)
          * jbr tau ^ (P.a * alphaP11 P)) := by positivity
  have hcomb : (th * D * K ^ P.s) ^ (-alphaP11 P)
      ≤ (3 : ℝ) ^ (P.s * alphaP11 P)
          * ((P.a * P.delta / (4 * Real.sqrt 5)) ^ (-alphaP11 P)
              * jbr tau ^ (P.a * alphaP11 P))
          * (2 ^ (P.s * alphaP11 P / 2) * jbr w ^ (P.s * alphaP11 P)
              * jbr t ^ (-(P.s * alphaP11 P))) := by
    rw [hsplit, hf1]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hf2 hnn1) hf3 hnn3 hnn4
  -- Step 4: the exponent bookkeeping
  have hjtaut : jbr tau ≤ jbr t := by
    rw [jbr_real, jbr_real]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hpowtau : jbr tau ^ (P.a * alphaP11 P) ≤ jbr t ^ (P.a * alphaP11 P) :=
    Real.rpow_le_rpow hjtau.le hjtaut haa
  have hexpo : jbr t ^ P.b * jbr t ^ (P.a * alphaP11 P) * jbr t ^ (-(P.s * alphaP11 P))
      = jbr t ^ (-2 : ℝ) := by
    rw [← Real.rpow_add hjt, ← Real.rpow_add hjt]
    congr 1
    have hid := sub_mul_alphaP11 P has
    nlinarith [hid]
  -- assemble
  have hCa : (0 : ℝ) ≤ GevreyScalarInequalities.expNegPolyConst (alphaP11 P) :=
    (GevreyScalarInequalities.expNegPolyConst_pos hal).le
  have hjtb : (0 : ℝ) ≤ jbr t ^ P.b := Real.rpow_nonneg hjt.le _
  have hstep1 : jbr t ^ P.b * Real.exp (-(th * D * K ^ P.s))
      ≤ jbr t ^ P.b * (GevreyScalarInequalities.expNegPolyConst (alphaP11 P)
          * (th * D * K ^ P.s) ^ (-alphaP11 P)) :=
    mul_le_mul_of_nonneg_left hexp hjtb
  have hstep2 : jbr t ^ P.b * (GevreyScalarInequalities.expNegPolyConst (alphaP11 P)
        * (th * D * K ^ P.s) ^ (-alphaP11 P))
      ≤ jbr t ^ P.b * (GevreyScalarInequalities.expNegPolyConst (alphaP11 P)
          * ((3 : ℝ) ^ (P.s * alphaP11 P)
              * ((P.a * P.delta / (4 * Real.sqrt 5)) ^ (-alphaP11 P)
                  * jbr tau ^ (P.a * alphaP11 P))
              * (2 ^ (P.s * alphaP11 P / 2) * jbr w ^ (P.s * alphaP11 P)
                  * jbr t ^ (-(P.s * alphaP11 P))))) := by
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcomb hCa) hjtb
  have hstep3 : jbr t ^ P.b * (GevreyScalarInequalities.expNegPolyConst (alphaP11 P)
        * ((3 : ℝ) ^ (P.s * alphaP11 P)
            * ((P.a * P.delta / (4 * Real.sqrt 5)) ^ (-alphaP11 P)
                * jbr tau ^ (P.a * alphaP11 P))
            * (2 ^ (P.s * alphaP11 P / 2) * jbr w ^ (P.s * alphaP11 P)
                * jbr t ^ (-(P.s * alphaP11 P)))))
      ≤ jbr t ^ P.b * (GevreyScalarInequalities.expNegPolyConst (alphaP11 P)
          * ((3 : ℝ) ^ (P.s * alphaP11 P)
              * ((P.a * P.delta / (4 * Real.sqrt 5)) ^ (-alphaP11 P)
                  * jbr t ^ (P.a * alphaP11 P))
              * (2 ^ (P.s * alphaP11 P / 2) * jbr w ^ (P.s * alphaP11 P)
                  * jbr t ^ (-(P.s * alphaP11 P))))) := by
    have hrest : (0 : ℝ) ≤ 2 ^ (P.s * alphaP11 P / 2) * jbr w ^ (P.s * alphaP11 P)
        * jbr t ^ (-(P.s * alphaP11 P)) := by positivity
    have hc2p : (0 : ℝ) ≤ (P.a * P.delta / (4 * Real.sqrt 5)) ^ (-alphaP11 P) :=
      (Real.rpow_pos_of_pos hc2 _).le
    have hinner : (P.a * P.delta / (4 * Real.sqrt 5)) ^ (-alphaP11 P)
          * jbr tau ^ (P.a * alphaP11 P)
        ≤ (P.a * P.delta / (4 * Real.sqrt 5)) ^ (-alphaP11 P)
          * jbr t ^ (P.a * alphaP11 P) :=
      mul_le_mul_of_nonneg_left hpowtau hc2p
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hCa) hjtb
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinner hnn1) hrest
  refine le_trans hstep1 (le_trans hstep2 (le_trans hstep3 (le_of_eq ?_)))
  rw [Cgap]
  calc jbr t ^ P.b * (GevreyScalarInequalities.expNegPolyConst (alphaP11 P)
        * ((3 : ℝ) ^ (P.s * alphaP11 P)
            * ((P.a * P.delta / (4 * Real.sqrt 5)) ^ (-alphaP11 P)
                * jbr t ^ (P.a * alphaP11 P))
            * (2 ^ (P.s * alphaP11 P / 2) * jbr w ^ (P.s * alphaP11 P)
                * jbr t ^ (-(P.s * alphaP11 P)))))
      = (GevreyScalarInequalities.expNegPolyConst (alphaP11 P)
            * (3 : ℝ) ^ (P.s * alphaP11 P)
            * (P.a * P.delta / (4 * Real.sqrt 5)) ^ (-alphaP11 P)
            * 2 ^ (P.s * alphaP11 P / 2))
          * jbr w ^ (P.s * alphaP11 P)
          * (jbr t ^ P.b * jbr t ^ (P.a * alphaP11 P)
              * jbr t ^ (-(P.s * alphaP11 P))) := by ring
    _ = (GevreyScalarInequalities.expNegPolyConst (alphaP11 P)
            * (3 : ℝ) ^ (P.s * alphaP11 P)
            * (P.a * P.delta / (4 * Real.sqrt 5)) ^ (-alphaP11 P)
            * 2 ^ (P.s * alphaP11 P / 2))
          * jbr w ^ (P.s * alphaP11 P) * jbr t ^ (-2 : ℝ) := by rw [hexpo]

end LandauDamping.Density
