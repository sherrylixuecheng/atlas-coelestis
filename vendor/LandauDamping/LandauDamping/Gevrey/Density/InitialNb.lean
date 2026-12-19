/-
# `thm:P11-initial` — the initial-layer density source is small (P11 item 14)

`N_b[H^in](T) ≤ C_in · ε₀`, with `C_in` explicit and independent of `T`, of `ε`, of `λ` and of the
datum. This is the packet's first deliverable and the whole point of items 11–13.

The chain, per mode `k ≠ 0` and time `t`:

1. `lem:P11-weight-domination` (item 13) turns `⟨t⟩^b·𝒜(t;k,kt)` into `𝖣^♯(k,kt)·⟨t⟩^{-5}`;
2. `lem:P11-Jsup` (item 12) strips the regularizer from `𝖣^♯(k,kt)·|Ĥ^in(t,k)|`, leaving
   `2^{r/2}Γ_*·sup_ξ 𝖣^♯(k,ξ)|f̂_in(k,ξ)|`;
3. the `t`-integral factors off and is bounded by `∫_0^∞⟨t⟩^{-10} ≤ ∫_0^∞⟨t⟩^{-2} = π/2`;
4. the mode sum is relaxed from `kstar` to all of `ℤ^d` (which only increases it), and
   `lem:P11-sup` (item 11b) plus `SmallData.budget` finish.

**On the constant.** `eq:P11-Cin` carries `√(35π/256)`, the exact value of `∫_0^∞⟨t⟩^{-10}`. This
file uses the cheap majorant `√(π/2)` instead, from the already-landed
`setIntegral_jbr_rpow_neg_two_le`: the exact value needs a Wallis-type reduction and **no consumer of
`C_in` reads its value** — only finiteness and independence of `T`, `ε`, `λ` and the datum, which the
majorant preserves. Same precedent as `C_sup`. Disclosed as a `divergence:` row.
-/
import Mathlib
import LandauDamping.Gevrey.Density.Easy
import LandauDamping.Gevrey.Density.Initial
import LandauDamping.Gevrey.InitialBounds
import LandauDamping.Gevrey.SmallDataAt
import LandauDamping.Base.GevreySymbol.MomentSum
import LandauDamping.Volterra.Resolvent.Functional

open MeasureTheory
open CylinderFourier
open FieldTrace
open Geometry
open MultiIndex
open PeriodicBox
open scoped ENNReal
open scoped ContDiff

namespace LandauDamping.Density

variable {d : ℕ}

/-! ## Devices

`ofReal_iSup_le` and `tsum_kstar_le_tsum` are general-purpose; they are kept here rather than
promoted because item 14 is their only consumer so far. -/

/-- `⟨t⟩^{2b} = (⟨t⟩^b)²`. -/
theorem jbr_rpow_two_mul (t b : ℝ) : jbr t ^ (2 * b) = (jbr t ^ b) ^ 2 := by
  rw [← Real.rpow_natCast (jbr t ^ b) 2, ← Real.rpow_mul (jbr_pos t).le]
  norm_num
  ring_nf

/-- `(⟨t⟩^{-5})² = ⟨t⟩^{-10}`. -/
theorem jbr_rpow_neg_five_sq (t : ℝ) : (jbr t ^ (-5 : ℝ)) ^ 2 = jbr t ^ (-10 : ℝ) := by
  rw [← Real.rpow_natCast (jbr t ^ (-5 : ℝ)) 2, ← Real.rpow_mul (jbr_pos t).le]
  norm_num

/-- **The time integral of `thm:P11-initial`, with the packet's majorant.**

`∫⁻_{(0,T]} ⟨t⟩^{-10} ≤ π/2`, uniformly in `T` — including `T ≤ 0`, where the domain is empty.

`⟨t⟩ ≥ 1` gives `⟨t⟩^{-10} ≤ ⟨t⟩^{-2}`, and the already-landed
`setIntegral_jbr_rpow_neg_two_le` (built for item 21's column bound) supplies the value. The
`lintegral`-to-Bochner crossing needs integrability on the bounded window, which is continuity. -/
theorem lintegral_jbr_rpow_neg_ten_le (T : ℝ) :
    ∫⁻ t in Set.Ioc (0 : ℝ) T, ENNReal.ofReal (jbr t ^ (-10 : ℝ))
      ≤ ENNReal.ofReal (Real.pi / 2) := by
  have hmono : ∀ t : ℝ, ENNReal.ofReal (jbr t ^ (-10 : ℝ))
      ≤ ENNReal.ofReal (jbr t ^ (-2 : ℝ)) := by
    intro t
    exact ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_exponent_le (one_le_jbr t) (by norm_num))
  refine le_trans (lintegral_mono hmono) ?_
  have hcont : Continuous (fun t : ℝ => jbr t ^ (-2 : ℝ)) := by
    have hpt : (fun t : ℝ => jbr t ^ (-2 : ℝ)) = fun t : ℝ => (1 + t ^ 2)⁻¹ := by
      funext t
      rw [FieldTrace.jbr_rpow_eq, Real.norm_eq_abs, sq_abs,
        show (-2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one]
    rw [hpt]
    refine (continuous_const.add (continuous_pow 2)).inv₀ fun t => ?_
    exact ne_of_gt (by positivity : (0 : ℝ) < 1 + t ^ 2)
  have hint : IntegrableOn (fun t : ℝ => jbr t ^ (-2 : ℝ)) (Set.Ioc 0 T) :=
    hcont.integrableOn_Ioc
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun t => Real.rpow_nonneg (jbr_pos t).le _)]
  exact ENNReal.ofReal_le_ofReal (setIntegral_jbr_rpow_neg_two_le T)

/-- `ofReal` of a real supremum is below the `ℝ≥0∞` supremum, **unconditionally**.

No `BddAbove` is needed, and that is the point: if the family is unbounded the real `⨆` is Mathlib's
junk value `0` and the bound is trivial, while if it is bounded the argument is that `U.toReal` is
an upper bound for the family. This is what lets item 12's real-`⨆` conclusion be fed to item 11b's
`ℝ≥0∞`-`⨆` hypothesis without carrying boundedness across the seam. -/
theorem ofReal_iSup_le {ι : Type*} (f : ι → ℝ) :
    ENNReal.ofReal (⨆ i, f i) ≤ ⨆ i, ENNReal.ofReal (f i) := by
  by_cases hU : (⨆ i, ENNReal.ofReal (f i)) = ⊤
  · rw [hU]; exact le_top
  · rw [ENNReal.ofReal_le_iff_le_toReal hU]
    refine Real.iSup_le (fun i => ?_) ENNReal.toReal_nonneg
    exact (ENNReal.ofReal_le_iff_le_toReal hU).mp (le_iSup (fun j => ENNReal.ofReal (f j)) i)

/-- Relaxing a mode sum from the punctured lattice `kstar` to all of `ℤ^d` only increases it.

Applied **after** the per-mode bound, never before: item 13 needs `k ≠ 0` (at `k = 0` the time
bracket `⟨t⟩ ≤ ⟨k,kt⟩` is false for `t > 0`), so the `k = 0` mode has no pointwise bound to
contribute and the relaxation has to come last. This is why the landed `Nb_le_NbAll` cannot be used
in its place. -/
theorem tsum_kstar_le_tsum (g : LatticeVec d → ℝ≥0∞) :
    ∑' k : {k : LatticeVec d // k ≠ 0}, g k.1 ≤ ∑' k : LatticeVec d, g k := by
  exact ENNReal.tsum_comp_le_tsum_of_injective Subtype.coe_injective g

/-! ## Parameter facts -/

theorem zero_le_sigma_add_b_add_five (P : LDParameters d) : 0 ≤ P.sigma + P.b + 5 := by
  have := sigma_nonneg P
  have := P.hb
  linarith

theorem lam1_pos (P : LDParameters d) : 0 < P.lam1 := by
  have h1 := P.hlam2
  have h2 := P.hlam2inf
  have h3 := P.hlaminf1
  linarith

theorem sstar_pos (P : LDParameters d) : 0 < P.sstar := by
  have h1 := P.hs_lo
  have h2 := P.hs
  linarith

theorem sstar_lt_two (P : LDParameters d) : P.sstar < 2 := by
  have := P.hsstar
  linarith

/-! The three exponent facts this item spends at `P.s` are **not** re-declared here: `0 < P.s` and
`P.s ≤ 1` are the landed `LandauDamping.s_pos`/`LandauDamping.s_le_one`, and `P.s < 2` (the
`GammaStar` regime) already exists as `Density.s_lt_two` in `Gevrey/Density/EasyHeat.lean`, which
is not in this file's import closure — so it is discharged inline, in one `linarith`, at each of
its two use sites rather than duplicated. -/

/-- **The Sobolev–Gevrey weight is monotone in its Gevrey exponent**, at a fixed order and a
nonnegative radius: `⟨k,ξ⟩ ≥ 1` and `p ≤ p'` give `⟨k,ξ⟩^p ≤ ⟨k,ξ⟩^{p'}`, hence
`W_{r,μ,p} ≤ W_{r,μ,p'}` pointwise.

This is the exponent companion of the base's `sobolevGevreyWeight_mono_sigma`/`_mono_lam`, and it
is **general-purpose**: it belongs beside them in
`AnalysisBase/HarmonicAnalysis/Cylinder/Multiplier/Weight.lean` and is kept here only to avoid a
full-tree rebuild of the base in this slice. Promotion is registered as
`DEBT-R2-weight-mono-exponent`. -/
theorem sobolevGevreyWeight_mono_exponent {r mu p p' : ℝ} (hmu : 0 ≤ mu) (hp : p ≤ p')
    (k : LatticeVec d) (ξ : EuclideanSpace ℝ (Fin d)) :
    sobolevGevreyWeight r mu p k ξ ≤ sobolevGevreyWeight r mu p' k ξ := by
  rw [sobolevGevreyWeight, sobolevGevreyWeight]
  have hbr : mixedBracket k ξ ^ p ≤ mixedBracket k ξ ^ p' :=
    Real.rpow_le_rpow_of_exponent_le (one_le_mixedBracket k ξ) hp
  have hexp : Real.exp (mu * mixedBracket k ξ ^ p) ≤ Real.exp (mu * mixedBracket k ξ ^ p') :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hbr hmu)
  have hr0 : (0 : ℝ) ≤ mixedBracket k ξ ^ r :=
    Real.rpow_nonneg (le_trans zero_le_one (one_le_mixedBracket k ξ)) _
  exact mul_le_mul_of_nonneg_left hexp hr0

/-- **The `s`-weighted fibre is bounded whenever the `s_*`-weighted one is.**

⚠ **No longer on the `N_b[H^in]` path.** `Nb_Hin_le`'s `hbdd` hypothesis is now stated at `P.s`
directly (`MATH-MAIN-same-exponent` Stage C retyped `Limit.InitialClass.hbddin` and
`GlobalData13.hbddin` to match), so this transfer is not applied anywhere. It is kept as the
recorded certificate that the retype is a **hypothesis weakening** — an `s_*`-shaped datum class
still inhabits the `P.s`-shaped one, at the same constant — which is the claim
`Limit.InitialClass`'s docstring makes and nothing else in the tree proves.

Regime: every `r`, every mode, `0 ≤ λ₁` and `s ≤ s_*`. -/
theorem bddAbove_weighted_fibre_s (P : LDParameters d) {r : ℝ}
    {c : FieldTrace.MixedCoeffField d d} {k : LatticeVec d}
    (hbdd : BddAbove (Set.range (fun ξ : EuclideanSpace ℝ (Fin d) =>
      sobolevGevreyWeight r P.lam1 P.sstar k ξ * ‖c k ξ‖))) :
    BddAbove (Set.range (fun ξ : EuclideanSpace ℝ (Fin d) =>
      sobolevGevreyWeight r P.lam1 P.s k ξ * ‖c k ξ‖)) := by
  obtain ⟨S, hS⟩ := hbdd
  refine ⟨S, ?_⟩
  rintro x ⟨ξ, rfl⟩
  refine le_trans ?_ (hS (Set.mem_range_self ξ))
  exact mul_le_mul_of_nonneg_right
    (sobolevGevreyWeight_mono_exponent (lam1_pos P).le P.hs.le k ξ) (norm_nonneg _)

/-- **The `s`-weighted fibre square is integrable whenever the `s_*`-weighted one is.** Same role
as `bddAbove_weighted_fibre_s`, and the same status: it certifies that Stage C's retype of
`Limit.InitialClass.hL2in` from `s_*` to `P.s` weakens the class rather than changing it, and is
not applied on the `N_b[H^in]` path any more.

The transfer is by the *ratio* `(W_s/W_{s_*})² ∈ (0,1]`, which is continuous, so
`MeasureTheory.Integrable.bdd_mul` applies with no measurability assumption on `c` itself — the
only route available here, since the hypothesis carries measurability of the product and not of
the fibre.

Regime: every `r`, every mode and multi-index, `0 ≤ λ₁` and `s ≤ s_*`. -/
theorem integrable_weighted_fibre_sq_s (P : LDParameters d) {r : ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℂ} {k : LatticeVec d}
    (hL2 : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
      (sobolevGevreyWeight r P.lam1 P.sstar k ξ * ‖g ξ‖) ^ 2)) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
      (sobolevGevreyWeight r P.lam1 P.s k ξ * ‖g ξ‖) ^ 2) := by
  have hpos : ∀ ξ : EuclideanSpace ℝ (Fin d),
      0 < sobolevGevreyWeight r P.lam1 P.sstar k ξ := fun ξ => sobolevGevreyWeight_pos _ _ _ _ _
  set q : EuclideanSpace ℝ (Fin d) → ℝ := fun ξ =>
    (sobolevGevreyWeight r P.lam1 P.s k ξ / sobolevGevreyWeight r P.lam1 P.sstar k ξ) ^ 2 with hq
  have hqcont : Continuous q := by
    rw [hq]
    exact (((continuous_sobolevGevreyWeight r P.lam1 P.s k).div
      (continuous_sobolevGevreyWeight r P.lam1 P.sstar k) fun ξ => (hpos ξ).ne').pow 2)
  have hqbd : ∀ ξ : EuclideanSpace ℝ (Fin d), ‖q ξ‖ ≤ 1 := by
    intro ξ
    have hle : sobolevGevreyWeight r P.lam1 P.s k ξ
        ≤ sobolevGevreyWeight r P.lam1 P.sstar k ξ :=
      sobolevGevreyWeight_mono_exponent (lam1_pos P).le P.hs.le k ξ
    have h0 : (0 : ℝ) ≤ sobolevGevreyWeight r P.lam1 P.s k ξ :=
      sobolevGevreyWeight_nonneg _ _ _ _ _
    have hdiv : sobolevGevreyWeight r P.lam1 P.s k ξ
        / sobolevGevreyWeight r P.lam1 P.sstar k ξ ≤ 1 :=
      (div_le_one (hpos ξ)).2 hle
    have hdiv0 : (0 : ℝ) ≤ sobolevGevreyWeight r P.lam1 P.s k ξ
        / sobolevGevreyWeight r P.lam1 P.sstar k ξ := div_nonneg h0 (hpos ξ).le
    rw [hq, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    nlinarith
  have hmul := hL2.bdd_mul (c := 1) hqcont.aestronglyMeasurable
    (Filter.Eventually.of_forall hqbd)
  have key : ∀ a b n : ℝ, b ≠ 0 → (a / b) ^ 2 * (b * n) ^ 2 = (a * n) ^ 2 := by
    intro a b n hb
    rw [div_pow, mul_pow, mul_pow, ← mul_assoc, div_mul_cancel₀]
    exact pow_ne_zero 2 hb
  refine hmul.congr (Filter.Eventually.of_forall fun ξ => ?_)
  rw [hq]
  exact key _ _ _ (hpos ξ).ne'

/-! ## `eq:P11-Cin` -/

/-- **`eq:P11-Cin`, with the majorant `√(π/2)` in place of the exact `√(35π/256)`** (see the module
docstring). Depends only on `(d, q, σ, b, s, λ₁)`: not on `T`, not on `ε`, not on `λ`, not on the
datum.

**Retyped 2026-09-04 from `P.sstar` to `P.s`** (`MATH-MAIN-same-exponent`), tracking
`SmallData`/`gevreyNormSharp` and `jbr_rpow_mul_streamSymbolA_le_sharp`. No consumer reads the
value — only `Cin_pos` and its independence of `(T, ε, λ, datum)` — so the retype is invisible
downstream. -/
noncomputable def CinAt (d q : ℕ) (P : LDParameters d) (mu : ℝ) : ℝ :=
  Real.sqrt (Real.pi / 2) * 2 ^ ((P.sigma + P.b + 5) / 2)
    * FieldTrace.GammaStar d (P.sigma + P.b + 5) mu P.s
    * FieldTrace.Csup d q mu P.s (P.sigma + P.b + 5)

/-- **`eq:P11-Cin` at the source's own datum radius `λ₁`** — the landed constant, unchanged.

R11 Part A generalized the estimate to a datum radius `lam' ≤ λ₁` (`Density.CinAt`), but kept
this conclusion constant: `CinAt` is nondecreasing in `mu` (`Density.CinAt_le_Cin`), so the
`lam'` estimate is **stronger** and every downstream consumer keeps its landed statement. -/
noncomputable def Cin (d q : ℕ) (P : LDParameters d) : ℝ := CinAt d q P P.lam1

theorem CinAt_pos (d q : ℕ) (P : LDParameters d) (hq : d < 2 * q) {mu : ℝ} (hmu : 0 ≤ mu) :
    0 < CinAt d q P mu := by
  have hpi : 0 < Real.sqrt (Real.pi / 2) := Real.sqrt_pos.mpr (by positivity)
  have hpow : (0 : ℝ) < 2 ^ ((P.sigma + P.b + 5) / 2) := Real.rpow_pos_of_pos two_pos _
  have hG : (0 : ℝ) < FieldTrace.GammaStar d (P.sigma + P.b + 5) mu P.s :=
    lt_of_lt_of_le zero_lt_one (FieldTrace.one_le_GammaStar (zero_le_sigma_add_b_add_five P)
      hmu (s_pos P) (by linarith [s_le_one P] : P.s < 2))
  have hC : (0 : ℝ) < FieldTrace.Csup d q mu P.s (P.sigma + P.b + 5) :=
    FieldTrace.Csup_pos d q hq mu P.s (P.sigma + P.b + 5)
  rw [CinAt]
  positivity

theorem Cin_pos (d q : ℕ) (P : LDParameters d) (hq : d < 2 * q) : 0 < Cin d q P :=
  CinAt_pos d q P hq (lam1_pos P).le

/-- **The datum radius only makes the constant smaller.** `Γ_*` and `C_sup` are both
nondecreasing in the Gevrey radius (`FieldTrace.GammaStar_mono_mu`, `FieldTrace.Csup_mono_mu`),
so the reduced-radius estimate of R11 Part A implies the landed `λ₁` one verbatim. -/
theorem CinAt_le_Cin (d q : ℕ) (P : LDParameters d) (hq : d < 2 * q) {mu : ℝ} (hmu : 0 ≤ mu)
    (hle : mu ≤ P.lam1) : CinAt d q P mu ≤ Cin d q P := by
  have hr : (0 : ℝ) ≤ P.sigma + P.b + 5 := zero_le_sigma_add_b_add_five P
  have hp0 : (0 : ℝ) < P.s := s_pos P
  have hp2 : P.s < 2 := by linarith [s_le_one P]
  have hG : FieldTrace.GammaStar d (P.sigma + P.b + 5) mu P.s
      ≤ FieldTrace.GammaStar d (P.sigma + P.b + 5) P.lam1 P.s :=
    FieldTrace.GammaStar_mono_mu hr hmu hle hp0 hp2
  have hC : FieldTrace.Csup d q mu P.s (P.sigma + P.b + 5)
      ≤ FieldTrace.Csup d q P.lam1 P.s (P.sigma + P.b + 5) :=
    FieldTrace.Csup_mono_mu d q hmu hle P.s hr
  have hG0 : (0 : ℝ) ≤ FieldTrace.GammaStar d (P.sigma + P.b + 5) mu P.s :=
    le_trans zero_le_one
      (FieldTrace.one_le_GammaStar hr hmu hp0 hp2)
  have hC0 : (0 : ℝ) ≤ FieldTrace.Csup d q mu P.s (P.sigma + P.b + 5) :=
    (FieldTrace.Csup_pos d q hq mu P.s (P.sigma + P.b + 5)).le
  have hpi : (0 : ℝ) ≤ Real.sqrt (Real.pi / 2) := Real.sqrt_nonneg _
  have hpow : (0 : ℝ) < 2 ^ ((P.sigma + P.b + 5) / 2) := Real.rpow_pos_of_pos two_pos _
  rw [Cin, CinAt, CinAt]
  have hlead : (0 : ℝ) ≤ Real.sqrt (Real.pi / 2) * 2 ^ ((P.sigma + P.b + 5) / 2) :=
    mul_nonneg hpi hpow.le
  have h1 : Real.sqrt (Real.pi / 2) * 2 ^ ((P.sigma + P.b + 5) / 2)
        * FieldTrace.GammaStar d (P.sigma + P.b + 5) mu P.s
      ≤ Real.sqrt (Real.pi / 2) * 2 ^ ((P.sigma + P.b + 5) / 2)
        * FieldTrace.GammaStar d (P.sigma + P.b + 5) P.lam1 P.s :=
    mul_le_mul_of_nonneg_left hG hlead
  have hG1 : (0 : ℝ) ≤ FieldTrace.GammaStar d (P.sigma + P.b + 5) P.lam1 P.s :=
    le_trans zero_le_one
      (FieldTrace.one_le_GammaStar hr (lam1_pos P).le hp0 hp2)
  exact mul_le_mul h1 hC hC0 (mul_nonneg hlead hG1)

/-! ## `thm:P11-initial` -/

/-- **`thm:P11-initial` (`eq:P11-initial`, `eq:P11-Cin`) — P11 item 14.**

`N_b[H^in](T) ≤ C_in(d, ⌊m⌋₊, P) · ε₀`, with `C_in` independent of `T`, of `ε`, of `λ` and of the
datum.

⚠ **`hHin` is a naming hypothesis, not a definition.** `H^in` is an abstract mode function *named*
by its formula, which is what makes this item independent of whether the regularizer `m` is `σ_ε` or
`Π_ε` — and hence independent of slice 3's repair entirely. Slice 3 instantiates it twice.

The hypotheses beyond the source's own are exactly the ones items 11a/12 carry and disclose:
`hL2` (item 11a's junk-value guard), `hint` and `hbdd` (item 12's), plus `hvel`/`hreg`. `SmallData`
supplies the finiteness and the budget. `0 < T` is **not** needed: at `T ≤ 0` the time window is
empty and both sides are handled uniformly.

**The Gevrey exponent, 2026-09-04 (`MATH-MAIN-same-exponent`).** The whole chain now runs at the
source's own exponent `P.s`, the exponent `SmallData`/`gevreyNormSharp` measure since the retype in
`Gevrey/InitialBounds.lean`. Only two of the five datum hypotheses see the change:

* `hreg` is now stated at `W_{σ+b+5,λ₁,s}` (item 11b applies the Sobolev sup-embedding to *that*
  weighted fibre, so the hypothesis must sit at the conclusion's own weight; there is no cheap
  transfer between weights inside `S3RegX`, whose `Integrable`/`MemLp` conjuncts are conditions on
  derivatives). This is the one place the retype propagates upward, to `Limit.InitialClass.hregin`;
* `hL2` and `hbdd` are stated at **`P.s`** as well, since 2026-09-04: `Limit.InitialClass.hL2in`
  and `hbddin` were retyped to match (`MATH-MAIN-same-exponent` Stage C), which deletes the
  internal weakening step this proof used to perform. `integrable_weighted_fibre_sq_s` and
  `bddAbove_weighted_fibre_s` survive as the certificate that the retype only weakens the class.

Nothing else moves: item 13's weight domination is *strictly stronger* at `P.s` (it only ever spent
`λ(t) ≤ λ₁`), and items 11b/12 were already generic in the exponent on `(0,1]`. -/
theorem Nb_Hin_le (P : LDParameters d) (hq : d < 2 * Nat.floor P.m)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (T : ℝ)
    {lam' mu : ℝ} (hlamlo : lam P 0 ≤ lam') (hlamhi : lam' ≤ mu)
    (hmuhi : mu ≤ P.lam1)
    (fin : (Fin d → ℕ) → FieldTrace.MixedCoeffField d d) (eps0 : ℝ)
    (hsmall : SmallDataAt P mu (fun α => mixedCoeffUncurry (fin α)) eps0)
    (hvel : FieldTrace.IsVelocityMomentFamily fin)
    (hreg : ∀ k : LatticeVec d, FieldTrace.S3RegX (Nat.floor P.m) (fun ζ : X d =>
      ((sobolevGevreyWeight (P.sigma + P.b + 5) lam' P.s k (xToEuclidean ζ) : ℝ) : ℂ)
        * fin 0 k (xToEuclidean ζ)))
    (hL2 : ∀ (k : LatticeVec d), ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), Integrable
      (fun ξ : EuclideanSpace ℝ (Fin d) =>
        (sobolevGevreyWeight (P.sigma + P.b + 5) lam' P.s k ξ * ‖fin α k ξ‖) ^ 2))
    (hint : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
        FieldTrace.thetaepsHeat ε (η - ξ) * ‖fin 0 k ξ‖) volume)
    (hbdd : ∀ k : LatticeVec d, BddAbove (Set.range (fun ξ : EuclideanSpace ℝ (Fin d) =>
      sobolevGevreyWeight (P.sigma + P.b + 5) lam' P.s k ξ * ‖fin 0 k ξ‖)))
    (m : LatticeVec d → EuclideanSpace ℝ (Fin d) → ℝ) (hm : ∀ k ξ, |m k ξ| ≤ 1)
    (Hin : ℝ → LatticeVec d → ℂ)
    (hHin : ∀ (t : ℝ) (k : LatticeVec d), Hin t k
      = ∫ ξ : EuclideanSpace ℝ (Fin d),
          (FieldTrace.thetaepsHeat ε (t • latticeToEuclidean k - ξ) : ℂ) * (m k ξ : ℂ)
            * fin 0 k ξ) :
    Volterra.Resolvent.Nb P T Hin ≤ ENNReal.ofReal (Cin d (Nat.floor P.m) P * eps0) := by
  classical
  have hr : (0 : ℝ) ≤ P.sigma + P.b + 5 := zero_le_sigma_add_b_add_five P
  have hlam0 : (0 : ℝ) < lam P 0 := lam_pos P 0
  have hmu : (0 : ℝ) ≤ lam' := le_trans hlam0.le hlamlo
  have hp0 : (0 : ℝ) < P.s := s_pos P
  have hp1 : P.s ≤ 1 := s_le_one P
  -- `cc` is item 12's constant, `Y k` its real supremum, `Ksup k` the `ℝ≥0∞` one
  set cc : ℝ := 2 ^ ((P.sigma + P.b + 5) / 2)
    * FieldTrace.GammaStar d (P.sigma + P.b + 5) lam' P.s with hcc
  set Y : LatticeVec d → ℝ := fun k => ⨆ ξ : EuclideanSpace ℝ (Fin d),
    (sobolevGevreyWeight (P.sigma + P.b + 5) lam' P.s k ξ * ‖fin 0 k ξ‖) with hY
  set Ksup : LatticeVec d → ℝ≥0∞ := fun k => ⨆ η : EuclideanSpace ℝ (Fin d),
    ENNReal.ofReal (sobolevGevreyWeight (P.sigma + P.b + 5) lam' P.s k η
      * ‖fin 0 k η‖) with hKsup
  have hcc0 : (0 : ℝ) ≤ cc := by
    rw [hcc]
    have hG : (0 : ℝ) ≤ FieldTrace.GammaStar d (P.sigma + P.b + 5) lam' P.s :=
      le_trans zero_le_one
        (FieldTrace.one_le_GammaStar hr hmu hp0 (by linarith [s_le_one P] : P.s < 2))
    have hpow : (0 : ℝ) < 2 ^ ((P.sigma + P.b + 5) / 2) := Real.rpow_pos_of_pos two_pos _
    positivity
  have hY0 : ∀ k : LatticeVec d, 0 ≤ Y k := by
    intro k
    rw [hY]
    exact Real.iSup_nonneg fun ξ => mul_nonneg
      (sobolevGevreyWeight_nonneg _ _ _ _ _) (norm_nonneg _)
  -- Step 1+2: the pointwise bound on each mode, at each time, for `k ≠ 0`
  have hpt : ∀ (k : LatticeVec d), k ≠ 0 → ∀ t : ℝ, 0 ≤ t →
      jbr t ^ (2 * P.b) * streamSymbolA P t k ^ 2 * ‖Hin t k‖ ^ 2
        ≤ jbr t ^ (-10 : ℝ) * (cc * Y k) ^ 2 := by
    intro k hk t ht
    have h13 := jbr_rpow_mul_streamSymbolA_le_sharp_time P t ht
      (le_trans (lam_le_lam_zero P ht) hlamlo) hk
    have h12 := sup_conv_le_of_symbol_le hε0 hε1 hmu hp0 hp1 hr m hm (fin 0) hint k (hbdd k)
      (t • latticeToEuclidean k)
    rw [← hHin t k] at h12
    have hA0 : (0 : ℝ) ≤ jbr t ^ P.b * streamSymbolA P t k :=
      mul_nonneg (Real.rpow_nonneg (jbr_pos t).le _)
        (lt_of_lt_of_le zero_lt_one (Volterra.Resolvent.one_le_streamSymbolA P t k)).le
    have hD0 : (0 : ℝ)
        ≤ sobolevGevreyWeight (P.sigma + P.b + 5) lam' P.s k
            (t • latticeToEuclidean k) := sobolevGevreyWeight_nonneg _ _ _ _ _
    have hjbr5 : (0 : ℝ) ≤ jbr t ^ (-5 : ℝ) := Real.rpow_nonneg (jbr_pos t).le _
    -- the middle quantity and its bound
    have hmid : jbr t ^ P.b * streamSymbolA P t k * ‖Hin t k‖
        ≤ jbr t ^ (-5 : ℝ) * (cc * Y k) := by
      have h1 : jbr t ^ P.b * streamSymbolA P t k * ‖Hin t k‖
          ≤ (sobolevGevreyWeight (P.sigma + P.b + 5) lam' P.s k
                (t • latticeToEuclidean k) * jbr t ^ (-5 : ℝ)) * ‖Hin t k‖ :=
        mul_le_mul_of_nonneg_right h13 (norm_nonneg _)
      refine le_trans h1 ?_
      have h2 : (sobolevGevreyWeight (P.sigma + P.b + 5) lam' P.s k
              (t • latticeToEuclidean k) * jbr t ^ (-5 : ℝ)) * ‖Hin t k‖
          = jbr t ^ (-5 : ℝ) * (sobolevGevreyWeight (P.sigma + P.b + 5) lam' P.s k
              (t • latticeToEuclidean k) * ‖Hin t k‖) := by ring
      rw [h2]
      exact mul_le_mul_of_nonneg_left h12 hjbr5
    have hmid0 : (0 : ℝ)
        ≤ jbr t ^ P.b * streamSymbolA P t k * ‖Hin t k‖ :=
      mul_nonneg hA0 (norm_nonneg _)
    calc jbr t ^ (2 * P.b) * streamSymbolA P t k ^ 2 * ‖Hin t k‖ ^ 2
        = (jbr t ^ P.b * streamSymbolA P t k * ‖Hin t k‖) ^ 2 := by
          rw [jbr_rpow_two_mul]; ring
      _ ≤ (jbr t ^ (-5 : ℝ) * (cc * Y k)) ^ 2 := pow_le_pow_left₀ hmid0 hmid 2
      _ = jbr t ^ (-10 : ℝ) * (cc * Y k) ^ 2 := by
          rw [mul_pow, jbr_rpow_neg_five_sq]
  -- Step 3: the time integral factors off, per mode
  have hmode : ∀ k : {k : LatticeVec d // k ≠ 0},
      Volterra.Resolvent.NbSqMode P T Hin k.1
        ≤ ENNReal.ofReal (Real.pi / 2) * (ENNReal.ofReal cc * Ksup k.1) ^ 2 := by
    intro k
    have hstep : ∀ t : ℝ, 0 ≤ t →
        ENNReal.ofReal (jbr t ^ (2 * P.b)
            * streamSymbolA P t k.1 ^ 2 * ‖Hin t k.1‖ ^ 2)
          ≤ ENNReal.ofReal ((cc * Y k.1) ^ 2) * ENNReal.ofReal (jbr t ^ (-10 : ℝ)) := by
      intro t ht
      refine le_trans (ENNReal.ofReal_le_ofReal (hpt k.1 k.2 t ht)) ?_
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg (jbr_pos t).le _)]
      exact le_of_eq (mul_comm _ _)
    have hfac : ∫⁻ t in Set.Ioc (0 : ℝ) T,
          ENNReal.ofReal ((cc * Y k.1) ^ 2) * ENNReal.ofReal (jbr t ^ (-10 : ℝ))
        = ENNReal.ofReal ((cc * Y k.1) ^ 2)
            * ∫⁻ t in Set.Ioc (0 : ℝ) T, ENNReal.ofReal (jbr t ^ (-10 : ℝ)) :=
      MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    calc Volterra.Resolvent.NbSqMode P T Hin k.1
        ≤ ∫⁻ t in Set.Ioc (0 : ℝ) T,
            ENNReal.ofReal ((cc * Y k.1) ^ 2) * ENNReal.ofReal (jbr t ^ (-10 : ℝ)) := by
          rw [Volterra.Resolvent.NbSqMode]
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using hstep t ht.1.le
      _ = ENNReal.ofReal ((cc * Y k.1) ^ 2)
            * ∫⁻ t in Set.Ioc (0 : ℝ) T, ENNReal.ofReal (jbr t ^ (-10 : ℝ)) := hfac
      _ ≤ ENNReal.ofReal ((cc * Y k.1) ^ 2) * ENNReal.ofReal (Real.pi / 2) :=
          mul_le_mul_right (lintegral_jbr_rpow_neg_ten_le T) _
      _ = ENNReal.ofReal (Real.pi / 2) * (ENNReal.ofReal (cc * Y k.1)) ^ 2 := by
          rw [ENNReal.ofReal_pow (mul_nonneg hcc0 (hY0 k.1))]
          ring
      _ ≤ ENNReal.ofReal (Real.pi / 2) * (ENNReal.ofReal cc * Ksup k.1) ^ 2 := by
          refine mul_le_mul_right (pow_le_pow_left' ?_ 2) _
          rw [ENNReal.ofReal_mul hcc0, hKsup, hY]
          exact mul_le_mul_right (ofReal_iSup_le _) _
  -- Step 4: sum, relax to all modes, and apply item 11b with `SmallData`
  have hsum : ∑' k : {k : LatticeVec d // k ≠ 0}, Volterra.Resolvent.NbSqMode P T Hin k.1
      ≤ ENNReal.ofReal (Real.pi / 2) * (ENNReal.ofReal cc) ^ 2
          * ∑' k : LatticeVec d, (Ksup k) ^ 2 := by
    refine le_trans (ENNReal.tsum_le_tsum hmode) ?_
    have hpull : ∀ k : LatticeVec d,
        ENNReal.ofReal (Real.pi / 2) * (ENNReal.ofReal cc * Ksup k) ^ 2
          = (ENNReal.ofReal (Real.pi / 2) * (ENNReal.ofReal cc) ^ 2) * (Ksup k) ^ 2 := by
      intro k; rw [mul_pow]; ring
    calc ∑' k : {k : LatticeVec d // k ≠ 0},
            ENNReal.ofReal (Real.pi / 2) * (ENNReal.ofReal cc * Ksup k.1) ^ 2
        = ∑' k : {k : LatticeVec d // k ≠ 0},
            (ENNReal.ofReal (Real.pi / 2) * (ENNReal.ofReal cc) ^ 2) * (Ksup k.1) ^ 2 :=
          tsum_congr fun k => hpull k.1
      _ ≤ ∑' k : LatticeVec d,
            (ENNReal.ofReal (Real.pi / 2) * (ENNReal.ofReal cc) ^ 2) * (Ksup k) ^ 2 :=
          tsum_kstar_le_tsum (fun k : LatticeVec d =>
            (ENNReal.ofReal (Real.pi / 2) * (ENNReal.ofReal cc) ^ 2) * (Ksup k) ^ 2)
      _ = ENNReal.ofReal (Real.pi / 2) * (ENNReal.ofReal cc) ^ 2
            * ∑' k : LatticeVec d, (Ksup k) ^ 2 := ENNReal.tsum_mul_left
  -- take square roots and finish
  have h11b := FieldTrace.tsum_fiber_sup_le (d := d) (Nat.floor P.m) hq hmu hp1 fin hvel hreg hL2
  have hbudget : ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
        weightedCoeffSq (sobolevGevreyWeight (P.sigma + P.b + 5) lam' P.s)
          (mixedCoeffUncurry (fin α)) ^ ((1 : ℝ) / 2)
      ≤ ENNReal.ofReal eps0 := by
    have hdrop : ∀ α : Fin d → ℕ,
        weightedCoeffSq (sobolevGevreyWeight (P.sigma + P.b + 5) lam' P.s)
            (mixedCoeffUncurry (fin α)) ^ ((1 : ℝ) / 2)
          ≤ weightedCoeffSq (sobolevGevreyWeight (P.sigma + P.b + 5) mu P.s)
            (mixedCoeffUncurry (fin α)) ^ ((1 : ℝ) / 2) := by
      intro α
      refine ENNReal.rpow_le_rpow ?_ (by norm_num : (0:ℝ) ≤ (1:ℝ)/2)
      exact weightedCoeffSq_mono_weight
        (fun k η => sobolevGevreyWeight_mono_lam hlamhi (P.sigma + P.b + 5) P.s k η) _
    refine le_trans (Finset.sum_le_sum fun α _ => hdrop α) ?_
    have hnn : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
        0 ≤ gevreyNormSharpAt P mu (mixedCoeffUncurry (fin α)) := fun α _ => Real.sqrt_nonneg _
    have hrw : ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
          weightedCoeffSq (sobolevGevreyWeight (P.sigma + P.b + 5) mu P.s)
            (mixedCoeffUncurry (fin α)) ^ ((1 : ℝ) / 2)
        = ENNReal.ofReal (∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
            gevreyNormSharpAt P mu (mixedCoeffUncurry (fin α))) := by
      rw [ENNReal.ofReal_sum_of_nonneg hnn]
      exact Finset.sum_congr rfl fun α hα =>
        (FieldTrace.ofReal_sqrt_toReal _ (hsmall.finite α hα)).symm
    rw [hrw]
    exact ENNReal.ofReal_le_ofReal hsmall.budget
  rw [Volterra.Resolvent.Nb]
  refine le_trans (ENNReal.rpow_le_rpow hsum (by norm_num : (0:ℝ) ≤ (1:ℝ)/2)) ?_
  -- split the root
  have hsplit : (ENNReal.ofReal (Real.pi / 2) * (ENNReal.ofReal cc) ^ 2
        * ∑' k : LatticeVec d, (Ksup k) ^ 2) ^ ((1 : ℝ) / 2)
      = ENNReal.ofReal (Real.sqrt (Real.pi / 2)) * ENNReal.ofReal cc
          * (∑' k : LatticeVec d, (Ksup k) ^ 2) ^ ((1 : ℝ) / 2) := by
    have h2 : (0 : ℝ) ≤ (1 : ℝ) / 2 := by norm_num
    rw [ENNReal.mul_rpow_of_nonneg _ _ h2, ENNReal.mul_rpow_of_nonneg _ _ h2]
    congr 2
    · rw [Real.sqrt_eq_rpow,
        ← ENNReal.ofReal_rpow_of_nonneg (by positivity) h2]
    · rw [← FieldTrace.enn_rpow_two (ENNReal.ofReal cc), ← ENNReal.rpow_mul]
      norm_num
  rw [hsplit]
  have hfinal : (∑' k : LatticeVec d, (Ksup k) ^ 2) ^ ((1 : ℝ) / 2)
      ≤ ENNReal.ofReal (FieldTrace.Csup d (Nat.floor P.m) lam' P.s (P.sigma + P.b + 5))
          * ENNReal.ofReal eps0 :=
    le_trans h11b (mul_le_mul_right hbudget _)
  have hCsup0 : (0 : ℝ)
      ≤ FieldTrace.Csup d (Nat.floor P.m) lam' P.s (P.sigma + P.b + 5) :=
    (FieldTrace.Csup_pos d (Nat.floor P.m) hq lam' P.s (P.sigma + P.b + 5)).le
  have hCinEq : ENNReal.ofReal (CinAt d (Nat.floor P.m) P lam' * eps0)
      = ENNReal.ofReal (Real.sqrt (Real.pi / 2)) * ENNReal.ofReal cc
          * (ENNReal.ofReal (FieldTrace.Csup d (Nat.floor P.m) lam' P.s
              (P.sigma + P.b + 5)) * ENNReal.ofReal eps0) := by
    have hre : CinAt d (Nat.floor P.m) P lam' * eps0
        = (Real.sqrt (Real.pi / 2) * cc)
            * (FieldTrace.Csup d (Nat.floor P.m) lam' P.s (P.sigma + P.b + 5) * eps0) := by
      rw [CinAt, hcc]; ring
    rw [hre, ENNReal.ofReal_mul (mul_nonneg (Real.sqrt_nonneg _) hcc0),
      ENNReal.ofReal_mul (Real.sqrt_nonneg _), ENNReal.ofReal_mul hCsup0]
  have hstep : ENNReal.ofReal (Real.sqrt (Real.pi / 2)) * ENNReal.ofReal cc
        * ((∑' k : LatticeVec d, (Ksup k) ^ 2) ^ ((1 : ℝ) / 2))
      ≤ ENNReal.ofReal (CinAt d (Nat.floor P.m) P lam' * eps0) := by
    rw [hCinEq]
    exact mul_le_mul_right hfinal _
  refine hstep.trans (ENNReal.ofReal_le_ofReal ?_)
  exact mul_le_mul_of_nonneg_right
    (CinAt_le_Cin d (Nat.floor P.m) P hq hmu (hlamhi.trans hmuhi))
    hsmall.eps_pos.le

end LandauDamping.Density
