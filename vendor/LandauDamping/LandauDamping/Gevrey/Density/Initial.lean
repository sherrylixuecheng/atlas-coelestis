import Mathlib
import LandauDamping.Base.GevreySymbol.GaussAbsorption
import LandauDamping.Base.GevreySymbol.Split
import LandauDamping.Gevrey.Symbols
import LandauDamping.Gevrey.BootstrapQuantities
import LandauDamping.Gevrey.Nonlinear.Regions
import AnalysisBase.Geometry.PeriodicBox

/-!
# The regularizer passes the weighted supremum — `lem:P11-Jsup`, `lem:P11-weight-domination`

P11 items 12 and 13, the two pointwise facts that `thm:P11-initial` composes.

**Item 12 (`lem:P11-Jsup`, `eq:P11-Jsup`)** — smearing a mixed coefficient field against `Θ_ε`,
through *any* symbol bounded by `1`, costs the constant `2^{r/2}Γ_*(r,μ,p)` in the weighted
supremum norm:

    Ψ(k,η) · |∫ Θ_ε(η-ξ) m(k,ξ) â(k,ξ) dξ|  ≤  2^{r/2} Γ_*(r,μ,p) · sup_ξ (Ψ(k,ξ)|â(k,ξ)|).

The source states this for `J_ε` (`m = σ_ε`) and asks that it be restated for `J^♭_ε`
(`m = Π_ε(k)`, constant in `ξ`). **Stating it at an arbitrary bounded symbol `m` makes both
instances one-line corollaries and makes this whole file independent of the P11 repair** — no
declaration here mentions `Jeps`, `Seps`, `Π_ε` or `σ_ε`. That is the change that lets the packet
be sliced, and it is the reason slice 1 touches no landed statement.

⚠ `C5` of the source is binding: the constant is `2^{r/2}Γ_*(r,μ,p)`, **not `1`**. The `2^{r/2}`
is the Peetre cost of moving the weight from `η` to the integration variable `ξ`
(`lem:P11-symbol-split`), and the `Γ_*` is the Gevrey-weighted absorption cost of the smearing
(`lem:P11-heat`); neither can be dropped.

**Item 13 (`lem:P11-weight-domination`, `eq:P11-weight-domination`)** — the bootstrap weight
`⟨t⟩^b 𝒜(t,k,kt)` is dominated by the *data* weight `𝖣 = W_{σ+b+5,λ₁,s_*}` on the kinetic line,
with five orders of decay to spare. Those five orders are what makes the `t`-integral of
`thm:P11-initial` converge (`∫₀^∞⟨t⟩^{-10} = 35π/256`), and they are why the sharp norm carries
`σ+b+5` and not `σ+b`.

## The `⨆` in item 12 is a real supremum, so it carries its `BddAbove`

`⨆ ξ, (Ψ(k,ξ)|â(k,ξ)|)` is `Real.sSup` of the range, which is Mathlib's **junk value `0`** when
the range is unbounded above. Without a boundedness hypothesis the statement would therefore be
*false*, not merely unprovable: the left-hand side is generally positive while the right-hand side
collapses to `0`.

The blueprint's signature omitted that hypothesis (its probe certifies elaboration, not truth),
and this is exactly the trap its own §Risks 4 names. It is supplied here as `hbdd`, following the
pattern the deferral register prescribes (`MATH-P09-closure`'s `bddE` field, P09 item 9). In the
source the supremum is the quantity *being estimated* and is finite by construction, so this is a
transcription correction rather than a mathematical weakening — but it **is** a signature change
and is recorded as such on the module page.
-/

open MeasureTheory
open CylinderFourier
open LandauDamping
open PeriodicBox

namespace LandauDamping.Density

variable {d : ℕ}

/-! ## Item 13 — the bootstrap weight is dominated by the data weight -/

/-- **`lem:P11-weight-domination` (`eq:P11-weight-domination`), bracket form.** For `t ≥ 0` and
every nonzero mode `k`,

`⟨t⟩^b 𝒜(t,k,kt) ≤ 𝖣(k,kt) · ⟨k,kt⟩^{-5}`,

where `𝒜(t,k,kt) = streamSymbolA P t k = e^{λ(t)⟨K⟩^s}⟨K⟩^σ` and
`𝖣 = W_{σ+b+5,λ₁,s}` is the weight of `SmallData`, at `K = (k, kt)`.

Two independent comparisons, each between nonnegative factors:

* `⟨t⟩^b ≤ ⟨K⟩^b` — `lem:P11-bracket`(v), which is the **landed**
  `CylinderFourier.jbr_le_mixedBracket_onLine` (`Gevrey/Nonlinear/Regions.lean`, P08), raised to
  the `b`-power; **this is the only place `k ≠ 0` is used**;
* `λ(t) < λ₁` for `t ≥ 0` (`lam_lt_lam1`), giving `e^{λ(t)⟨K⟩^s} ≤ e^{λ₁⟨K⟩^{s}}`;
* the exponent bookkeeping `σ + b = (σ+b+5) - 5`.

**Retyped 2026-09-04 from `P.sstar` to `P.s`** (`MATH-MAIN-same-exponent`), tracking the same
retype of `SmallData`/`gevreyNormSharp` in `Gevrey/InitialBounds.lean`. The old statement spent an
extra step `⟨K⟩^s ≤ ⟨K⟩^{s_*}` on top of `λ(t) ≤ λ₁`; that step was never necessary — only
`λ(t) ≤ λ₁` does work here — so the `P.s` form below is **strictly stronger** than the `s_*` form
it replaces, and no consumer loses anything. This is the item-13 half of the datum-threshold
repair; the item-11b half is the `hreg` retype in `Gevrey/Density/InitialNb.lean`.

The `t = 0` cousin of this statement is the landed
`gevreyWeightB_zero_le_gevreyWeightSharp` (also at `P.s`).

**Regime: `t ≥ 0`, as in the source.** This statement used to be recorded here as *stronger* than
the source, on the ground that no comparison used the sign of `t`. That ceased to be true when P09
Slice B (`DEC-10`) replaced `lam` by the derivative-first radius: `λ†` is decreasing on all of `ℝ`,
so `λ(t) < λ₁` now holds only for `t ≥ 0` (`lam_lt_lam1`), and the hypothesis is back. -/
theorem jbr_rpow_mul_streamSymbolA_le_sharp (P : LDParameters d) (t : ℝ) (ht : 0 ≤ t)
    {mu : ℝ} (hmu : lam P t ≤ mu) {k : LatticeVec d} (hk : k ≠ 0) :
    jbr t ^ P.b * streamSymbolA P t k
      ≤ sobolevGevreyWeight (P.sigma + P.b + 5) mu P.s k (t • latticeToEuclidean k)
          * mixedBracket k (t • latticeToEuclidean k) ^ (-5 : ℝ) := by
  set K := mixedBracket k (t • latticeToEuclidean k) with hK
  have hK1 : 1 ≤ K := one_le_mixedBracket _ _
  have hK0 : 0 < K := lt_of_lt_of_le zero_lt_one hK1
  have hb : (0 : ℝ) ≤ P.b := by linarith [P.hb]
  have hσ : (0 : ℝ) ≤ P.sigma := sigma_nonneg P
  -- (i) the time bracket is dominated on the kinetic line
  have htime : jbr t ^ P.b ≤ K ^ P.b :=
    Real.rpow_le_rpow (jbr_pos t).le (jbr_le_mixedBracket_onLine t hk) hb
  -- (ii) the Gevrey exponential comparison, at the *same* exponent: only `λ(t) ≤ λ₁` is used
  have hexp : Real.exp (lam P t * K ^ P.s) ≤ Real.exp (mu * K ^ P.s) := by
    refine Real.exp_le_exp.mpr ?_
    exact mul_le_mul_of_nonneg_right hmu (Real.rpow_nonneg hK0.le _)
  -- (iii) the exponent bookkeeping
  have hexps : K ^ (P.sigma + P.b + 5) * K ^ (-5 : ℝ) = K ^ P.b * K ^ P.sigma := by
    rw [← Real.rpow_add hK0, ← Real.rpow_add hK0]
    congr 1
    ring
  calc jbr t ^ P.b * streamSymbolA P t k
      = jbr t ^ P.b * (Real.exp (lam P t * K ^ P.s) * K ^ P.sigma) := by
        rw [streamSymbolA, symbolA, hK]
    _ ≤ K ^ P.b * (Real.exp (mu * K ^ P.s) * K ^ P.sigma) := by
        refine mul_le_mul htime (mul_le_mul_of_nonneg_right hexp (Real.rpow_nonneg hK0.le _))
          (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hK0.le _))
          (Real.rpow_nonneg hK0.le _)
    _ = (K ^ (P.sigma + P.b + 5) * Real.exp (mu * K ^ P.s)) * K ^ (-5 : ℝ) := by
        rw [show K ^ (P.sigma + P.b + 5) * Real.exp (mu * K ^ P.s) * K ^ (-5 : ℝ)
            = (K ^ (P.sigma + P.b + 5) * K ^ (-5 : ℝ)) * Real.exp (mu * K ^ P.s) by ring,
          hexps]
        ring
    _ = sobolevGevreyWeight (P.sigma + P.b + 5) mu P.s k
            (t • latticeToEuclidean k) * K ^ (-5 : ℝ) := by
        rw [sobolevGevreyWeight, hK]

/-- **`lem:P11-weight-domination`, time form.** The same bound with the spare decay read on the
*time* bracket rather than the mixed one:

`⟨t⟩^b 𝒜(t,k,kt) ≤ 𝖣(k,kt) · ⟨t⟩^{-5}`.

This is the form `thm:P11-initial` integrates, because `∫₀^∞ ⟨t⟩^{-10} dt = 35π/256 < ∞` is a
statement about the time variable. It follows from the bracket form because `⟨t⟩ ≤ ⟨K⟩` and the
exponent `-5` is negative, so the *larger* base gives the *smaller* power.

Regime: `t ≥ 0`, inherited from `jbr_rpow_mul_streamSymbolA_le_sharp`; and the Gevrey exponent is
`P.s`, inherited from the same (`MATH-MAIN-same-exponent`). -/
theorem jbr_rpow_mul_streamSymbolA_le_sharp_time (P : LDParameters d) (t : ℝ) (ht : 0 ≤ t)
    {mu : ℝ} (hmu : lam P t ≤ mu) {k : LatticeVec d} (hk : k ≠ 0) :
    jbr t ^ P.b * streamSymbolA P t k
      ≤ sobolevGevreyWeight (P.sigma + P.b + 5) mu P.s k (t • latticeToEuclidean k)
          * jbr t ^ (-5 : ℝ) := by
  refine le_trans (jbr_rpow_mul_streamSymbolA_le_sharp P t ht hmu hk) ?_
  refine mul_le_mul_of_nonneg_left ?_ (sobolevGevreyWeight_nonneg _ _ _ _ _)
  exact Real.rpow_le_rpow_of_nonpos (jbr_pos t) (jbr_le_mixedBracket_onLine t hk) (by norm_num)

/-! ## Item 12 — the regularizer passes the weighted supremum -/

/-- **`lem:P11-Jsup` (`eq:P11-Jsup`), at an arbitrary bounded symbol.**

For `0 < ε ≤ 1`, `0 ≤ μ`, `0 < p ≤ 1`, `0 ≤ r`, any symbol `m` with `|m| ≤ 1`, and any mixed
coefficient field `a` whose weighted fiber supremum is finite,

`Ψ(k,η)·|∫ Θ_ε(η-ξ) m(k,ξ) â(k,ξ) dξ| ≤ 2^{r/2} Γ_*(r,μ,p) · sup_ξ (Ψ(k,ξ)|â(k,ξ)|)`

with `Ψ = W_{r,μ,p} = sobolevGevreyWeight r μ p`.

**Generalized on purpose** (see the module docstring): `m` is arbitrary, so `m = σ_ε` recovers the
source's `J_ε` statement and `m = Π_ε(k)` recovers the repaired `J^♭_ε` one, each in one line, and
neither the regularizer nor the repair is mentioned here.

Route, exactly `eq:P11-Jsup`'s:

1. `|∫ f| ≤ ∫ |f|` and `|m| ≤ 1` reduce to `∫ Θ_ε(η-ξ)|â(k,ξ)| dξ` — this is where `hint` is
   spent, as the majorant of the comparison;
2. the weight is moved from `η` to `ξ` by `lem:P11-symbol-split` at the split
   `(k,η) = (k,ξ) + (0, η-ξ)`, which costs `2^{r/2} e^{μ⟨η-ξ⟩^p}⟨η-ξ⟩^r` — the second bracket is
   `⟨0,η-ξ⟩ = ⟨η-ξ⟩` by `mixedBracket_zero_left`;
3. `Ψ(k,ξ)|â(k,ξ)| ≤ sup` pulls the field out;
4. what remains is `∫ Θ_ε(η-ξ) e^{μ⟨η-ξ⟩^p}⟨η-ξ⟩^r dξ`, which is `∫ Θ_ε(w) e^{μ⟨w⟩^p}⟨w⟩^r dw`
   by reflection-and-translation invariance (`integral_sub_left_eq_self`) and hence `≤ Γ_*` by
   `lem:P11-heat`.

Note the hypothesis list contains **no** `p < 2`: `p ≤ 1` is what `lem:P11-symbol-split` needs and
it already implies the `p < 2` that `lem:P11-heat` needs. -/
theorem sup_conv_le_of_symbol_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) {mu p r : ℝ}
    (hmu : 0 ≤ mu) (hp0 : 0 < p) (hp1 : p ≤ 1) (hr : 0 ≤ r)
    (m : LatticeVec d → EuclideanSpace ℝ (Fin d) → ℝ) (hm : ∀ k ξ, |m k ξ| ≤ 1)
    (a : FieldTrace.MixedCoeffField d d)
    (hint : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
        FieldTrace.thetaepsHeat ε (η - ξ) * ‖a k ξ‖) volume)
    (k : LatticeVec d)
    (hbdd : BddAbove (Set.range (fun ξ : EuclideanSpace ℝ (Fin d) =>
      sobolevGevreyWeight r mu p k ξ * ‖a k ξ‖)))
    (η : EuclideanSpace ℝ (Fin d)) :
    sobolevGevreyWeight r mu p k η
        * ‖∫ ξ : EuclideanSpace ℝ (Fin d),
            (FieldTrace.thetaepsHeat ε (η - ξ) : ℂ) * (m k ξ : ℂ) * a k ξ‖
      ≤ 2 ^ (r / 2) * FieldTrace.GammaStar d r mu p
          * ⨆ ξ : EuclideanSpace ℝ (Fin d), (sobolevGevreyWeight r mu p k ξ * ‖a k ξ‖) := by
  classical
  set S : ℝ := ⨆ ξ : EuclideanSpace ℝ (Fin d), (sobolevGevreyWeight r mu p k ξ * ‖a k ξ‖) with hSdef
  have hSle : ∀ ξ : EuclideanSpace ℝ (Fin d),
      sobolevGevreyWeight r mu p k ξ * ‖a k ξ‖ ≤ S := fun ξ => le_ciSup hbdd ξ
  have hS0 : 0 ≤ S :=
    le_trans (mul_nonneg (sobolevGevreyWeight_nonneg _ _ _ _ _) (norm_nonneg _)) (hSle η)
  have hΨ0 : (0 : ℝ) ≤ sobolevGevreyWeight r mu p k η := sobolevGevreyWeight_nonneg _ _ _ _ _
  -- the Gevrey-weighted kernel, as a function of the smearing variable
  set g : EuclideanSpace ℝ (Fin d) → ℝ := fun w =>
    FieldTrace.thetaepsHeat ε w * Real.exp (mu * jbr w ^ p) * jbr w ^ r with hgdef
  have hgint : Integrable g volume :=
    FieldTrace.integrable_thetaepsHeat_mul_gevrey hε0 hε1 hr hmu hp0 (by linarith)
  have hgnn : ∀ w : EuclideanSpace ℝ (Fin d), 0 ≤ g w := by
    intro w
    rw [hgdef]
    refine mul_nonneg (mul_nonneg (FieldTrace.thetaepsHeat_nonneg hε0 w) (Real.exp_pos _).le) ?_
    exact Real.rpow_nonneg (jbr_pos w).le _
  -- (1) `|∫ f| ≤ ∫ Θ_ε(η-ξ)‖â(k,ξ)‖`
  have h1 : ‖∫ ξ : EuclideanSpace ℝ (Fin d),
        (FieldTrace.thetaepsHeat ε (η - ξ) : ℂ) * (m k ξ : ℂ) * a k ξ‖
      ≤ ∫ ξ : EuclideanSpace ℝ (Fin d), FieldTrace.thetaepsHeat ε (η - ξ) * ‖a k ξ‖ := by
    refine le_trans (norm_integral_le_integral_norm _) ?_
    refine MeasureTheory.integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun ξ => norm_nonneg _) (hint k η)
      (Filter.Eventually.of_forall fun ξ => ?_)
    simp only []
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (FieldTrace.thetaepsHeat_nonneg hε0 _)]
    calc FieldTrace.thetaepsHeat ε (η - ξ) * |m k ξ| * ‖a k ξ‖
        ≤ FieldTrace.thetaepsHeat ε (η - ξ) * 1 * ‖a k ξ‖ := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hm k ξ) (FieldTrace.thetaepsHeat_nonneg hε0 _))
            (norm_nonneg _)
      _ = FieldTrace.thetaepsHeat ε (η - ξ) * ‖a k ξ‖ := by ring
  -- (2)-(3) the pointwise weight move, at the split `(k,η) = (k,ξ) + (0, η-ξ)`
  have hpt : ∀ ξ : EuclideanSpace ℝ (Fin d),
      sobolevGevreyWeight r mu p k η * (FieldTrace.thetaepsHeat ε (η - ξ) * ‖a k ξ‖)
        ≤ 2 ^ (r / 2) * S * g (η - ξ) := by
    intro ξ
    have hsplit := sobolevGevreyWeight_prod_le_of_bare (d := d) (n := d) (r := r) (s := p)
      (lam := mu) hr hp0.le hp1 hmu k 0 η (η - ξ)
    rw [sub_zero, sub_sub_cancel, mixedBracket_zero_left] at hsplit
    have hkernnn : (0 : ℝ) ≤ FieldTrace.thetaepsHeat ε (η - ξ) :=
      FieldTrace.thetaepsHeat_nonneg hε0 _
    calc sobolevGevreyWeight r mu p k η * (FieldTrace.thetaepsHeat ε (η - ξ) * ‖a k ξ‖)
        ≤ (2 ^ (r / 2) * sobolevGevreyWeight r mu p k ξ
              * Real.exp (mu * jbr (η - ξ) ^ p) * jbr (η - ξ) ^ r)
            * (FieldTrace.thetaepsHeat ε (η - ξ) * ‖a k ξ‖) := by
          refine mul_le_mul_of_nonneg_right hsplit ?_
          exact mul_nonneg hkernnn (norm_nonneg _)
      _ = (2 ^ (r / 2) * Real.exp (mu * jbr (η - ξ) ^ p) * jbr (η - ξ) ^ r
              * FieldTrace.thetaepsHeat ε (η - ξ))
            * (sobolevGevreyWeight r mu p k ξ * ‖a k ξ‖) := by ring
      _ ≤ (2 ^ (r / 2) * Real.exp (mu * jbr (η - ξ) ^ p) * jbr (η - ξ) ^ r
              * FieldTrace.thetaepsHeat ε (η - ξ)) * S := by
          refine mul_le_mul_of_nonneg_left (hSle ξ) ?_
          refine mul_nonneg (mul_nonneg (mul_nonneg ?_ (Real.exp_pos _).le) ?_) hkernnn
          · exact Real.rpow_nonneg (by norm_num) _
          · exact Real.rpow_nonneg (jbr_pos _).le _
      _ = 2 ^ (r / 2) * S * g (η - ξ) := by rw [hgdef]; ring
  -- (4) integrate the pointwise bound and quote `lem:P11-heat`
  have hmajint : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) => 2 ^ (r / 2) * S * g (η - ξ))
      volume := (hgint.comp_sub_left η).const_mul _
  have h4 : ∫ ξ : EuclideanSpace ℝ (Fin d),
        sobolevGevreyWeight r mu p k η * (FieldTrace.thetaepsHeat ε (η - ξ) * ‖a k ξ‖)
      ≤ 2 ^ (r / 2) * S * ∫ w : EuclideanSpace ℝ (Fin d), g w := by
    refine le_trans (MeasureTheory.integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun ξ => ?_) hmajint
      (Filter.Eventually.of_forall hpt)) (le_of_eq ?_)
    · exact mul_nonneg hΨ0
        (mul_nonneg (FieldTrace.thetaepsHeat_nonneg hε0 _) (norm_nonneg _))
    · rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_sub_left_eq_self g volume η]
  have hGamma : ∫ w : EuclideanSpace ℝ (Fin d), g w ≤ FieldTrace.GammaStar d r mu p :=
    FieldTrace.integral_thetaepsHeat_mul_gevrey_le hε0 hε1 hr hmu hp0 (by linarith)
  calc sobolevGevreyWeight r mu p k η
        * ‖∫ ξ : EuclideanSpace ℝ (Fin d),
            (FieldTrace.thetaepsHeat ε (η - ξ) : ℂ) * (m k ξ : ℂ) * a k ξ‖
      ≤ sobolevGevreyWeight r mu p k η
          * ∫ ξ : EuclideanSpace ℝ (Fin d), FieldTrace.thetaepsHeat ε (η - ξ) * ‖a k ξ‖ :=
        mul_le_mul_of_nonneg_left h1 hΨ0
    _ = ∫ ξ : EuclideanSpace ℝ (Fin d),
          sobolevGevreyWeight r mu p k η * (FieldTrace.thetaepsHeat ε (η - ξ) * ‖a k ξ‖) :=
        (MeasureTheory.integral_const_mul _ _).symm
    _ ≤ 2 ^ (r / 2) * S * ∫ w : EuclideanSpace ℝ (Fin d), g w := h4
    _ ≤ 2 ^ (r / 2) * S * FieldTrace.GammaStar d r mu p := by
        refine mul_le_mul_of_nonneg_left hGamma ?_
        exact mul_nonneg (Real.rpow_nonneg (by norm_num) _) hS0
    _ = 2 ^ (r / 2) * FieldTrace.GammaStar d r mu p * S := by ring

end LandauDamping.Density
