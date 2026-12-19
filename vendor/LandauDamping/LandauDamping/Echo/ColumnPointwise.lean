import LandauDamping.Base.SchurTestPtwise
import LandauDamping.Echo.SchurAssembly

/-!
# The reaction kernel's **pointwise-in-time** column mass (BMM `lem:ptwiseTimeResponse`)

The landed column bounds `Echo.res_col_bound` / `Echo.echo_col_bound` control the **`t`-integrated**
column mass `∑'_k ∫⁻_{[0,∞)} Sch(t,τ,k,ℓ) dt`, which is what `SchurTest.ColBound` means and what
the `L²`-in-time Schur test consumes.  BMM's pointwise density estimate (`lem:Ptwise`) needs the
*other* column mass — at a **fixed output time**, with no `t`-integration:

    sup_{0 ≤ τ ≤ t} sup_ℓ ∑_k K̄_{k,ℓ}(t,τ) ≲ ⟨t⟩ ,

the source's `lem:ptwiseTimeResponse` (`:2468-2484`).  The two are different suprema of the same
kernel and neither implies the other; this module proves the second one for `Echo.Sch` and
`Echo.SchC`, in `SchurTest.ColBoundPt` shape.

## The proof, and where the `⟨t⟩` comes from

BMM's own proof applies the bracket sub-additivity `ineq:Comps` to the per-mode integrand at the
single time `t`, and reads off `⟨τ⟩ ≤ ⟨t⟩` for the surviving polynomial factor.  Here the kernel's
polynomial factors are `⟨t⟩^b/⟨τ⟩^b` (the time weight this repository carries and BMM does not) and
`t − τ`, so the argument splits the drift decay `e^{-cλ(τ)⟨k−ℓ, kt−ℓτ⟩ˢ}` in half:

* one half absorbs the **whole** time-weight ratio, by the geometric fact
  `jbr_le_three_mul_mixedBracket_mul_jbr` below: for `0 ≤ τ ≤ t`,
  `⟨t⟩ ≤ 3·⟨k−ℓ, kt−ℓτ⟩·⟨τ⟩`.  Hence `⟨t⟩^b/⟨τ⟩^b ≤ 3^b⟨k−ℓ, kt−ℓτ⟩^b`, and `y^b e^{-γyˢ}` is
  bounded on `y ≥ 1` (`pow_mul_exp_neg_rpow_bounded`).  So the time weight costs a **constant**,
  not a power of `⟨t⟩`;
* the other half survives as `e^{-(cλ_∞/2)|k−ℓ|ˢ}` and, against the amplitude's `|k|/|ℓ|` with
  `|ℓ| ≥ 1`, sums over `k` to the finite `Sw + S` (`weighted_latMag_shift_tsum_le`).

The single power of `⟨t⟩` in the conclusion is therefore exactly the kernel's own `t − τ ≤ ⟨t⟩`,
matching the source's `⟨τ⟩ ≤ ⟨t⟩` role — and it is the source of `lem:Ptwise`'s linear-in-`t` loss.

The geometric fact is the one genuinely new step.  It says the drift bracket cannot stay small
while `t − τ` is large compared with `τ`: writing `kt − ℓτ = (t−τ)k + τ(k−ℓ)`, either `|k−ℓ|`
already exceeds `(t−τ)/(2max(τ,1))`, or the second term is too small to cancel the first and
`|kt−ℓτ| ≥ (t−τ)/2`.  Both branches use `|k| ≥ 1`.

## Interval and regime

`0 ≤ τ`, every real `t` (for `t < τ` the kernel vanishes by causality), every `ℓ ≠ 0`.  Constants
depend only on `(d, P, s, c)` — never on `t`, `τ`, `k` or `ℓ`.  Parameters: `0 < c`, `0 < s ≤ 1`.
No hypothesis relating `P.a` and `s` is needed, unlike the `t`-integrated column bound.

## Source

BMM, *Landau damping: paraproducts and Gevrey regularity* (arXiv:1311.2870),
`lem:ptwiseTimeResponse` (`:2468-2473`) and its proof (`:2474-2484`); register entry
`_formalization/deferrals.yaml#MATH-R6R7-ptwise-column`.

## Main theorems

* `Echo.jbr_le_three_mul_mixedBracket_mul_jbr` — the geometric fact `⟨t⟩ ≤ 3⟨k−ℓ,kt−ℓτ⟩⟨τ⟩`.
* `Echo.exists_jbrRatio_mul_exp_le` — the time weight costs a constant.
* `Echo.Sch_le_ptwise_majorant` — the per-mode pointwise majorant.
* `Echo.exists_colBoundPt_Sch`, `Echo.exists_colBoundPt_SchC` — `lem:ptwiseTimeResponse`.
-/

open MeasureTheory
open scoped ENNReal NNReal
open CylinderFourier PeriodicBox SchurTest

namespace LandauDamping.Echo

variable {d : ℕ}

/-! ## The drift bracket, from below -/

/-- `modeVel t k = t • kvec k` — the two spellings of the same vector. -/
theorem modeVel_eq_smul_kvec (t : ℝ) (k : Lat d) : modeVel t k = t • kvec k := rfl

/-- The algebraic split `kt − ℓτ = (t−τ)·k + τ·(k−ℓ)`, which is what makes the drift bracket see
the time gap `t − τ`. -/
theorem modeVel_sub_eq (t τ : ℝ) (k ℓ : Lat d) :
    modeVel t k - modeVel τ ℓ = (t - τ) • kvec k + τ • (kvec k - kvec ℓ) := by
  simp only [modeVel_eq_smul_kvec, sub_smul, smul_sub]
  abel

/-- **The drift, from below.**  For `0 ≤ τ ≤ t` and nonzero modes,
`(t−τ) − τ|k−ℓ| ≤ |kt − ℓτ|`: the `(t−τ)k` term has length at least `t − τ` (because `|k| ≥ 1`),
and the `τ(k−ℓ)` term can cancel at most `τ|k−ℓ|` of it. -/
theorem rmag_modeVel_sub_ge_gap (t τ : ℝ) (hτt : τ ≤ t) (hτ0 : 0 ≤ τ) (k ℓ : Lat d) :
    (t - τ) - τ * latMag (k.val - ℓ.val) ≤ rmag (modeVel t k - modeVel τ ℓ) := by
  have htmτ : (0 : ℝ) ≤ t - τ := by linarith
  have hk1 : (1 : ℝ) ≤ rmag (kvec k) := one_le_rmag_kvec k
  have hsplit : ((t - τ) • kvec k : EuclideanSpace ℝ (Fin d))
      = (modeVel t k - modeVel τ ℓ) - τ • (kvec k - kvec ℓ) := by
    rw [modeVel_sub_eq t τ k ℓ]
    abel
  have hnorm1 : ‖((t - τ) • kvec k : EuclideanSpace ℝ (Fin d))‖ = (t - τ) * rmag (kvec k) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg htmτ]
    rfl
  have hnorm2 : ‖(τ • (kvec k - kvec ℓ) : EuclideanSpace ℝ (Fin d))‖
      = τ * latMag (k.val - ℓ.val) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ0, latMag_sub_eq_rmag_kvec_sub]
    rfl
  have hle : ‖((t - τ) • kvec k : EuclideanSpace ℝ (Fin d))‖
      ≤ ‖(modeVel t k - modeVel τ ℓ : EuclideanSpace ℝ (Fin d))‖
        + ‖(τ • (kvec k - kvec ℓ) : EuclideanSpace ℝ (Fin d))‖ := by
    rw [hsplit]; exact norm_sub_le _ _
  rw [hnorm1, hnorm2] at hle
  have hrη : rmag (modeVel t k - modeVel τ ℓ)
      = ‖(modeVel t k - modeVel τ ℓ : EuclideanSpace ℝ (Fin d))‖ := rfl
  rw [hrη]
  nlinarith [hle, mul_le_mul_of_nonneg_left hk1 htmτ]

/-- **The time gap is controlled by the drift bracket.**  For `0 ≤ τ ≤ t`,

    t − τ ≤ 2·max(τ,1)·⟨k−ℓ, kt−ℓτ⟩ .

Two branches on whether `|k−ℓ|·max(τ,1)` already exceeds `(t−τ)/2`: if it does, the bracket
dominates `|k−ℓ|`; if it does not, the cancellation in `kt − ℓτ = (t−τ)k + τ(k−ℓ)` is at most half
the first term, so the bracket dominates `|kt−ℓτ| ≥ (t−τ)/2`. -/
theorem sub_le_two_mul_max_mul_mixedBracket (t τ : ℝ) (hτ0 : 0 ≤ τ) (hτt : τ ≤ t) (k ℓ : Lat d) :
    t - τ ≤ 2 * max τ 1 * mixedBracket (k.val - ℓ.val) (modeVel t k - modeVel τ ℓ) := by
  set M : ℝ := max τ 1 with hM
  set MB : ℝ := mixedBracket (k.val - ℓ.val) (modeVel t k - modeVel τ ℓ) with hMB
  have hM1 : (1 : ℝ) ≤ M := le_max_right _ _
  have hMτ : τ ≤ M := le_max_left _ _
  have hMB1 : (1 : ℝ) ≤ MB := one_le_mixedBracket _ _
  have hlat : latMag (k.val - ℓ.val) ≤ MB := latticeNorm_le_mixedBracket _ _
  have hlat0 : (0 : ℝ) ≤ latMag (k.val - ℓ.val) := latMag_nonneg _
  have hnorm : rmag (modeVel t k - modeVel τ ℓ) ≤ MB := norm_le_mixedBracket _ _
  have htmτ : (0 : ℝ) ≤ t - τ := by linarith
  rcases le_or_gt ((t - τ) / 2) (latMag (k.val - ℓ.val) * M) with hcase | hcase
  · -- `|k−ℓ|·M ≥ (t−τ)/2`, and the bracket dominates `|k−ℓ|`
    nlinarith [hcase, mul_le_mul_of_nonneg_right hlat (by linarith : (0 : ℝ) ≤ M)]
  · -- `|k−ℓ|·M < (t−τ)/2`: the cancellation is too small
    have hcomm : M * latMag (k.val - ℓ.val) = latMag (k.val - ℓ.val) * M := mul_comm _ _
    have hτlat : τ * latMag (k.val - ℓ.val) ≤ M * latMag (k.val - ℓ.val) :=
      mul_le_mul_of_nonneg_right hMτ hlat0
    have hgap := rmag_modeVel_sub_ge_gap t τ hτt hτ0 k ℓ
    have hhalf : (t - τ) / 2 ≤ rmag (modeVel t k - modeVel τ ℓ) := by
      rw [hcomm] at hτlat
      linarith
    nlinarith [hhalf, hnorm, mul_nonneg (sub_nonneg.mpr hM1) (by linarith : (0 : ℝ) ≤ MB)]

/-- **The geometric fact.**  For `0 ≤ τ ≤ t` and nonzero modes,

    ⟨t⟩ ≤ 3·⟨k−ℓ, kt−ℓτ⟩·⟨τ⟩ .

This is what lets the kernel's whole `⟨t⟩^b/⟨τ⟩^b` time weight be absorbed by half of the drift
decay, at the cost of a constant.  Route: `⟨t⟩ ≤ ⟨τ⟩ + (t−τ)` (the bracket is `1`-Lipschitz),
`t − τ ≤ 2max(τ,1)·MB` (`sub_le_two_mul_max_mul_mixedBracket`), and `max(τ,1) ≤ ⟨τ⟩`. -/
theorem jbr_le_three_mul_mixedBracket_mul_jbr (t τ : ℝ) (hτ0 : 0 ≤ τ) (hτt : τ ≤ t)
    (k ℓ : Lat d) :
    jbr t ≤ 3 * mixedBracket (k.val - ℓ.val) (modeVel t k - modeVel τ ℓ) * jbr τ := by
  set MB : ℝ := mixedBracket (k.val - ℓ.val) (modeVel t k - modeVel τ ℓ) with hMB
  have hMB1 : (1 : ℝ) ≤ MB := one_le_mixedBracket _ _
  have hjτ1 : (1 : ℝ) ≤ jbr τ := one_le_jbr τ
  have hjτ0 : (0 : ℝ) < jbr τ := jbr_pos τ
  have hjt0 : (0 : ℝ) < jbr t := jbr_pos t
  have htmτ : (0 : ℝ) ≤ t - τ := by linarith
  have hsqτ : jbr τ ^ 2 = 1 + τ ^ 2 := by
    rw [jbr_real]; exact Real.sq_sqrt (by positivity)
  have hsqt : jbr t ^ 2 = 1 + t ^ 2 := by
    rw [jbr_real]; exact Real.sq_sqrt (by positivity)
  have hτle : τ ≤ jbr τ := by nlinarith [hsqτ, hjτ0, hτ0]
  -- Step 1: `⟨t⟩ ≤ ⟨τ⟩ + (t − τ)`
  have hX0 : (0 : ℝ) ≤ jbr τ + (t - τ) := by linarith
  have hXsq : 1 + t ^ 2 ≤ (jbr τ + (t - τ)) ^ 2 := by nlinarith [hsqτ, hτle, htmτ]
  have hlip : jbr t ≤ jbr τ + (t - τ) := by nlinarith [hsqt, hXsq, hX0, hjt0]
  -- Step 2: `max(τ,1) ≤ ⟨τ⟩`
  have hmax : max τ 1 ≤ jbr τ := max_le hτle hjτ1
  -- Step 3: `t − τ ≤ 2max(τ,1)·MB ≤ 2⟨τ⟩·MB`
  have hgap := sub_le_two_mul_max_mul_mixedBracket t τ hτ0 hτt k ℓ
  have hgap' : t - τ ≤ 2 * jbr τ * MB := by
    refine le_trans hgap ?_
    nlinarith [hmax, (by linarith : (0 : ℝ) ≤ MB)]
  nlinarith [hlip, hgap', mul_nonneg hjτ0.le (sub_nonneg.mpr hMB1)]

/-! ## The time weight costs only a constant -/

/-- **The time-weight ratio, absorbed.**  For `0 ≤ τ ≤ t` and any decay rate `γ > 0`,

    (⟨t⟩^b/⟨τ⟩^b)·e^{-γ⟨k−ℓ, kt−ℓτ⟩ˢ} ≤ C(d,P,γ,s) ,

a constant uniform in `t`, `τ`, `k` and `ℓ`.  Route: `jbr_le_three_mul_mixedBracket_mul_jbr` gives
`⟨t⟩^b/⟨τ⟩^b ≤ 3^b·MB^b`, and `y ↦ y^b e^{-γyˢ}` is bounded on `y ≥ 1`
(`pow_mul_exp_neg_rpow_bounded`), where `MB ≥ 1`.

This is the step that keeps the pointwise column mass linear — not `⟨t⟩^{b+1}` — in `t`. -/
theorem exists_jbrRatio_mul_exp_le (P : LDParameters d) {γ s : ℝ} (hγ : 0 < γ) (hs : 0 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t τ : ℝ), 0 ≤ τ → τ ≤ t → ∀ k ℓ : Lat d,
      jbr t ^ P.b / jbr τ ^ P.b
          * Real.exp (-γ * mixedBracket (k.val - ℓ.val) (modeVel t k - modeVel τ ℓ) ^ s)
        ≤ C := by
  have hb0 : (0 : ℝ) ≤ P.b := by linarith [P.hb]
  obtain ⟨C₀, hC₀0, hC₀⟩ := pow_mul_exp_neg_rpow_bounded (P := P.b) (q := s) (γ := γ) hb0 hs hγ
  refine ⟨3 ^ P.b * C₀, mul_nonneg (Real.rpow_nonneg (by norm_num) _) hC₀0, ?_⟩
  intro t τ hτ0 hτt k ℓ
  set MB : ℝ := mixedBracket (k.val - ℓ.val) (modeVel t k - modeVel τ ℓ) with hMB
  have hMB1 : (1 : ℝ) ≤ MB := one_le_mixedBracket _ _
  have hMB0 : (0 : ℝ) < MB := by linarith
  have hjτ0 : (0 : ℝ) < jbr τ := jbr_pos τ
  have hjt0 : (0 : ℝ) < jbr t := jbr_pos t
  have hjτb : (0 : ℝ) < jbr τ ^ P.b := Real.rpow_pos_of_pos hjτ0 _
  have hkey := jbr_le_three_mul_mixedBracket_mul_jbr t τ hτ0 hτt k ℓ
  have hpow : jbr t ^ P.b ≤ 3 ^ P.b * MB ^ P.b * jbr τ ^ P.b := by
    have h1 : jbr t ^ P.b ≤ (3 * MB * jbr τ) ^ P.b := Real.rpow_le_rpow hjt0.le hkey hb0
    have h2 : (3 * MB * jbr τ : ℝ) ^ P.b = 3 ^ P.b * MB ^ P.b * jbr τ ^ P.b := by
      rw [Real.mul_rpow (by positivity) hjτ0.le, Real.mul_rpow (by norm_num) hMB0.le]
    rwa [h2] at h1
  have hratio : jbr t ^ P.b / jbr τ ^ P.b ≤ 3 ^ P.b * MB ^ P.b := by
    rw [div_le_iff₀ hjτb]
    exact hpow
  have hexp0 : (0 : ℝ) < Real.exp (-γ * MB ^ s) := Real.exp_pos _
  calc jbr t ^ P.b / jbr τ ^ P.b * Real.exp (-γ * MB ^ s)
      ≤ 3 ^ P.b * MB ^ P.b * Real.exp (-γ * MB ^ s) :=
        mul_le_mul_of_nonneg_right hratio hexp0.le
    _ = 3 ^ P.b * (MB ^ P.b * Real.exp (-γ * MB ^ s)) := by ring
    _ ≤ 3 ^ P.b * C₀ :=
        mul_le_mul_of_nonneg_left (hC₀ MB hMB1) (Real.rpow_nonneg (by norm_num) _)

/-! ## `lem:ptwiseTimeResponse` -/

/-- **The per-mode pointwise majorant.**  For `0 ≤ τ ≤ t`,

    Sch(t,τ,k,ℓ) ≤ C·⟨t⟩·(|k|/|ℓ|)·e^{-(cλ_∞/2)|k−ℓ|ˢ} ,

with `C` the constant of `exists_jbrRatio_mul_exp_le` at `γ = cλ_∞/2`.  The five kernel factors go
as: the time-weight ratio pairs with **half** the drift decay into `C`; the amplitude drops to
`|k|/|ℓ|` (`amp_le_ratio`); `t − τ ≤ ⟨t⟩`; the surviving half of the drift decay drops to the
lattice decay `e^{-(cλ_∞/2)|k−ℓ|ˢ}` (`latticeNorm_le_mixedBracket`, after `λ(τ) ≥ λ_∞`); and the
gain is `≤ 1` (`gain_le_one_fallback`). -/
theorem Sch_le_ptwise_majorant (P : LDParameters d) {s c : ℝ} (hc : 0 < c) (hs : 0 < s)
    {C : ℝ} (hC : ∀ (t τ : ℝ), 0 ≤ τ → τ ≤ t → ∀ k ℓ : Lat d,
      jbr t ^ P.b / jbr τ ^ P.b
          * Real.exp (-(c * P.lamInf / 2)
              * mixedBracket (k.val - ℓ.val) (modeVel t k - modeVel τ ℓ) ^ s)
        ≤ C)
    (t τ : ℝ) (hτ0 : 0 ≤ τ) (hτt : τ ≤ t) (k ℓ : Lat d) :
    Sch P s c t τ k ℓ
      ≤ C * jbr t * (rmag (kvec k) / rmag (kvec ℓ))
          * Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s) := by
  have hlamInf : 0 < P.lamInf := lt_trans P.hlam2 P.hlam2inf
  have hhalf0 : (0 : ℝ) < c * P.lamInf / 2 := by positivity
  have ht0 : (0 : ℝ) ≤ t := le_trans hτ0 hτt
  have htmτ : (0 : ℝ) ≤ t - τ := by linarith
  set MB : ℝ := mixedBracket (k.val - ℓ.val) (modeVel t k - modeVel τ ℓ) with hMB
  set MG : ℝ := mixedBracket k.val (modeVel t k) with hMG
  have hMB1 : (1 : ℝ) ≤ MB := one_le_mixedBracket _ _
  have hMBs : (0 : ℝ) ≤ MB ^ s := Real.rpow_nonneg (by linarith) s
  have hlat0 : (0 : ℝ) ≤ latMag (k.val - ℓ.val) := latMag_nonneg _
  have hratio0 : (0 : ℝ) ≤ rmag (kvec k) / rmag (kvec ℓ) :=
    div_nonneg (rmag_nonneg _) (rmag_nonneg _)
  have hsqt : jbr t ^ 2 = 1 + t ^ 2 := by rw [jbr_real]; exact Real.sq_sqrt (by positivity)
  have hjbrt : t ≤ jbr t := by nlinarith [jbr_pos t, hsqt, ht0]
  have hjbrt0 : (0 : ℝ) ≤ jbr t := (jbr_pos t).le
  have h1 : amp k ℓ ≤ rmag (kvec k) / rmag (kvec ℓ) := amp_le_ratio k ℓ
  have h1nn : (0 : ℝ) ≤ amp k ℓ := by
    unfold amp; exact div_nonneg (abs_nonneg _) (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have h2 : Real.exp (-(c * lam P τ) * MB ^ s) ≤ Real.exp (-(c * P.lamInf) * MB ^ s) :=
    exp_neg_lam_le_lamInf P hc hMBs τ
  have h3 : Real.exp ((lam P t - lam P τ) * MG ^ s) ≤ 1 :=
    gain_le_one_fallback P s t τ MG ht0 hτ0 hτt (le_trans zero_le_one (one_le_mixedBracket _ _))
  have hsplit : Real.exp (-(c * P.lamInf) * MB ^ s)
      = Real.exp (-(c * P.lamInf / 2) * MB ^ s) * Real.exp (-(c * P.lamInf / 2) * MB ^ s) := by
    rw [← Real.exp_add]; congr 1; ring
  have hlatle : Real.exp (-(c * P.lamInf / 2) * MB ^ s)
      ≤ Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s) := by
    refine Real.exp_le_exp.mpr ?_
    have hle : latMag (k.val - ℓ.val) ^ s ≤ MB ^ s :=
      Real.rpow_le_rpow hlat0 (latticeNorm_le_mixedBracket _ _) hs.le
    nlinarith [mul_nonneg hhalf0.le (sub_nonneg.mpr hle)]
  have hCbound := hC t τ hτ0 hτt k ℓ
  have hRatio0 : (0 : ℝ) ≤ jbr t ^ P.b / jbr τ ^ P.b :=
    div_nonneg (Real.rpow_nonneg (jbr_pos t).le _) (Real.rpow_nonneg (jbr_pos τ).le _)
  have hC0 : (0 : ℝ) ≤ C :=
    le_trans (mul_nonneg hRatio0 (Real.exp_pos _).le) hCbound
  have hE0 : (0 : ℝ) < Real.exp (-(c * P.lamInf / 2) * MB ^ s) := Real.exp_pos _
  have hEL0 : (0 : ℝ) < Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s) :=
    Real.exp_pos _
  -- the three surviving factors, together
  have hstep : (t - τ) * amp k ℓ * Real.exp (-(c * P.lamInf / 2) * MB ^ s)
      ≤ jbr t * (rmag (kvec k) / rmag (kvec ℓ))
          * Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s) := by
    have ha : (t - τ) * amp k ℓ ≤ jbr t * (rmag (kvec k) / rmag (kvec ℓ)) :=
      mul_le_mul (le_trans (by linarith : t - τ ≤ t) hjbrt) h1 h1nn hjbrt0
    exact mul_le_mul ha hlatle hE0.le (mul_nonneg hjbrt0 hratio0)
  unfold Sch
  rw [if_pos hτt]
  set R : ℝ := jbr t ^ P.b / jbr τ ^ P.b with hR
  have hR0 : (0 : ℝ) ≤ R := by
    rw [hR]
    exact div_nonneg (Real.rpow_nonneg (jbr_pos t).le _) (Real.rpow_nonneg (jbr_pos τ).le _)
  calc R * amp k ℓ * (t - τ) * Real.exp (-(c * lam P τ) * MB ^ s)
          * Real.exp ((lam P t - lam P τ) * MG ^ s)
      ≤ R * amp k ℓ * (t - τ) * Real.exp (-(c * lam P τ) * MB ^ s) * 1 :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = R * amp k ℓ * (t - τ) * Real.exp (-(c * lam P τ) * MB ^ s) := by ring
    _ ≤ R * amp k ℓ * (t - τ) * Real.exp (-(c * P.lamInf) * MB ^ s) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (R * Real.exp (-(c * P.lamInf / 2) * MB ^ s))
          * ((t - τ) * amp k ℓ * Real.exp (-(c * P.lamInf / 2) * MB ^ s)) := by
        rw [hsplit]; ring
    _ ≤ C * ((t - τ) * amp k ℓ * Real.exp (-(c * P.lamInf / 2) * MB ^ s)) :=
        mul_le_mul_of_nonneg_right hCbound (by positivity)
    _ ≤ C * (jbr t * (rmag (kvec k) / rmag (kvec ℓ))
          * Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s)) :=
        mul_le_mul_of_nonneg_left hstep hC0
    _ = C * jbr t * (rmag (kvec k) / rmag (kvec ℓ))
          * Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s) := by ring

/-- **The `k`-summation step**, shared by every kernel whose pointwise majorant has the shape
`D·(|k|/|ℓ|)·e^{-γ|k−ℓ|ˢ}`:

    ∑'_k f(k) ≤ D·(Sw_s(γ) + S_s(γ)) .

The amplitude's `1/|ℓ|` is what makes the bound `ℓ`-uniform: the shifted weighted tail
`weighted_latMag_shift_tsum_le` costs `Sw + |ℓ|·S`, and dividing by `|ℓ| ≥ 1`
(`one_le_rmag_kvec`) leaves `Sw/|ℓ| + S ≤ Sw + S`.  This is the `ℓ`-uniformity mechanism the M003
scope note describes, used pointwise in time rather than after a `t`-integration. -/
theorem tsum_ofReal_le_of_shift_majorant {γ s : ℝ} (hγ : 0 < γ) (hs : 0 < s) (hs1 : s ≤ 1)
    (ℓ : Lat d) {D : ℝ} (hD0 : 0 ≤ D) {f : Lat d → ℝ}
    (hf : ∀ k : Lat d, f k ≤ D * (rmag (kvec k) / rmag (kvec ℓ))
        * Real.exp (-γ * latMag (k.val - ℓ.val) ^ s)) :
    (∑' k : Lat d, ENNReal.ofReal (f k))
      ≤ ENNReal.ofReal (D * (latMagWeightedTail (d := d) γ s + echoLatConstD (d := d) γ s)) := by
  classical
  have hℓ1 : (1 : ℝ) ≤ rmag (kvec ℓ) := one_le_rmag_kvec ℓ
  have hℓ0 : (0 : ℝ) < rmag (kvec ℓ) := by linarith
  have hSw0 : (0 : ℝ) ≤ latMagWeightedTail (d := d) γ s := latMagWeightedTail_nonneg _ _
  have hS0 : (0 : ℝ) ≤ echoLatConstD (d := d) γ s := echoLatConstD_nonneg _ _
  set maj : Lat d → ℝ := fun k => D * (rmag (kvec k) / rmag (kvec ℓ))
      * Real.exp (-γ * latMag (k.val - ℓ.val) ^ s) with hmajdef
  have hmajnn : ∀ k : Lat d, 0 ≤ maj k := by
    intro k
    rw [hmajdef]
    exact mul_nonneg (mul_nonneg hD0 (div_nonneg (rmag_nonneg _) (rmag_nonneg _)))
      (Real.exp_pos _).le
  have hrw : maj = fun k : Lat d => (D / rmag (kvec ℓ))
      * (rmag (kvec k) * Real.exp (-γ * latMag (k.val - ℓ.val) ^ s)) := by
    funext k
    rw [hmajdef]
    field_simp
  have hshift := summable_weighted_latMag_shift (d := d) hγ hs hs1 ℓ
  have hsummable : Summable maj := by rw [hrw]; exact hshift.mul_left _
  have htail := weighted_latMag_shift_tsum_le (d := d) hγ hs hs1 ℓ
  have hcoef0 : (0 : ℝ) ≤ D / rmag (kvec ℓ) := div_nonneg hD0 hℓ0.le
  have hsum : (∑' k : Lat d, maj k)
      ≤ D * (latMagWeightedTail (d := d) γ s + echoLatConstD (d := d) γ s) := by
    rw [hrw, tsum_mul_left]
    refine le_trans (mul_le_mul_of_nonneg_left htail hcoef0) ?_
    have hlatℓ : latMag ℓ.val = rmag (kvec ℓ) := rfl
    rw [hlatℓ, div_mul_eq_mul_div, div_le_iff₀ hℓ0]
    nlinarith [mul_nonneg (mul_nonneg hD0 hSw0) (sub_nonneg.mpr hℓ1)]
  calc (∑' k : Lat d, ENNReal.ofReal (f k))
      ≤ ∑' k : Lat d, ENNReal.ofReal (maj k) :=
        ENNReal.tsum_le_tsum fun k => ENNReal.ofReal_le_ofReal (hf k)
    _ = ENNReal.ofReal (∑' k : Lat d, maj k) :=
        (ENNReal.ofReal_tsum_of_nonneg hmajnn hsummable).symm
    _ ≤ ENNReal.ofReal (D * (latMagWeightedTail (d := d) γ s
          + echoLatConstD (d := d) γ s)) := ENNReal.ofReal_le_ofReal hsum

/-- **`lem:ptwiseTimeResponse` for the reaction kernel.**  A single constant `C ≥ 0`, uniform in
everything, with

    ∑'_k Sch(t,τ,k,ℓ) ≤ C·⟨t⟩ ,   for every `0 ≤ τ`, every real `t` and every `ℓ ≠ 0`.

The `⟨t⟩` is BMM's own linear-in-`t` loss (`lem:Ptwise`: the pointwise time response "results in
the power of `⟨t⟩` loss"), and is exactly the kernel's `t − τ` factor; no other factor grows.  For
`t < τ` the kernel vanishes by causality and the bound is trivial.

Regime: `0 < c`, `0 < s ≤ 1`. -/
theorem exists_colBoundPt_Sch (P : LDParameters d) {s c : ℝ} (hc : 0 < c) (hs : 0 < s)
    (hs1 : s ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t τ : ℝ), 0 ≤ τ → ∀ ℓ : Lat d,
      SchurTest.colSumPt (Sch P s c) t τ ℓ ≤ ENNReal.ofReal (C * jbr t) := by
  classical
  have hlamInf : 0 < P.lamInf := lt_trans P.hlam2 P.hlam2inf
  have hβ : (0 : ℝ) < c * P.lamInf / 2 := by positivity
  obtain ⟨C₀, hC₀0, hC₀⟩ :=
    exists_jbrRatio_mul_exp_le P (γ := c * P.lamInf / 2) (s := s) hβ hs
  have hSw0 : (0 : ℝ) ≤ latMagWeightedTail (d := d) (c * P.lamInf / 2) s :=
    latMagWeightedTail_nonneg _ _
  have hS0 : (0 : ℝ) ≤ echoLatConstD (d := d) (c * P.lamInf / 2) s := echoLatConstD_nonneg _ _
  refine ⟨C₀ * (latMagWeightedTail (d := d) (c * P.lamInf / 2) s
      + echoLatConstD (d := d) (c * P.lamInf / 2) s),
    mul_nonneg hC₀0 (by linarith), ?_⟩
  intro t τ hτ0 ℓ
  by_cases htlt : t < τ
  · -- causality: every summand vanishes
    have hpt : ∀ k : Lat d, SchurTest.kernelE (Sch P s c) t τ k ℓ = 0 := fun k =>
      kernelE_Sch_eq_zero_of_lt P s c t τ k ℓ htlt
    have hz : SchurTest.colSumPt (Sch P s c) t τ ℓ = 0 := by
      simp only [SchurTest.colSumPt, hpt, tsum_zero]
    rw [hz]
    exact zero_le
  · have hτt : τ ≤ t := not_lt.mp htlt
    have hjt0 : (0 : ℝ) ≤ jbr t := (jbr_pos t).le
    have hD0 : (0 : ℝ) ≤ C₀ * jbr t := mul_nonneg hC₀0 hjt0
    have hle : ∀ k : Lat d, Sch P s c t τ k ℓ
        ≤ C₀ * jbr t * (rmag (kvec k) / rmag (kvec ℓ))
            * Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s) := fun k =>
      Sch_le_ptwise_majorant P hc hs hC₀ t τ hτ0 hτt k ℓ
    calc SchurTest.colSumPt (Sch P s c) t τ ℓ
        = ∑' k : Lat d, ENNReal.ofReal (Sch P s c t τ k ℓ) := rfl
      _ ≤ ENNReal.ofReal (C₀ * jbr t
            * (latMagWeightedTail (d := d) (c * P.lamInf / 2) s
              + echoLatConstD (d := d) (c * P.lamInf / 2) s)) :=
          tsum_ofReal_le_of_shift_majorant hβ hs hs1 ℓ hD0 hle
      _ = ENNReal.ofReal (C₀ * (latMagWeightedTail (d := d) (c * P.lamInf / 2) s
            + echoLatConstD (d := d) (c * P.lamInf / 2) s) * jbr t) := by
          congr 1
          ring

/-- **`lem:ptwiseTimeResponse` for the causally truncated kernel `SchC`**, in exactly the
`SchurTest.ColBoundPt` shape the fixed-time Schur test consumes.  `SchC` is `Sch` for `0 ≤ τ` and
`0` for `τ < 0` (`Echo.SchC`, whose reason for existing is the F1-DEFECT documented in
`Echo/SchurAssembly.lean`), so the two branches are `exists_colBoundPt_Sch` and a vanishing sum. -/
theorem exists_colBoundPt_SchC (P : LDParameters d) {s c : ℝ} (hc : 0 < c) (hs : 0 < s)
    (hs1 : s ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, SchurTest.ColBoundPt (SchC P s c) t (C * jbr t) := by
  obtain ⟨C, hC0, hC⟩ := exists_colBoundPt_Sch P hc hs hs1
  refine ⟨C, hC0, fun t τ ℓ => ?_⟩
  rcases le_or_gt 0 τ with hτ0 | hτ0
  · have heq : SchurTest.colSumPt (SchC P s c) t τ ℓ = SchurTest.colSumPt (Sch P s c) t τ ℓ := by
      rw [SchurTest.colSumPt, SchurTest.colSumPt]
      refine tsum_congr fun k => ?_
      change ENNReal.ofReal (SchC P s c t τ k ℓ) = ENNReal.ofReal (Sch P s c t τ k ℓ)
      rw [SchC_eq_of_nonneg P s c t hτ0 k ℓ]
    rw [heq]
    exact hC t τ hτ0 ℓ
  · have hpt : ∀ k : Lat d, SchurTest.kernelE (SchC P s c) t τ k ℓ = 0 := by
      intro k
      change ENNReal.ofReal (SchC P s c t τ k ℓ) = 0
      rw [SchC_eq_zero_of_neg P s c t hτ0 k ℓ, ENNReal.ofReal_zero]
    have hz : SchurTest.colSumPt (SchC P s c) t τ ℓ = 0 := by
      simp only [SchurTest.colSumPt, hpt, tsum_zero]
    rw [hz]
    exact zero_le

end LandauDamping.Echo
