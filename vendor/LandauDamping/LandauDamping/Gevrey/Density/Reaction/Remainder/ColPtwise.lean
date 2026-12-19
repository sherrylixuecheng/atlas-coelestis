import LandauDamping.Echo.ColumnPointwise
import LandauDamping.Gevrey.Density.Reaction.Majorant

/-!
# The remainder kernel's **pointwise-in-time** column mass

Companion of `Echo.exists_colBoundPt_SchC` for the second kernel of `lem:P12-majorant`, the
remainder kernel `Density.RemK`.  The landed `Density.exists_colBound_RemK` bounds the
**`t`-integrated** column mass; BMM's pointwise density estimate needs the mass of one time slice,

    ∑'_k RemK(t,τ,k,ℓ) ≤ C ,   for every `t`, every `τ` and every `ℓ ≠ 0`,

which is `SchurTest.ColBoundPt (RemK P s c θ) t C`.

## Why there is **no** `⟨t⟩` here

`RemK` differs from `Echo.Sch` in exactly the two places that matter: it carries `1/|ℓ|` in place of
the amplitude `amp k ℓ`, and it carries **no `t − τ` factor** at all.  Since the whole `⟨t⟩` of
`Echo.exists_colBoundPt_Sch` came from `t − τ ≤ ⟨t⟩`, the remainder's pointwise column mass is
bounded by an outright constant.  Everything else is identical: the time weight `⟨t⟩^b/⟨τ⟩^b` is
absorbed by half the drift decay (`Echo.exists_jbrRatio_mul_exp_le`), the remaining half sums over
`k` against `1/|ℓ| ≤ |k|/|ℓ|` (`Echo.tsum_ofReal_le_of_shift_majorant`), and the gain factor
`e^{-θ(λ(τ)−λ(t))⟨k,kt⟩ˢ}` is `≤ 1` because `λ` is antitone (`antitone_lam`) and `θ ≥ 0`.

## Interval and regime

Every `t` and `τ`: off the kernel's support `0 ≤ τ ≤ t` the kernel is `0` by construction, so no
gating hypothesis is needed at all.  Parameters: `0 < c`, `0 < s ≤ 1`, `0 ≤ θ`.  Constants depend
only on `(d, P, s, c)` — not on `θ`, `t`, `τ`, `k` or `ℓ`.

## Source

BMM, arXiv:1311.2870, `lem:ptwiseTimeResponse`; register entry
`_formalization/deferrals.yaml#MATH-R6R7-ptwise-column`.

## Main theorems

* `Density.RemK_le_ptwise_majorant` — the per-mode pointwise majorant.
* `Density.exists_colBoundPt_RemK` — the pointwise column bound, in `ColBoundPt` shape.
-/

open MeasureTheory
open CylinderFourier
open PeriodicBox
open scoped ENNReal

namespace LandauDamping.Density

variable {d : ℕ}

/-- **The remainder kernel's per-mode pointwise majorant.**  On the support `0 ≤ τ ≤ t`,

    RemK(t,τ,k,ℓ) ≤ C·(|k|/|ℓ|)·e^{-(cλ_∞/2)|k−ℓ|ˢ} ,

with `C` the constant of `Echo.exists_jbrRatio_mul_exp_le` at `γ = cλ_∞/2`.  The four kernel
factors go as: the time weight pairs with half the drift decay into `C`; `1/|ℓ| ≤ |k|/|ℓ|`
(`Echo.one_le_rmag_kvec`); the surviving half of the drift decay drops to the lattice decay; and
the gain is `≤ 1`.  **No `⟨t⟩`** — the kernel has no `t − τ` factor. -/
theorem RemK_le_ptwise_majorant (P : LDParameters d) {s c theta : ℝ} (hc : 0 < c) (hs : 0 < s)
    (htheta : 0 ≤ theta)
    {C : ℝ} (hC : ∀ (t tau : ℝ), 0 ≤ tau → tau ≤ t → ∀ k l : SchurTest.Lat d,
      jbr t ^ P.b / jbr tau ^ P.b
          * Real.exp (-(c * P.lamInf / 2)
              * mixedBracket (k.val - l.val) (Echo.modeVel t k - Echo.modeVel tau l) ^ s)
        ≤ C)
    (t tau : ℝ) (h0 : 0 ≤ tau) (hle : tau ≤ t) (k l : SchurTest.Lat d) :
    RemK P s c theta t tau k l
      ≤ C * (Echo.rmag (Echo.kvec k) / Echo.rmag (Echo.kvec l))
          * Real.exp (-(c * P.lamInf / 2) * Echo.latMag (k.val - l.val) ^ s) := by
  have hlamInf : 0 < P.lamInf := lt_trans P.hlam2 P.hlam2inf
  have hhalf0 : (0 : ℝ) < c * P.lamInf / 2 := by positivity
  set MB : ℝ := mixedBracket (k.val - l.val) (Echo.modeVel t k - Echo.modeVel tau l) with hMB
  set MG : ℝ := mixedBracket k.val (Echo.modeVel t k) with hMG
  have hMB1 : (1 : ℝ) ≤ MB := one_le_mixedBracket _ _
  have hMBs : (0 : ℝ) ≤ MB ^ s := Real.rpow_nonneg (by linarith) s
  have hMGs : (0 : ℝ) ≤ MG ^ s := Real.rpow_nonneg (le_trans zero_le_one
    (one_le_mixedBracket _ _)) s
  have hlat0 : (0 : ℝ) ≤ Echo.latMag (k.val - l.val) := Echo.latMag_nonneg _
  have hk1 : (1 : ℝ) ≤ Echo.rmag (Echo.kvec k) := Echo.one_le_rmag_kvec k
  have hl1 : (1 : ℝ) ≤ Echo.rmag (Echo.kvec l) := Echo.one_le_rmag_kvec l
  have hl0 : (0 : ℝ) < Echo.rmag (Echo.kvec l) := by linarith
  -- `1/|ℓ| ≤ |k|/|ℓ|`
  have hinv : (latticeNorm l.val)⁻¹ ≤ Echo.rmag (Echo.kvec k) / Echo.rmag (Echo.kvec l) := by
    have hnorm : latticeNorm l.val = Echo.rmag (Echo.kvec l) := rfl
    rw [hnorm, inv_eq_one_div, div_le_div_iff_of_pos_right hl0]
    exact hk1
  have hinv0 : (0 : ℝ) ≤ (latticeNorm l.val)⁻¹ := inv_nonneg.mpr (latticeNorm_nonneg _)
  -- the `λ`-floor and the gain
  have h2 : Real.exp (-(c * lam P tau) * MB ^ s) ≤ Real.exp (-(c * P.lamInf) * MB ^ s) :=
    Echo.exp_neg_lam_le_lamInf P hc hMBs tau
  have h3 : Real.exp (-(theta * (lam P tau - lam P t)) * MG ^ s) ≤ 1 := by
    refine Real.exp_le_one_iff.mpr ?_
    have hmono : lam P t ≤ lam P tau := antitone_lam P hle
    nlinarith [mul_nonneg (mul_nonneg htheta (sub_nonneg.mpr hmono)) hMGs]
  have hsplit : Real.exp (-(c * P.lamInf) * MB ^ s)
      = Real.exp (-(c * P.lamInf / 2) * MB ^ s) * Real.exp (-(c * P.lamInf / 2) * MB ^ s) := by
    rw [← Real.exp_add]; congr 1; ring
  have hlatle : Real.exp (-(c * P.lamInf / 2) * MB ^ s)
      ≤ Real.exp (-(c * P.lamInf / 2) * Echo.latMag (k.val - l.val) ^ s) := by
    refine Real.exp_le_exp.mpr ?_
    have hle' : Echo.latMag (k.val - l.val) ^ s ≤ MB ^ s :=
      Real.rpow_le_rpow hlat0 (latticeNorm_le_mixedBracket _ _) hs.le
    nlinarith [mul_nonneg hhalf0.le (sub_nonneg.mpr hle')]
  have hCbound := hC t tau h0 hle k l
  have hRatio0 : (0 : ℝ) ≤ jbr t ^ P.b / jbr tau ^ P.b :=
    div_nonneg (Real.rpow_nonneg (jbr_pos t).le _) (Real.rpow_nonneg (jbr_pos tau).le _)
  have hC0 : (0 : ℝ) ≤ C := le_trans (mul_nonneg hRatio0 (Real.exp_pos _).le) hCbound
  have hE0 : (0 : ℝ) < Real.exp (-(c * P.lamInf / 2) * MB ^ s) := Real.exp_pos _
  -- the two surviving factors, together
  have hstep : (latticeNorm l.val)⁻¹ * Real.exp (-(c * P.lamInf / 2) * MB ^ s)
      ≤ Echo.rmag (Echo.kvec k) / Echo.rmag (Echo.kvec l)
          * Real.exp (-(c * P.lamInf / 2) * Echo.latMag (k.val - l.val) ^ s) :=
    mul_le_mul hinv hlatle hE0.le (div_nonneg (Echo.rmag_nonneg _) (Echo.rmag_nonneg _))
  unfold RemK
  rw [if_pos ⟨h0, hle⟩]
  set R : ℝ := jbr t ^ P.b / jbr tau ^ P.b with hR
  calc R * (latticeNorm l.val)⁻¹ * Real.exp (-(c * lam P tau) * MB ^ s)
          * Real.exp (-(theta * (lam P tau - lam P t)) * MG ^ s)
      ≤ R * (latticeNorm l.val)⁻¹ * Real.exp (-(c * lam P tau) * MB ^ s) * 1 :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = R * (latticeNorm l.val)⁻¹ * Real.exp (-(c * lam P tau) * MB ^ s) := by ring
    _ ≤ R * (latticeNorm l.val)⁻¹ * Real.exp (-(c * P.lamInf) * MB ^ s) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (R * Real.exp (-(c * P.lamInf / 2) * MB ^ s))
          * ((latticeNorm l.val)⁻¹ * Real.exp (-(c * P.lamInf / 2) * MB ^ s)) := by
        rw [hsplit]; ring
    _ ≤ C * ((latticeNorm l.val)⁻¹ * Real.exp (-(c * P.lamInf / 2) * MB ^ s)) :=
        mul_le_mul_of_nonneg_right hCbound (by positivity)
    _ ≤ C * (Echo.rmag (Echo.kvec k) / Echo.rmag (Echo.kvec l)
          * Real.exp (-(c * P.lamInf / 2) * Echo.latMag (k.val - l.val) ^ s)) :=
        mul_le_mul_of_nonneg_left hstep hC0
    _ = C * (Echo.rmag (Echo.kvec k) / Echo.rmag (Echo.kvec l))
          * Real.exp (-(c * P.lamInf / 2) * Echo.latMag (k.val - l.val) ^ s) := by ring

/-- **The remainder kernel's pointwise column bound**, in `SchurTest.ColBoundPt` shape:

    ∑'_k RemK(t,τ,k,ℓ) ≤ C ,   uniformly in `t`, `τ` and `ℓ`.

Off the support (`τ < 0` or `t < τ`) the kernel vanishes and the sum is `0`; on the support this is
`RemK_le_ptwise_majorant` followed by `Echo.tsum_ofReal_le_of_shift_majorant`.  Unlike the reaction
kernel's, this bound carries **no** `⟨t⟩`. -/
theorem exists_colBoundPt_RemK (P : LDParameters d) {s c theta : ℝ} (hc : 0 < c) (hs : 0 < s)
    (hs1 : s ≤ 1) (htheta : 0 ≤ theta) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, SchurTest.ColBoundPt (RemK P s c theta) t C := by
  classical
  have hlamInf : 0 < P.lamInf := lt_trans P.hlam2 P.hlam2inf
  have hβ : (0 : ℝ) < c * P.lamInf / 2 := by positivity
  obtain ⟨C₀, hC₀0, hC₀⟩ :=
    Echo.exists_jbrRatio_mul_exp_le P (γ := c * P.lamInf / 2) (s := s) hβ hs
  have hSw0 : (0 : ℝ) ≤ Echo.latMagWeightedTail (d := d) (c * P.lamInf / 2) s :=
    Echo.latMagWeightedTail_nonneg _ _
  have hS0 : (0 : ℝ) ≤ Echo.echoLatConstD (d := d) (c * P.lamInf / 2) s :=
    Echo.echoLatConstD_nonneg _ _
  refine ⟨C₀ * (Echo.latMagWeightedTail (d := d) (c * P.lamInf / 2) s
      + Echo.echoLatConstD (d := d) (c * P.lamInf / 2) s),
    mul_nonneg hC₀0 (by linarith), ?_⟩
  intro t tau l
  by_cases hsupp : 0 ≤ tau ∧ tau ≤ t
  · have hle : ∀ k : SchurTest.Lat d, RemK P s c theta t tau k l
        ≤ C₀ * (Echo.rmag (Echo.kvec k) / Echo.rmag (Echo.kvec l))
            * Real.exp (-(c * P.lamInf / 2) * Echo.latMag (k.val - l.val) ^ s) := fun k =>
      RemK_le_ptwise_majorant P hc hs htheta hC₀ t tau hsupp.1 hsupp.2 k l
    calc SchurTest.colSumPt (RemK P s c theta) t tau l
        = ∑' k : SchurTest.Lat d, ENNReal.ofReal (RemK P s c theta t tau k l) := rfl
      _ ≤ ENNReal.ofReal (C₀ * (Echo.latMagWeightedTail (d := d) (c * P.lamInf / 2) s
            + Echo.echoLatConstD (d := d) (c * P.lamInf / 2) s)) :=
          Echo.tsum_ofReal_le_of_shift_majorant hβ hs hs1 l hC₀0 hle
  · -- off the support the kernel is identically `0`
    have hpt : ∀ k : SchurTest.Lat d, SchurTest.kernelE (RemK P s c theta) t tau k l = 0 := by
      intro k
      change ENNReal.ofReal (RemK P s c theta t tau k l) = 0
      rw [RemK, if_neg hsupp, ENNReal.ofReal_zero]
    have hz : SchurTest.colSumPt (RemK P s c theta) t tau l = 0 := by
      simp only [SchurTest.colSumPt, hpt, tsum_zero]
    rw [hz]
    exact zero_le

end LandauDamping.Density
