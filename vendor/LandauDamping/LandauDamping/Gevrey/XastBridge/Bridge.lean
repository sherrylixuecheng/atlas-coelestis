import LandauDamping.Gevrey.BootstrapQuantities
import LandauDamping.Volterra.Resolvent.Scalars
import AnalysisBase.Analysis.PolyExpSharp

/-!
# `lem:P14-bridge` — `𝖡(t,k,η)·μ(k,η)⁻¹ ≤ Ξ_br`, with the source's own constant

The bootstrap weight `𝖡(t,k,η) = ⟨k,η⟩^{σ+1} e^{λ(t)⟨k,η⟩^{s}}` grows polynomially and
sub-Gevrey; the `X_*` weight `μ(k,η) = e^{r_*⟨k,η⟩^{s_*}}` is Gevrey at the *strictly larger*
exponent `s_* > s`. So the quotient `𝖡·μ⁻¹` is bounded, **uniformly in `t ≥ 0`, `k` and `η`**,
and this module proves it with the closed-form constant the source displays.

## The constant is the tex's, factor for factor

`lem:P14-bridge` displays

`Ξ_br = e^{D_0} · (p₀/c)^{p₀} · e^{-p₀}`,  `p₀ = (σ+1)/s_*`, `c = r_*/2`,

with `D_0 = Λ₀(1 − s/s_*)ε^{−s/s_*}` and `ε = (r_* s_*/(2Λ₀ s))^{s_*/(s_*−s)}`. That `D_0` is
**exactly** the landed `GevreyScalarInequalities.supGevrey (lam P 0) (r_*/2) (s/s_*)` — the
supremum of `c x^θ − μ x`, which is what the tex's Step-1 Young split computes. So
`bridgeConst` below is the displayed closed form with no slack:

* `Real.exp (supGevrey (lam P 0) (rstar/2) (P.s/sstar))` is `e^{D_0}` (Steps 1–2);
* `((σ+1)/s_* / (r_*/2)) ^ ((σ+1)/s_*) * Real.exp (−(σ+1)/s_*)` is `(p₀/c)^{p₀}e^{−p₀}`,
  the exact maximum of `u ↦ u^{p₀}e^{−cu}` (Step 3).

Step 3 is `Analysis.rpow_mul_exp_neg_le`, whose right-hand side is the **attained** maximum.
The crude sibling `polyExpSupConst` would have cost a `max(1,·)·e^{r_*/2}` factor and made this
a `weaker:` alignment row; gate **G-C** of the P14 blueprint ruled for the sharp route precisely
so that both this module's rows can be `proved`.

## The substitution that makes it one variable

Everything is a function of `X := ⟨k,η⟩^{s_*} ≥ 0` alone:

`⟨k,η⟩^{s} = X^{s/s_*}`,  `⟨k,η⟩^{σ+1} = X^{(σ+1)/s_*}`,

both by `Real.rpow_mul` and `s_* ≠ 0`. After that the exponent leg is
`rpow_mul_le_add_supGevrey` at `(c, μ, s) := (λ(0), r_*/2, s/s_*)` and the polynomial leg is
`Analysis.rpow_mul_exp_neg_le` at `(p, c, u) := ((σ+1)/s_*, r_*/2, X)`.

## `r_*`, `s_*` are free here

Per gate **G-D** the scalar layer keeps `(rstar sstar : ℝ)` free, under `0 < r_*`,
`s < s_*` and `s_* ≤ 1`; the call sites pin `rstar := P.lam1`, `sstar := P.sstar`. Nothing in
the proof compares `r_*` to `λ₁` or `λ_∞` — `rem:P14-no-relation-needed` says so explicitly, and
this formalization confirms it.
-/

open CylinderFourier MultiIndex PeriodicBox

namespace LandauDamping

variable {d : ℕ}

/-! ## The bridge constant `Ξ_br` -/

/-- **`Ξ_br` of `lem:P14-bridge`**, in the source's displayed closed form.

`Ξ_br = e^{D_0} · (p₀/c)^{p₀} · e^{−p₀}` with `p₀ = (σ+1)/s_*` and `c = r_*/2`, where the
source's `D_0 = Λ₀(1 − s/s_*)ε^{−s/s_*}` is the landed
`GevreyScalarInequalities.supGevrey (lam P 0) (r_*/2) (P.s/s_*)`.

The middle power is `Real.rpow`: `p₀` is a real exponent, not a natural one. -/
noncomputable def bridgeConst (P : LDParameters d) (rstar sstar : ℝ) : ℝ :=
  Real.exp (GevreyScalarInequalities.supGevrey (lam P 0) (rstar / 2) (P.s / sstar))
    * ((P.sigma + 1) / sstar / (rstar / 2)) ^ ((P.sigma + 1) / sstar)
    * Real.exp (-((P.sigma + 1) / sstar))

theorem bridgeConst_def (P : LDParameters d) (rstar sstar : ℝ) :
    bridgeConst P rstar sstar
      = Real.exp (GevreyScalarInequalities.supGevrey (lam P 0) (rstar / 2) (P.s / sstar))
          * ((P.sigma + 1) / sstar / (rstar / 2)) ^ ((P.sigma + 1) / sstar)
          * Real.exp (-((P.sigma + 1) / sstar)) := rfl

/-- **`Ξ_br > 0`.**

`hs : 0 < sstar` is an **added hypothesis** relative to the blueprint's item 22, and it is not
cosmetic: `Real.rpow` at a negative base is `|x|^y cos(πy)`, which changes sign, so without
`0 < s_*` the middle factor is not positive (nor even nonzero). Every call site has it, from
`0 < P.s < s_*`. -/
theorem bridgeConst_pos (P : LDParameters d) (rstar sstar : ℝ) (hr : 0 < rstar)
    (hs : 0 < sstar) : 0 < bridgeConst P rstar sstar := by
  have hsig : (0 : ℝ) ≤ P.sigma := sigma_nonneg P
  have hbase : (0 : ℝ) < (P.sigma + 1) / sstar / (rstar / 2) :=
    div_pos (div_pos (by linarith) hs) (by linarith)
  have hpow : (0 : ℝ) < ((P.sigma + 1) / sstar / (rstar / 2)) ^ ((P.sigma + 1) / sstar) :=
    Real.rpow_pos_of_pos hbase _
  rw [bridgeConst_def]
  exact mul_pos (mul_pos (Real.exp_pos _) hpow) (Real.exp_pos _)

/-! ## `lem:P14-bridge` -/

/-- **`lem:P14-bridge`.** `𝖡(t,k,η)·μ(k,η)⁻¹ ≤ Ξ_br`, uniformly in `t ≥ 0`, `k` and `η`.

Here `𝖡(t,·) = sobolevGevreyWeight (σ+1) (λ t) s` is the bootstrap weight of `gevreyNormB`
and `μ = sobolevGevreyWeight 0 r_* s_*` is the `X_*` Gevrey weight (no Sobolev correction). -/
theorem symbolB_mul_muInv_le (P : LDParameters d) {rstar sstar : ℝ} (hr : 0 < rstar)
    (hss : P.s < sstar) (hss1 : sstar ≤ 1) {t : ℝ} (ht : 0 ≤ t) (k : LatticeVec d)
    (η : EuclideanSpace ℝ (Fin d)) :
    sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k η
        * (sobolevGevreyWeight 0 rstar sstar k η)⁻¹
      ≤ bridgeConst P rstar sstar := by
  -- parameters
  have hs0 : (0 : ℝ) < P.s := s_pos P
  have hsst : (0 : ℝ) < sstar := hs0.trans hss
  have hsig : (0 : ℝ) ≤ P.sigma := sigma_nonneg P
  have hR0 : (0 : ℝ) < mixedBracket k η := mixedBracket_pos k η
  have hX0 : (0 : ℝ) ≤ mixedBracket k η ^ sstar := Real.rpow_nonneg hR0.le sstar
  have hXt0 : (0 : ℝ) ≤ (mixedBracket k η ^ sstar) ^ (P.s / sstar) := Real.rpow_nonneg hX0 _
  have hXp0 : (0 : ℝ) ≤ (mixedBracket k η ^ sstar) ^ ((P.sigma + 1) / sstar) :=
    Real.rpow_nonneg hX0 _
  -- both frequency powers, in the single variable `X = ⟨k,η⟩^{s_*}`
  have hRs : mixedBracket k η ^ P.s = (mixedBracket k η ^ sstar) ^ (P.s / sstar) := by
    rw [← Real.rpow_mul hR0.le]
    congr 1
    field_simp
  have hRsig : mixedBracket k η ^ (P.sigma + 1)
      = (mixedBracket k η ^ sstar) ^ ((P.sigma + 1) / sstar) := by
    rw [← Real.rpow_mul hR0.le]
    congr 1
    field_simp
  -- the quotient, rewritten in `X`
  have h1 : sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k η
      = (mixedBracket k η ^ sstar) ^ ((P.sigma + 1) / sstar)
          * Real.exp (lam P t * (mixedBracket k η ^ sstar) ^ (P.s / sstar)) := by
    rw [sobolevGevreyWeight, hRs, hRsig]
  have h2 : (sobolevGevreyWeight 0 rstar sstar k η)⁻¹
      = Real.exp (-(rstar * mixedBracket k η ^ sstar)) := by
    rw [sobolevGevreyWeight, Real.rpow_zero, one_mul, Real.exp_neg]
  have hprod : sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k η
        * (sobolevGevreyWeight 0 rstar sstar k η)⁻¹
      = (mixedBracket k η ^ sstar) ^ ((P.sigma + 1) / sstar)
          * Real.exp (lam P t * (mixedBracket k η ^ sstar) ^ (P.s / sstar)
              - rstar * mixedBracket k η ^ sstar) := by
    rw [h1, h2, mul_assoc, ← Real.exp_add, sub_eq_add_neg]
  -- the exponent leg: `λ(t) ≤ λ(0)` and then the Young split of Steps 1–2
  have hlamt : lam P t ≤ lam P 0 :=
    antitoneOn_lam P Set.self_mem_Ici (Set.mem_Ici.mpr ht) ht
  have hsup := GevreyScalarInequalities.rpow_mul_le_add_supGevrey
    (c := lam P 0) (mu := rstar / 2) (s := P.s / sstar) (x := mixedBracket k η ^ sstar)
    (lam_pos P 0).le (by linarith) (div_pos hs0 hsst) ((div_lt_one hsst).mpr hss) hX0
  have hexp : Real.exp (lam P t * (mixedBracket k η ^ sstar) ^ (P.s / sstar)
        - rstar * mixedBracket k η ^ sstar)
      ≤ Real.exp (GevreyScalarInequalities.supGevrey (lam P 0) (rstar / 2) (P.s / sstar))
          * Real.exp (-(rstar / 2 * mixedBracket k η ^ sstar)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hmono : lam P t * (mixedBracket k η ^ sstar) ^ (P.s / sstar)
        ≤ lam P 0 * (mixedBracket k η ^ sstar) ^ (P.s / sstar) :=
      mul_le_mul_of_nonneg_right hlamt hXt0
    linarith
  -- the polynomial leg: the sharp `sup_{u ≥ 0} u^{p₀}e^{-cu}` of Step 3
  have hpoly := Analysis.rpow_mul_exp_neg_le (p := (P.sigma + 1) / sstar) (c := rstar / 2)
    (u := mixedBracket k η ^ sstar) (div_nonneg (by linarith) hsst.le) (by linarith) hX0
  rw [hprod, bridgeConst_def]
  calc (mixedBracket k η ^ sstar) ^ ((P.sigma + 1) / sstar)
        * Real.exp (lam P t * (mixedBracket k η ^ sstar) ^ (P.s / sstar)
            - rstar * mixedBracket k η ^ sstar)
      ≤ (mixedBracket k η ^ sstar) ^ ((P.sigma + 1) / sstar)
          * (Real.exp (GevreyScalarInequalities.supGevrey (lam P 0) (rstar / 2) (P.s / sstar))
              * Real.exp (-(rstar / 2 * mixedBracket k η ^ sstar))) :=
        mul_le_mul_of_nonneg_left hexp hXp0
    _ = Real.exp (GevreyScalarInequalities.supGevrey (lam P 0) (rstar / 2) (P.s / sstar))
          * ((mixedBracket k η ^ sstar) ^ ((P.sigma + 1) / sstar)
              * Real.exp (-(rstar / 2 * mixedBracket k η ^ sstar))) := by ring
    _ ≤ Real.exp (GevreyScalarInequalities.supGevrey (lam P 0) (rstar / 2) (P.s / sstar))
          * (((P.sigma + 1) / sstar / (rstar / 2)) ^ ((P.sigma + 1) / sstar)
              * Real.exp (-((P.sigma + 1) / sstar))) :=
        mul_le_mul_of_nonneg_left hpoly (Real.exp_pos _).le
    _ = Real.exp (GevreyScalarInequalities.supGevrey (lam P 0) (rstar / 2) (P.s / sstar))
          * ((P.sigma + 1) / sstar / (rstar / 2)) ^ ((P.sigma + 1) / sstar)
          * Real.exp (-((P.sigma + 1) / sstar)) := by ring

end LandauDamping
