import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# OR-09 · Kinetic resolution: conversion, selectivity factor and enantiomeric excess (proof)

Proofs of the statements in `CoelestisStatements/Organic/KineticResolution.lean`, under the same
names. Catalogue id OR-09.

**Proof sketch.** First-order decay: `x(s) e^{k s}` has derivative `0`, so `x t = x 0 · e^{−k t}`.
With a racemic start `x_F 0 = x_S 0 = x₀`, one has `(1 − C)(1 − ee) = x_F/x₀ = e^{−k_F t}` and
`(1 − C)(1 + ee) = x_S/x₀ = e^{−k_S t}`, so the quotient of logarithms is `k_F t / (k_S t)`.
For the limit, `1 − C = (e^{−k_F t} + e^{−k_S t})/2 → 0` and
`ee = (1 − u)/(1 + u)` with `u = e^{−(k_F − k_S) t} → 0`; since `C` is strictly increasing in
`t`, `C t > C T` forces `t > T`, which turns the time limit into the statement about conversion.
For the product, each product amount plus its substrate is constant, so `p = x₀ − x`, and the
identity is algebra.
-/

namespace Coelestis.Organic

open Filter Topology

/-- Conversion of a racemic substrate of initial total amount `2 x₀`, when `a` and `b` remain of
the two enantiomers: `C = 1 − (a + b)/(2 x₀)`. -/
noncomputable def conversion (x0 a b : ℝ) : ℝ := 1 - (a + b) / (2 * x0)

/-- Enantiomeric excess `(major − minor)/(major + minor)` of a mixture of two enantiomers. -/
noncomputable def enantiomericExcess (major minor : ℝ) : ℝ := (major - minor) / (major + minor)

/-- **Integrated first-order rate law.** If `x' = −k x` at every time, then
`x t = x 0 · e^{−k t}`. -/
theorem firstOrder_solution {x : ℝ → ℝ} {k : ℝ} (hx : ∀ t, HasDerivAt x (-(k * x t)) t) (t : ℝ) :
    x t = x 0 * Real.exp (-(k * t)) := by
  have hD : ∀ s, HasDerivAt (fun s => x s * Real.exp (k * s)) 0 s := by
    intro s
    have he : HasDerivAt (fun s => Real.exp (k * s)) (Real.exp (k * s) * k) s := by
      simpa using ((hasDerivAt_id s).const_mul k).exp
    convert (hx s).mul he using 1
    ring
  have hconst := is_const_of_deriv_eq_zero (fun s => (hD s).differentiableAt)
    (fun s => (hD s).deriv) t 0
  simp only [mul_zero, Real.exp_zero, mul_one] at hconst
  rw [← hconst, mul_assoc, ← Real.exp_add]
  simp

/-- **Kagan–Fiaud equation.** A racemic substrate (`x_F 0 = x_S 0 > 0`) whose fast- and
slow-reacting enantiomers are consumed by independent irreversible first-order reactions with
rate constants `0 < k_S < k_F` (no racemization). At every time `t > 0`, with conversion `C`
and enantiomeric excess `ee` of the recovered substrate (enriched in the slow enantiomer),
`s = k_F / k_S = ln[(1 − C)(1 − ee)] / ln[(1 − C)(1 + ee)]`. -/
theorem kineticResolution_selectivity {xF xS : ℝ → ℝ} {kF kS : ℝ} (hkS : 0 < kS)
    (hsel : kS < kF)
    (hF : ∀ t, HasDerivAt xF (-(kF * xF t)) t) (hS : ∀ t, HasDerivAt xS (-(kS * xS t)) t)
    (hRac : xF 0 = xS 0) (hpos : 0 < xF 0) {t : ℝ} (ht : 0 < t) :
    kF / kS =
      Real.log ((1 - conversion (xF 0) (xF t) (xS t)) *
          (1 - enantiomericExcess (xS t) (xF t))) /
        Real.log ((1 - conversion (xF 0) (xF t) (xS t)) *
          (1 + enantiomericExcess (xS t) (xF t))) := by
  have _hkF : 0 < kF := hkS.trans hsel
  have eF := firstOrder_solution hF t
  have eS := firstOrder_solution hS t
  set x0 := xF 0 with hx0
  have hFpos : 0 < xF t := by rw [eF]; positivity
  have hSpos : 0 < xS t := by rw [eS, ← hRac]; positivity
  have h1 : (1 - conversion x0 (xF t) (xS t)) * (1 - enantiomericExcess (xS t) (xF t)) =
      Real.exp (-(kF * t)) := by
    unfold conversion enantiomericExcess
    have : xS t + xF t ≠ 0 := by positivity
    rw [eF] at this ⊢
    field_simp
    ring
  have h2 : (1 - conversion x0 (xF t) (xS t)) * (1 + enantiomericExcess (xS t) (xF t)) =
      Real.exp (-(kS * t)) := by
    unfold conversion enantiomericExcess
    have : xS t + xF t ≠ 0 := by positivity
    rw [eS, ← hRac] at this ⊢
    field_simp
    ring
  rw [h1, h2, Real.log_exp, Real.log_exp]
  have : kS * t ≠ 0 := by positivity
  field_simp

/-- **High enantiopurity at high conversion.** Under the same model with selectivity
`s = k_F / k_S > 1` (`0 < k_S < k_F`), the conversion tends to `1` as `t → ∞`, and the
enantiomeric excess of the recovered substrate tends to `1` as the conversion tends to `1`:
for every `ε > 0` there is `δ > 0` such that conversion above `1 − δ` gives `ee > 1 − ε`. -/
theorem kineticResolution_ee_tendsto_one {xF xS : ℝ → ℝ} {kF kS : ℝ} (hkS : 0 < kS)
    (hsel : kS < kF)
    (hF : ∀ t, HasDerivAt xF (-(kF * xF t)) t) (hS : ∀ t, HasDerivAt xS (-(kS * xS t)) t)
    (hRac : xF 0 = xS 0) (hpos : 0 < xF 0) :
    Tendsto (fun t => conversion (xF 0) (xF t) (xS t)) atTop (𝓝 1) ∧
      ∀ ε > 0, ∃ δ > 0, ∀ t, 1 - δ < conversion (xF 0) (xF t) (xS t) →
        1 - ε < enantiomericExcess (xS t) (xF t) := by
  have hkF : 0 < kF := hkS.trans hsel
  have hC : ∀ t, conversion (xF 0) (xF t) (xS t) =
      1 - (Real.exp (-(kF * t)) + Real.exp (-(kS * t))) / 2 := by
    intro t
    unfold conversion
    rw [firstOrder_solution hF t, firstOrder_solution hS t, ← hRac]
    field_simp
  have hee : ∀ t, enantiomericExcess (xS t) (xF t) =
      (1 - Real.exp (-((kF - kS) * t))) / (1 + Real.exp (-((kF - kS) * t))) := by
    intro t
    unfold enantiomericExcess
    rw [firstOrder_solution hF t, firstOrder_solution hS t, ← hRac]
    have e : Real.exp (-(kF * t)) = Real.exp (-(kS * t)) * Real.exp (-((kF - kS) * t)) := by
      rw [← Real.exp_add]; ring_nf
    rw [e]
    have : 0 < 1 + Real.exp (-((kF - kS) * t)) := by positivity
    have : 0 < xF 0 := hpos
    field_simp
  have hexp : ∀ {k : ℝ}, 0 < k → Tendsto (fun t => Real.exp (-(k * t))) atTop (𝓝 0) := by
    intro k hk
    have : Tendsto (fun t => -(k * t)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hk)
    exact Real.tendsto_exp_atBot.comp this
  constructor
  · simp_rw [hC]
    have := ((hexp hkF).add (hexp hkS)).div_const 2
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub this
  · intro ε hε
    -- the ee tends to 1 in time
    have hu := hexp (sub_pos.mpr hsel)
    have hlim : Tendsto (fun t => enantiomericExcess (xS t) (xF t)) atTop (𝓝 1) := by
      simp_rw [hee]
      have := ((tendsto_const_nhds (x := (1 : ℝ))).sub hu).div
        ((tendsto_const_nhds (x := (1 : ℝ))).add hu) (by norm_num)
      rw [show ((1 : ℝ) - 0) / (1 + 0) = 1 by norm_num] at this
      exact this
    obtain ⟨T, hT⟩ := eventually_atTop.mp
      (hlim.eventually (Ioi_mem_nhds (show 1 - ε < 1 by linarith)))
    refine ⟨1 - conversion (xF 0) (xF T) (xS T), ?_, ?_⟩
    · rw [hC]; simp only [sub_sub_cancel]; positivity
    · intro t ht
      apply hT
      by_contra hlt
      push Not at hlt
      have hle : conversion (xF 0) (xF t) (xS t) ≤ conversion (xF 0) (xF T) (xS T) := by
        rw [hC, hC]
        have a : Real.exp (-(kF * T)) ≤ Real.exp (-(kF * t)) :=
          Real.exp_le_exp.mpr (by nlinarith)
        have b : Real.exp (-(kS * T)) ≤ Real.exp (-(kS * t)) :=
          Real.exp_le_exp.mpr (by nlinarith)
        linarith
      linarith

/-- **Enantiomeric excess of the product.** Under the same model, let `p_F` and `p_S` be the
products formed from zero by the two enantiomers, at rates `k_F x_F` and `k_S x_S`. At every time
`t > 0`, the product's enantiomeric excess (enriched in the product of the fast enantiomer) is
`ee_P = ee_S (1 − C) / C`, where `ee_S` is that of the recovered substrate. -/
theorem kineticResolution_product_ee {xF xS pF pS : ℝ → ℝ} {kF kS : ℝ} (hkS : 0 < kS)
    (hsel : kS < kF)
    (hF : ∀ t, HasDerivAt xF (-(kF * xF t)) t) (hS : ∀ t, HasDerivAt xS (-(kS * xS t)) t)
    (hpF : ∀ t, HasDerivAt pF (kF * xF t) t) (hpS : ∀ t, HasDerivAt pS (kS * xS t) t)
    (hpF0 : pF 0 = 0) (hpS0 : pS 0 = 0)
    (hRac : xF 0 = xS 0) (hpos : 0 < xF 0) {t : ℝ} (ht : 0 < t) :
    enantiomericExcess (pF t) (pS t) =
      enantiomericExcess (xS t) (xF t) * (1 - conversion (xF 0) (xF t) (xS t)) /
        conversion (xF 0) (xF t) (xS t) := by
  have hkF : 0 < kF := hkS.trans hsel
  -- mass balance: product plus substrate is constant
  have mass : ∀ {x p : ℝ → ℝ} {k : ℝ}, (∀ t, HasDerivAt x (-(k * x t)) t) →
      (∀ t, HasDerivAt p (k * x t) t) → p 0 = 0 → p t = x 0 - x t := by
    intro x p k hx hp hp0
    have hD : ∀ s, HasDerivAt (fun s => p s + x s) 0 s := by
      intro s; convert (hp s).add (hx s) using 1; ring
    have hconst := is_const_of_deriv_eq_zero (fun s => (hD s).differentiableAt)
      (fun s => (hD s).deriv) t 0
    simp only [hp0, zero_add] at hconst
    linarith
  rw [mass hF hpF hpF0, mass hS hpS hpS0, ← hRac]
  have eF := firstOrder_solution hF t
  have eS := firstOrder_solution hS t
  rw [← hRac] at eS
  generalize xF 0 = x0 at *
  have hFpos : 0 < xF t := by rw [eF]; positivity
  have hSpos : 0 < xS t := by rw [eS]; positivity
  have hFlt : xF t < x0 := by
    rw [eF]
    have : Real.exp (-(kF * t)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    nlinarith
  have hSlt : xS t < x0 := by
    rw [eS]
    have : Real.exp (-(kS * t)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    nlinarith
  unfold enantiomericExcess conversion
  have h1 : x0 - xF t + (x0 - xS t) ≠ 0 := by linarith
  have h2 : xS t + xF t ≠ 0 := by linarith
  have hx0' : x0 ≠ 0 := hpos.ne'
  have h4 : 2 * x0 - xF t - xS t ≠ 0 := by linarith
  have hc : (1 : ℝ) - (xF t + xS t) / (2 * x0) = (2 * x0 - xF t - xS t) / (2 * x0) := by
    field_simp; ring
  have hL : (x0 - xF t - (x0 - xS t)) / (x0 - xF t + (x0 - xS t)) =
      (xS t - xF t) / (2 * x0 - xF t - xS t) := by
    congr 1 <;> ring
  have h5 : 1 - (2 * x0 - xF t - xS t) / (2 * x0) = (xF t + xS t) / (2 * x0) := by
    field_simp; ring
  rw [hc, hL, h5, mul_div_assoc, div_div_div_cancel_right₀ (by positivity : (2 : ℝ) * x0 ≠ 0)]
  field_simp
  ring

end Coelestis.Organic
