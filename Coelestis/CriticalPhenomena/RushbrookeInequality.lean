import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Asymptotics.Theta

/-!
# CP-09 · Rushbrooke inequality `α + 2β + γ ≥ 2` (proof)

**Theory.** Near the critical temperature `T_c` of a magnet (or of a fluid, with `M` the density
difference and `H` the chemical-potential difference), the zero-field specific heat, the
spontaneous magnetization and the isothermal susceptibility follow power laws in the reduced
temperature `t = (T_c − T)/T_c → 0⁺` (approach from below):
`C_H ~ t^{−α}`, `M ~ t^β`, `χ_T ~ t^{−γ}`.
Thermodynamic stability (the Gibbs free energy `G(T, H)` is concave, so its Hessian is negative
semidefinite) together with the Maxwell relation `(∂S/∂H)_T = (∂M/∂T)_H` gives
`C_H ≥ T (∂M/∂T)_H² / χ_T` (equivalently `C_H − C_M = T (∂M/∂T)_H²/χ_T` with `C_M ≥ 0`).
Rushbrooke (1963) inserted the power laws, with `(∂M/∂T)_H ~ t^{β−1}`, and compared exponents as
`t → 0⁺`: `t^{−α} ≳ t^{2β−2+γ}` forces `α + 2β + γ ≥ 2`.

**Statements.**
* `stability_specificHeat_ge` (CP-09.1): at one state point, write the second derivatives of the
  Gibbs free energy per unit volume as `g_TT`, `g_TH`, `g_HH`, so that `C_H = −T g_TT`,
  `(∂M/∂T)_H = −g_TH` (by the Maxwell relation, `M = −∂G/∂H`) and `χ_T = −g_HH`. If the Hessian
  quadratic form is `≤ 0` (local thermodynamic stability), `T > 0` and `χ_T > 0`, then
  `C_H ≥ T (∂M/∂T)_H² / χ_T`.
* `rushbrooke_of_bound` (CP-09.2): functions `C`, `dMdT`, `χ` of the reduced temperature `t`
  (`T = T_c (1 − t)`), with `χ > 0` and `C ≥ T dMdT²/χ` for all small `t > 0`, and the power laws
  `C =Θ t^{−α}`, `dMdT =Θ t^{β−1}`, `χ =Θ t^{−γ}` as `t → 0⁺`. Then `α + 2β + γ ≥ 2`.
* `rushbrooke_inequality` (CP-09.3): the same conclusion with the bound replaced by the local
  stability hypothesis of CP-09.1 at every small `t > 0`, i.e. the full Rushbrooke chain.

**Setting and assumptions.** All quantities are real functions of `t` near `0⁺`, the filter being
`𝓝[>] 0`. A power law `f ~ t^a` is read as Mathlib's `f =Θ[𝓝[>] 0] (fun t ↦ t ^ a)` (real power):
`c₁ t^a ≤ |f t| ≤ c₂ t^a` for small `t > 0` with `0 < c₁ ≤ c₂`; logarithmic factors are not allowed.
As in Rushbrooke's paper and textbook derivations, the power law of the temperature derivative
`(∂M/∂T)_H ~ t^{β−1}` is an explicit hypothesis: it does not follow from `M ~ t^β` alone, so `M`
itself does not appear. `dMdT` may be the derivative with respect to `T` or to `t` (they differ by
the constant factor `−1/T_c`, which does not change the exponent). The Hessian coefficients
`g_TT`, `g_TH`, `g_HH` are given as numbers (or functions of `t`); that they are the second
partial derivatives of a concave `G`, and the Maxwell relation itself, are not formalized here
(see TH-02 and TH-06 for those thermodynamic facts).

**Not covered here.** The derivation of the Hessian condition from global concavity of `G`; the
approach from above `T_c` (where `M = 0`); the primed exponents `α'`, `γ'` versus `α`, `γ`
distinction beyond the fact that all exponents here describe `t → 0⁺` below `T_c`; logarithmic
singularities (e.g. the 2D Ising `α = 0` with `C ~ ln t`); the Griffiths and other exponent
inequalities; the scaling equality `α + 2β + γ = 2` (CP-10 derives it under Widom's hypothesis).

**Proof sketch.** CP-09.1: evaluate the quadratic form at `(u, v) = (g_HH, −g_TH)`, which gives
`g_HH (g_TT g_HH − g_TH²) ≤ 0`, hence `(−g_TT)(−g_HH) ≥ g_TH²`. CP-09.2: the `Θ` bounds give
constants with `C ≤ A t^{−α}`, `t^{β−1} ≤ B |dMdT|`, `χ ≤ G t^{−γ}`; for `0 < t < 1/2` this yields
`t^{α+2β+γ−2} ≤ 2 A B² G / T_c`. If `α + 2β + γ < 2`, the left side tends to `+∞` as `t → 0⁺`
(Mathlib `tendsto_rpow_neg_nhdsGT_zero`), a contradiction. CP-09.3 combines the two.

The statements are those of `CoelestisStatements/CriticalPhenomena/RushbrookeInequality.lean`,
checked by `lake comparator`. Catalogue id CP-09 (propositions CP-09.1 to CP-09.3).
-/

namespace Coelestis.CriticalPhenomena

open Filter Asymptotics Topology

/-- **Specific-heat bound from thermodynamic stability.** At a state point with temperature
`T > 0`, let `g_TT`, `g_TH`, `g_HH` be the second derivatives of the Gibbs free energy `G(T, H)`.
If the Hessian quadratic form is negative semidefinite (local stability), and the susceptibility
`χ_T = −g_HH` is positive, then the specific heat `C_H = −T g_TT` satisfies
`C_H ≥ T (∂M/∂T)_H² / χ_T`, where `(∂M/∂T)_H = −g_TH`. -/
theorem stability_specificHeat_ge {T gTT gTH gHH : ℝ} (hT : 0 < T)
    (hStab : ∀ u v : ℝ, gTT * u ^ 2 + 2 * gTH * u * v + gHH * v ^ 2 ≤ 0)
    (hChi : 0 < -gHH) :
    T * (-gTH) ^ 2 / (-gHH) ≤ -T * gTT := by
  have hq := hStab gHH (-gTH)
  have hHH : gHH < 0 := by linarith
  have hdet : gTH ^ 2 ≤ gTT * gHH := by
    have h1 : gHH * (gTT * gHH - gTH ^ 2) ≤ 0 := by nlinarith [hq]
    by_contra hcon
    rw [not_le] at hcon
    nlinarith
  rw [div_le_iff₀ hChi]
  nlinarith [hT, hdet]

/-- **Rushbrooke inequality from the specific-heat bound.** Let `t = (T_c − T)/T_c` with
`T_c > 0`. Suppose that for all small `t > 0` the susceptibility `χ(t)` is positive and the
specific heat obeys `C(t) ≥ T_c (1 − t) dMdT(t)² / χ(t)`, and that, as `t → 0⁺`,
`C ~ t^{−α}`, `dMdT ~ t^{β−1}` and `χ ~ t^{−γ}` (each as `=Θ`). Then `α + 2β + γ ≥ 2`. -/
theorem rushbrooke_of_bound {Tc α β γ : ℝ} {C dMdT χ : ℝ → ℝ} (hTc : 0 < Tc)
    (hChiPos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < χ t)
    (hBound : ∀ᶠ t in 𝓝[>] (0 : ℝ), Tc * (1 - t) * dMdT t ^ 2 / χ t ≤ C t)
    (hC : C =Θ[𝓝[>] (0 : ℝ)] fun t => t ^ (-α))
    (hM : dMdT =Θ[𝓝[>] (0 : ℝ)] fun t => t ^ (β - 1))
    (hχ : χ =Θ[𝓝[>] (0 : ℝ)] fun t => t ^ (-γ)) :
    2 ≤ α + 2 * β + γ := by
  obtain ⟨A, hA, hAev⟩ := isBigO_iff'.1 hC.1
  obtain ⟨B, hB, hBev⟩ := isBigO_iff'.1 hM.2
  obtain ⟨G, hG, hGev⟩ := isBigO_iff'.1 hχ.1
  set K : ℝ := 2 * A * B ^ 2 * G / Tc with hK
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
    Ioo_mem_nhdsGT (by norm_num)
  have hle : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ^ (α + 2 * β + γ - 2) ≤ K := by
    filter_upwards [hsmall, hChiPos, hBound, hAev, hBev, hGev] with t ht hχt hbt hAt hBt hGt
    obtain ⟨ht0, ht1⟩ := ht
    set p := t ^ (β - 1) with hp
    set q := t ^ (-γ) with hq
    set r := t ^ (-α) with hr
    have hp0 : 0 < p := Real.rpow_pos_of_pos ht0 _
    have hq0 : 0 < q := Real.rpow_pos_of_pos ht0 _
    have hr0 : 0 < r := Real.rpow_pos_of_pos ht0 _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hr0] at hAt
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hp0] at hBt
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hq0, abs_of_pos hχt] at hGt
    have hCle : C t ≤ A * r := le_trans (le_abs_self _) hAt
    have hd2 : p ^ 2 ≤ B ^ 2 * dMdT t ^ 2 := by
      have : p ^ 2 ≤ (B * |dMdT t|) ^ 2 := pow_le_pow_left₀ hp0.le hBt 2
      simpa [mul_pow, sq_abs] using this
    have hT : Tc / 2 ≤ Tc * (1 - t) := by nlinarith
    have h1 : Tc * (1 - t) * dMdT t ^ 2 ≤ A * r * χ t := by
      rw [div_le_iff₀ hχt] at hbt
      nlinarith
    have h2 : Tc * (1 - t) * dMdT t ^ 2 ≤ A * r * (G * q) :=
      h1.trans (mul_le_mul_of_nonneg_left hGt (by positivity))
    have h3 : Tc / 2 * p ^ 2 ≤ B ^ 2 * (A * r * (G * q)) := by
      have hd0 : 0 ≤ dMdT t ^ 2 := sq_nonneg _
      calc Tc / 2 * p ^ 2 ≤ Tc / 2 * (B ^ 2 * dMdT t ^ 2) :=
            mul_le_mul_of_nonneg_left hd2 (by positivity)
        _ = B ^ 2 * (Tc / 2 * dMdT t ^ 2) := by ring
        _ ≤ B ^ 2 * (Tc * (1 - t) * dMdT t ^ 2) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul_of_nonneg_right hT hd0
        _ ≤ B ^ 2 * (A * r * (G * q)) := mul_le_mul_of_nonneg_left h2 (by positivity)
    have hexp : t ^ (α + 2 * β + γ - 2) = p * p / (q * r) := by
      rw [show α + 2 * β + γ - 2 = (β - 1) + (β - 1) - ((-γ) + (-α)) by ring,
        Real.rpow_sub ht0, Real.rpow_add ht0, Real.rpow_add ht0]
    rw [hexp, div_le_iff₀ (by positivity), hK, div_mul_eq_mul_div, le_div_iff₀ hTc]
    nlinarith
  by_contra hcon
  rw [not_le] at hcon
  have htend := tendsto_rpow_neg_nhdsGT_zero (show α + 2 * β + γ - 2 < 0 by linarith)
  have hbig := htend.eventually (eventually_gt_atTop K)
  obtain ⟨t, ht1, ht2⟩ := (hle.and hbig).exists
  linarith

/-- **Rushbrooke inequality (1963).** Let `t = (T_c − T)/T_c` with `T_c > 0`, and let
`g_TT(t)`, `g_TH(t)`, `g_HH(t)` be the second derivatives of the Gibbs free energy at temperature
`T = T_c (1 − t)` and zero field. Suppose that for all small `t > 0` the Hessian quadratic form is
negative semidefinite (thermodynamic stability) and `χ_T = −g_HH > 0`, and that, as `t → 0⁺`, the
specific heat `C_H = −T g_TT ~ t^{−α}`, `(∂M/∂T)_H = −g_TH ~ t^{β−1}` and `χ_T ~ t^{−γ}`.
Then `α + 2β + γ ≥ 2`. -/
theorem rushbrooke_inequality {Tc α β γ : ℝ} {gTT gTH gHH : ℝ → ℝ} (hTc : 0 < Tc)
    (hStab : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ u v : ℝ,
      gTT t * u ^ 2 + 2 * gTH t * u * v + gHH t * v ^ 2 ≤ 0)
    (hChiPos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < -gHH t)
    (hC : (fun t => -(Tc * (1 - t)) * gTT t) =Θ[𝓝[>] (0 : ℝ)] fun t => t ^ (-α))
    (hM : (fun t => -gTH t) =Θ[𝓝[>] (0 : ℝ)] fun t => t ^ (β - 1))
    (hχ : (fun t => -gHH t) =Θ[𝓝[>] (0 : ℝ)] fun t => t ^ (-γ)) :
    2 ≤ α + 2 * β + γ := by
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo (0 : ℝ) 1 :=
    Ioo_mem_nhdsGT (by norm_num)
  refine rushbrooke_of_bound (C := fun t => -(Tc * (1 - t)) * gTT t) (dMdT := fun t => -gTH t)
    (χ := fun t => -gHH t) hTc hChiPos ?_ hC hM hχ
  filter_upwards [hsmall, hStab, hChiPos] with t ht hSt hχt
  have hT : 0 < Tc * (1 - t) := mul_pos hTc (by linarith [ht.2])
  exact stability_specificHeat_ge hT hSt hχt

/-- A `2 × 2` quadratic form with `a > 0` and `b² ≤ a c` is nonnegative, so its negative is a
stable (negative semidefinite) Gibbs Hessian. -/
lemma stable_of_det {a b c : ℝ} (ha : 0 < a) (hdet : b ^ 2 ≤ a * c) (u v : ℝ) :
    (-a) * u ^ 2 + 2 * (-b) * u * v + (-c) * v ^ 2 ≤ 0 := by
  have key : a * (a * u ^ 2 + 2 * b * u * v + c * v ^ 2) =
      (a * u + b * v) ^ 2 + (a * c - b ^ 2) * v ^ 2 := by ring
  have hnn : 0 ≤ a * (a * u ^ 2 + 2 * b * u * v + c * v ^ 2) := by
    rw [key]; exact add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (sq_nonneg _))
  have := (mul_nonneg_iff_of_pos_left ha).1 hnn
  linarith

end Coelestis.CriticalPhenomena
