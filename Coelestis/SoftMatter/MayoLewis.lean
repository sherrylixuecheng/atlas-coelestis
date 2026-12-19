import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# PS-18 · Mayo–Lewis copolymer composition equation (terminal model) (proof)

Proofs of the statements in `CoelestisStatements/SoftMatter/MayoLewis.lean`, under the same names;
see that file for the theory, the setting and what is not covered.

Proof sketch:
1. Write `r₁ = k₁₁/k₁₂`, `r₂ = k₂₂/k₂₁`, so `k₁₁ = k₁₂ r₁`, `k₂₂ = k₂₁ r₂`. Cross-multiplying the
   composition equation, the difference of the two sides is
   `[M₁][M₂](1 − r₁r₂)(k₂₁R₂[M₁] − k₁₂R₁[M₂])`, which vanishes at the steady state
   (`mayoLewis_cross`, one `linear_combination`).
2. `F₁` is homogeneous of degree 0 in `(f₁, f₂)`, so it may be evaluated at `([M₁], [M₂])`; the
   cross-multiplied mole-fraction identity is step 1 plus terms that cancel.
3. With `f₂ = 1 − f₁`, `N − f₁ D = f₁ (1 − f₁) ((1 − r₂) − f₁(2 − r₁ − r₂))` for the numerator `N`
   and denominator `D > 0` of `F₁`; since `f₁(1 − f₁) ≠ 0` this gives the azeotrope condition.
4. When both ratios are on the same side of 1, numerator `1 − r₂` and denominator
   `(1 − r₁) + (1 − r₂)` have the same sign and `|1 − r₂| < |2 − r₁ − r₂|`.
5. Ideal case: the cross-multiplied difference is `[M₁][M₂]²(1 − r₁r₂) = 0`.

Catalogue id PS-18 (propositions PS-18.1–PS-18.6).
-/

namespace Coelestis.SoftMatter

/-- Terminal model: rate of consumption of monomer 1, `−d[M₁]/dt = k₁₁ R₁ [M₁] + k₂₁ R₂ [M₁]`. -/
noncomputable def monomer1ConsumptionRate (k11 k21 R1 R2 M1 : ℝ) : ℝ :=
  k11 * R1 * M1 + k21 * R2 * M1

/-- Terminal model: rate of consumption of monomer 2, `−d[M₂]/dt = k₁₂ R₁ [M₂] + k₂₂ R₂ [M₂]`. -/
noncomputable def monomer2ConsumptionRate (k12 k22 R1 R2 M2 : ℝ) : ℝ :=
  k12 * R1 * M2 + k22 * R2 * M2

/-- The Mayo–Lewis right-hand side `[M₁] (r₁[M₁] + [M₂]) / ([M₂] ([M₁] + r₂[M₂]))`. -/
noncomputable def mayoLewisRatio (r1 r2 M1 M2 : ℝ) : ℝ :=
  M1 * (r1 * M1 + M2) / (M2 * (M1 + r2 * M2))

/-- Instantaneous copolymer mole fraction of monomer 1,
`F₁ = (r₁ f₁² + f₁ f₂) / (r₁ f₁² + 2 f₁ f₂ + r₂ f₂²)`. -/
noncomputable def copolymerFraction (r1 r2 f1 f2 : ℝ) : ℝ :=
  (r1 * f1 ^ 2 + f1 * f2) / (r1 * f1 ^ 2 + 2 * f1 * f2 + r2 * f2 ^ 2)

/-- The azeotropic feed fraction `(1 − r₂) / (2 − r₁ − r₂)`. -/
noncomputable def azeotropeFraction (r1 r2 : ℝ) : ℝ :=
  (1 - r2) / (2 - r1 - r2)

/-- Cross-multiplied composition equation at the steady state. -/
private lemma mayoLewis_cross {k11 k12 k21 k22 R1 R2 M1 M2 : ℝ} (hk12 : k12 ≠ 0) (hk21 : k21 ≠ 0)
    (hSteady : k12 * R1 * M2 = k21 * R2 * M1) :
    (k11 * R1 * M1 + k21 * R2 * M1) * (M2 * (M1 + k22 / k21 * M2)) =
      M1 * (k11 / k12 * M1 + M2) * (k12 * R1 * M2 + k22 * R2 * M2) := by
  have e1 : k12 * (k11 / k12) = k11 := mul_div_cancel₀ k11 hk12
  have e2 : k21 * (k22 / k21) = k22 := mul_div_cancel₀ k22 hk21
  linear_combination (-(R1 * M1 * M2 * (M1 + k22 / k21 * M2))) * e1 +
    (M1 * (k11 / k12 * M1 + M2) * R2 * M2) * e2 -
    (M1 * M2 * (1 - k11 / k12 * (k22 / k21))) * hSteady

/-- `F₁` is homogeneous of degree 0 in the pair `(f₁, f₂)`. -/
private lemma copolymerFraction_mul_left (r1 r2 x y : ℝ) {c : ℝ} (hc : c ≠ 0) :
    copolymerFraction r1 r2 (c * x) (c * y) = copolymerFraction r1 r2 x y := by
  unfold copolymerFraction
  rw [← mul_div_mul_left (r1 * x ^ 2 + x * y) _ (pow_ne_zero 2 hc)]
  congr 1 <;> ring

theorem mayoLewis_composition {k11 k12 k21 k22 R1 R2 M1 M2 : ℝ}
    (hk11 : 0 < k11) (hk12 : 0 < k12) (hk21 : 0 < k21) (hk22 : 0 < k22)
    (hR1 : 0 < R1) (hR2 : 0 < R2) (hM1 : 0 < M1) (hM2 : 0 < M2)
    (hSteady : k12 * R1 * M2 = k21 * R2 * M1) :
    monomer1ConsumptionRate k11 k21 R1 R2 M1 / monomer2ConsumptionRate k12 k22 R1 R2 M2 =
      mayoLewisRatio (k11 / k12) (k22 / k21) M1 M2 := by
  unfold monomer1ConsumptionRate monomer2ConsumptionRate mayoLewisRatio
  rw [div_eq_div_iff (by positivity) (by positivity)]
  linear_combination mayoLewis_cross (k11 := k11) (k22 := k22) hk12.ne' hk21.ne' hSteady

theorem mayoLewis_copolymerFraction {k11 k12 k21 k22 R1 R2 M1 M2 : ℝ}
    (hk11 : 0 < k11) (hk12 : 0 < k12) (hk21 : 0 < k21) (hk22 : 0 < k22)
    (hR1 : 0 < R1) (hR2 : 0 < R2) (hM1 : 0 < M1) (hM2 : 0 < M2)
    (hSteady : k12 * R1 * M2 = k21 * R2 * M1) :
    monomer1ConsumptionRate k11 k21 R1 R2 M1 /
        (monomer1ConsumptionRate k11 k21 R1 R2 M1 + monomer2ConsumptionRate k12 k22 R1 R2 M2) =
      copolymerFraction (k11 / k12) (k22 / k21) (M1 / (M1 + M2)) (M2 / (M1 + M2)) := by
  have hS : M1 + M2 ≠ 0 := by positivity
  have hx := mayoLewis_cross (k11 := k11) (k22 := k22) hk12.ne' hk21.ne' hSteady
  rw [show M1 / (M1 + M2) = (M1 + M2)⁻¹ * M1 by ring,
    show M2 / (M1 + M2) = (M1 + M2)⁻¹ * M2 by ring,
    copolymerFraction_mul_left _ _ _ _ (inv_ne_zero hS)]
  unfold copolymerFraction monomer1ConsumptionRate monomer2ConsumptionRate
  rw [div_eq_div_iff (by positivity) (by positivity)]
  linear_combination hx

theorem copolymerFraction_eq_self_iff {r1 r2 f1 : ℝ} (hr1 : 0 < r1) (hr2 : 0 < r2)
    (hf1 : 0 < f1) (hf1' : f1 < 1) :
    copolymerFraction r1 r2 f1 (1 - f1) = f1 ↔ f1 * (2 - r1 - r2) = 1 - r2 := by
  have hf2 : 0 < 1 - f1 := by linarith
  have hD : 0 < r1 * f1 ^ 2 + 2 * f1 * (1 - f1) + r2 * (1 - f1) ^ 2 := by
    have h1 : 0 < r1 * f1 ^ 2 := mul_pos hr1 (pow_pos hf1 2)
    have h2 : 0 < 2 * f1 * (1 - f1) := mul_pos (mul_pos two_pos hf1) hf2
    have h3 : 0 < r2 * (1 - f1) ^ 2 := mul_pos hr2 (pow_pos hf2 2)
    linarith
  unfold copolymerFraction
  rw [div_eq_iff hD.ne']
  constructor
  · intro h
    have hX : f1 * (1 - f1) * ((1 - r2) - f1 * (2 - r1 - r2)) = 0 := by
      linear_combination h
    rcases mul_eq_zero.mp hX with h0 | h0
    · exact absurd h0 (mul_pos hf1 hf2).ne'
    · linarith
  · intro h
    linear_combination (-(f1 * (1 - f1))) * h

theorem copolymerFraction_eq_self_iff_azeotrope {r1 r2 f1 : ℝ} (hr1 : 0 < r1) (hr2 : 0 < r2)
    (hSum : r1 + r2 ≠ 2) (hf1 : 0 < f1) (hf1' : f1 < 1) :
    copolymerFraction r1 r2 f1 (1 - f1) = f1 ↔ f1 = azeotropeFraction r1 r2 := by
  have hne : (2 : ℝ) - r1 - r2 ≠ 0 := fun h => hSum (by linarith)
  rw [copolymerFraction_eq_self_iff hr1 hr2 hf1 hf1']
  unfold azeotropeFraction
  rw [eq_div_iff hne]

theorem azeotropeFraction_spec {r1 r2 : ℝ} (hr1 : 0 < r1) (hr2 : 0 < r2)
    (hBoth : (r1 < 1 ∧ r2 < 1) ∨ (1 < r1 ∧ 1 < r2)) :
    0 < azeotropeFraction r1 r2 ∧ azeotropeFraction r1 r2 < 1 ∧
      copolymerFraction r1 r2 (azeotropeFraction r1 r2) (1 - azeotropeFraction r1 r2) =
        azeotropeFraction r1 r2 := by
  have hne : (2 : ℝ) - r1 - r2 ≠ 0 := by
    rcases hBoth with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> (intro h; linarith)
  have hbounds : 0 < azeotropeFraction r1 r2 ∧ azeotropeFraction r1 r2 < 1 := by
    unfold azeotropeFraction
    rcases hBoth with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hden : (0 : ℝ) < 2 - r1 - r2 := by linarith
      exact ⟨div_pos (by linarith) hden, (div_lt_one hden).mpr (by linarith)⟩
    · have hden : (2 : ℝ) - r1 - r2 < 0 := by linarith
      exact ⟨div_pos_of_neg_of_neg (by linarith) hden, (div_lt_one_of_neg hden).mpr (by linarith)⟩
  refine ⟨hbounds.1, hbounds.2, ?_⟩
  rw [copolymerFraction_eq_self_iff hr1 hr2 hbounds.1 hbounds.2]
  unfold azeotropeFraction
  exact div_mul_cancel₀ (1 - r2) hne

theorem mayoLewisRatio_ideal {r1 r2 M1 M2 : ℝ} (hr1 : 0 < r1) (hr2 : 0 < r2)
    (hIdeal : r1 * r2 = 1) (hM1 : 0 < M1) (hM2 : 0 < M2) :
    mayoLewisRatio r1 r2 M1 M2 = r1 * M1 / M2 := by
  unfold mayoLewisRatio
  rw [div_eq_div_iff (by positivity) hM2.ne']
  linear_combination (-(M1 * M2 ^ 2)) * hIdeal

end Coelestis.SoftMatter
