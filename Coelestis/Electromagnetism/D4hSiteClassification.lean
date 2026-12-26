import Coelestis.Electromagnetism.D4hDerivedHessian

/-!
# Complete lists of critical points for the three D4h trap settings (EL-42)

Theory. Critical points of the quartic D4h potential
`Φ = x⁴ - 6x²y² + y⁴ + a (8z⁴ - 24z²(x²+y²) + 3(x²+y²)²) + b (2z² - x² - y²)`
at the settings of the vendored Cross-5, Octa-7 and Crown-13 benchmarks.

Main results.
* `cross5_critical_iff`, `octa7_critical_iff`, `crown13_critical_iff`: the critical points over
  all of `ℝ³` are exactly the listed sites (5, 7 and 13 points). There is no further site.
* `crown13_derived_sites`: the Crown-13 sites are nondegenerate for the derived Hessian, as
  already proved for the other two settings in `D4hDerivedHessian`.

Proof sketch. Each partial derivative is a coordinate times a linear form in `x², y², z²`. Split
on which coordinates vanish. If `x, y ≠ 0`, subtraction gives `x² = y²`. The remaining linear
systems have a unique solution, or one with a negative square, which is excluded.

Not covered: other parameter values, bifurcations between the settings, ion micromotion.

Catalogue id: EL-42. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.Electromagnetism

/-- All three coordinate derivatives of the D4h potential vanish. -/
def IsD4hCritical (a b x y z : ℝ) : Prop :=
  deriv (fun u => d4hPotential a b u y z) x = 0 ∧
    deriv (fun u => d4hPotential a b x u z) y = 0 ∧
    deriv (fun u => d4hPotential a b x y u) z = 0

/-- Factorised critical equations. -/
theorem isD4hCritical_iff (a b x y z : ℝ) :
    IsD4hCritical a b x y z ↔
      x * (4 * x ^ 2 - 12 * y ^ 2 + a * (-48 * z ^ 2 + 12 * (x ^ 2 + y ^ 2)) - 2 * b) = 0 ∧
      y * (4 * y ^ 2 - 12 * x ^ 2 + a * (-48 * z ^ 2 + 12 * (x ^ 2 + y ^ 2)) - 2 * b) = 0 ∧
      z * (a * (32 * z ^ 2 - 48 * (x ^ 2 + y ^ 2)) + 4 * b) = 0 := by
  obtain ⟨hx, hy, hz⟩ := d4hPotential_hasDerivAt_partials a b x y z
  unfold IsD4hCritical
  rw [hx.deriv, hy.deriv, hz.deriv]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linear_combination h1, by linear_combination h2, by linear_combination h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linear_combination h1, by linear_combination h2, by linear_combination h3⟩

private lemma sq_eq_zero_of_eq_zero {x : ℝ} (h : x = 0) : x ^ 2 = 0 := by
  rw [h]
  norm_num

/-- **Cross-5: exactly five critical points.** -/
theorem cross5_critical_iff (x y z : ℝ) :
    IsD4hCritical (-1 / 16) (-2 / 5) x y z ↔
      (x = 0 ∧ y = 0 ∧ z = 0) ∨ (x ^ 2 = 8 / 95 ∧ y ^ 2 = 8 / 95 ∧ z = 0) := by
  rw [isD4hCritical_iff]
  constructor
  · rintro ⟨hx, hy, hz⟩
    have hX := sq_nonneg x
    have hY := sq_nonneg y
    have hZ := sq_nonneg z
    rcases mul_eq_zero.mp hx with hx0 | hxe <;> rcases mul_eq_zero.mp hy with hy0 | hye <;>
      rcases mul_eq_zero.mp hz with hz0 | hze
    · exact Or.inl ⟨hx0, hy0, hz0⟩
    · exfalso
      have h1 := sq_eq_zero_of_eq_zero hx0
      have h2 := sq_eq_zero_of_eq_zero hy0
      linarith
    · exfalso
      have h1 := sq_eq_zero_of_eq_zero hx0
      have h3 := sq_eq_zero_of_eq_zero hz0
      linarith
    · exfalso
      have h1 := sq_eq_zero_of_eq_zero hx0
      linarith
    · exfalso
      have h2 := sq_eq_zero_of_eq_zero hy0
      have h3 := sq_eq_zero_of_eq_zero hz0
      linarith
    · exfalso
      have h2 := sq_eq_zero_of_eq_zero hy0
      linarith
    · have h3 := sq_eq_zero_of_eq_zero hz0
      exact Or.inr ⟨by linarith, by linarith, hz0⟩
    · exfalso
      linarith
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨hx, hy, rfl⟩)
    · norm_num
    · rw [hx, hy]
      norm_num

/-- **Octa-7: exactly seven critical points.** -/
theorem octa7_critical_iff (x y z : ℝ) :
    IsD4hCritical (-1 / 8) (1 / 5) x y z ↔
      (x = 0 ∧ y = 0 ∧ z = 0) ∨ (x = 0 ∧ y = 0 ∧ z ^ 2 = 1 / 5) ∨
        (x ^ 2 = 4 / 25 ∧ y = 0 ∧ z = 0) ∨ (x = 0 ∧ y ^ 2 = 4 / 25 ∧ z = 0) := by
  rw [isD4hCritical_iff]
  constructor
  · rintro ⟨hx, hy, hz⟩
    have hX := sq_nonneg x
    have hY := sq_nonneg y
    have hZ := sq_nonneg z
    rcases mul_eq_zero.mp hx with hx0 | hxe <;> rcases mul_eq_zero.mp hy with hy0 | hye <;>
      rcases mul_eq_zero.mp hz with hz0 | hze
    · exact Or.inl ⟨hx0, hy0, hz0⟩
    · have h1 := sq_eq_zero_of_eq_zero hx0
      have h2 := sq_eq_zero_of_eq_zero hy0
      exact Or.inr (Or.inl ⟨hx0, hy0, by linarith⟩)
    · have h1 := sq_eq_zero_of_eq_zero hx0
      have h3 := sq_eq_zero_of_eq_zero hz0
      exact Or.inr (Or.inr (Or.inr ⟨hx0, by linarith, hz0⟩))
    · exfalso
      have h1 := sq_eq_zero_of_eq_zero hx0
      linarith
    · have h2 := sq_eq_zero_of_eq_zero hy0
      have h3 := sq_eq_zero_of_eq_zero hz0
      exact Or.inr (Or.inr (Or.inl ⟨by linarith, hy0, hz0⟩))
    · exfalso
      have h2 := sq_eq_zero_of_eq_zero hy0
      linarith
    · exfalso
      have h3 := sq_eq_zero_of_eq_zero hz0
      linarith
    · exfalso
      linarith
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, hz⟩ | ⟨hx, rfl, rfl⟩ | ⟨rfl, hy, rfl⟩)
    · norm_num
    · rw [hz]
      norm_num
    · rw [hx]
      norm_num
    · rw [hy]
      norm_num

/-- **Crown-13: exactly thirteen critical points.** -/
theorem crown13_critical_iff (x y z : ℝ) :
    IsD4hCritical (-4 / 25) (-1 / 5) x y z ↔
      (x = 0 ∧ y = 0 ∧ z = 0) ∨ (x ^ 2 = 5 / 148 ∧ y ^ 2 = 5 / 148 ∧ z = 0) ∨
        (x ^ 2 = 1 / 14 ∧ y ^ 2 = 1 / 14 ∧ z ^ 2 = 13 / 224) := by
  rw [isD4hCritical_iff]
  constructor
  · rintro ⟨hx, hy, hz⟩
    have hX := sq_nonneg x
    have hY := sq_nonneg y
    have hZ := sq_nonneg z
    rcases mul_eq_zero.mp hx with hx0 | hxe <;> rcases mul_eq_zero.mp hy with hy0 | hye <;>
      rcases mul_eq_zero.mp hz with hz0 | hze
    · exact Or.inl ⟨hx0, hy0, hz0⟩
    · exfalso
      have h1 := sq_eq_zero_of_eq_zero hx0
      have h2 := sq_eq_zero_of_eq_zero hy0
      linarith
    · exfalso
      have h1 := sq_eq_zero_of_eq_zero hx0
      linarith
    · exfalso
      have h1 := sq_eq_zero_of_eq_zero hx0
      linarith
    · exfalso
      have h2 := sq_eq_zero_of_eq_zero hy0
      linarith
    · exfalso
      have h2 := sq_eq_zero_of_eq_zero hy0
      linarith
    · have h3 := sq_eq_zero_of_eq_zero hz0
      exact Or.inr (Or.inl ⟨by linarith, by linarith, hz0⟩)
    · exact Or.inr (Or.inr ⟨by linarith, by linarith, by linarith⟩)
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨hx, hy, rfl⟩ | ⟨hx, hy, hz⟩)
    · norm_num
    · rw [hx, hy]
      norm_num
    · rw [hx, hy, hz]
      norm_num

private lemma det_three_literal (e00 e01 e02 e10 e11 e12 e20 e21 e22 : ℝ) :
    (!![e00, e01, e02; e10, e11, e12; e20, e21, e22] : Matrix (Fin 3) (Fin 3) ℝ).det =
      e00 * e11 * e22 - e00 * e12 * e21 - e01 * e10 * e22 + e01 * e12 * e20 +
        e02 * e10 * e21 - e02 * e11 * e20 := by
  rw [Matrix.det_fin_three]
  first
    | rfl
    | (simp; done)
    | (simp; ring)

/-- Determinant of the derived Hessian in terms of the squared coordinates. -/
theorem d4hHessian_det_squares (a b x y z : ℝ) :
    (d4hHessian a b x y z).det =
      (12 * x ^ 2 - 12 * y ^ 2 + a * (-48 * z ^ 2 + 12 * (3 * x ^ 2 + y ^ 2)) - 2 * b) *
          (12 * y ^ 2 - 12 * x ^ 2 + a * (-48 * z ^ 2 + 12 * (x ^ 2 + 3 * y ^ 2)) - 2 * b) *
          (a * (96 * z ^ 2 - 48 * (x ^ 2 + y ^ 2)) + 4 * b) -
        (12 * x ^ 2 - 12 * y ^ 2 + a * (-48 * z ^ 2 + 12 * (3 * x ^ 2 + y ^ 2)) - 2 * b) *
          ((96 * a) ^ 2 * (y ^ 2 * z ^ 2)) -
        (24 * a - 24) ^ 2 * (x ^ 2 * y ^ 2) *
          (a * (96 * z ^ 2 - 48 * (x ^ 2 + y ^ 2)) + 4 * b) +
        2 * (24 * a - 24) * (96 * a) ^ 2 * (x ^ 2 * y ^ 2 * z ^ 2) -
        (12 * y ^ 2 - 12 * x ^ 2 + a * (-48 * z ^ 2 + 12 * (x ^ 2 + 3 * y ^ 2)) - 2 * b) *
          ((96 * a) ^ 2 * (x ^ 2 * z ^ 2)) := by
  rw [d4hHessian_eq, det_three_literal]
  ring

/-- Values of the derived Hessian determinant at the Crown-13 sites. -/
theorem crown13_derived_det (x y z : ℝ) :
    (d4hHessian (-4 / 25) (-1 / 5) 0 0 0).det = -16 / 125 ∧
      (x ^ 2 = 5 / 148 → y ^ 2 = 5 / 148 →
        (d4hHessian (-4 / 25) (-1 / 5) x y 0).det = 1664 / 6845) ∧
      (x ^ 2 = 1 / 14 → y ^ 2 = 1 / 14 → z ^ 2 = 13 / 224 →
        (d4hHessian (-4 / 25) (-1 / 5) x y z).det = -13312 / 6125) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hub_derived_det]
    norm_num
  · intro hx hy
    rw [d4hHessian_det_squares, hx, hy]
    norm_num
  · intro hx hy hz
    rw [d4hHessian_det_squares, hx, hy, hz]
    norm_num

/-- **Crown-13 with derived derivatives.** Every critical point at the Crown-13 setting is
nondegenerate for the derived Hessian. -/
theorem crown13_derived_sites (x y z : ℝ) (hCritical : IsD4hCritical (-4 / 25) (-1 / 5) x y z) :
    IsNondegenerateCriticalSite (-4 / 25) (-1 / 5) x y z := by
  refine ⟨hCritical.1, hCritical.2.1, hCritical.2.2, ?_⟩
  obtain ⟨hHub, hRing, hCrown⟩ := crown13_derived_det x y z
  rcases (crown13_critical_iff x y z).mp hCritical with ⟨rfl, rfl, rfl⟩ | ⟨hx, hy, rfl⟩ |
    ⟨hx, hy, hz⟩
  · rw [hHub]
    norm_num
  · rw [hRing hx hy]
    norm_num
  · rw [hCrown hx hy hz]
    norm_num

end Coelestis.Electromagnetism
