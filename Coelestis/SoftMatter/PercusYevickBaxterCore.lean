import Coelestis.SoftMatter.PercusYevickCoreMoment
import Mathlib

/-!
# PS-72 (scoped child of PS-21) · Hard-sphere core polynomial from the Baxter factor equations

Use diameter one and write the compact Baxter factor as
q(r)=a(r²−1)/2+b(r−1), its form on the unit core 0 < r ≤ 1. The theorems
assume only r > 0 and impose no cut-off r ≤ 1: for r > 1 they state the
algebraic (polynomial) continuation of the core identity, not the physical
Baxter factor or direct correlation, which vanish outside the core. The first and second
moment consistency equations fix a and b uniquely at packing
fraction below one. Substitution into the direct-correlation
Baxter formula yields the Wertheim–Thiele core coefficients.
The reduction of the convolution Ornstein–Zernike equation to these
Baxter factor equations is an explicit remaining step.
-/

set_option autoImplicit false
namespace Coelestis.SoftMatter

open MeasureTheory

/-- Quadratic Baxter factor on the hard-sphere core. -/
noncomputable def percusYevickBaxterFactor (a b r : ℝ) : ℝ :=
  a * (r ^ 2 - 1) / 2 + b * (r - 1)

private theorem baxter_integral_cubic (c₀ c₁ c₂ c₃ l u : ℝ) :
    (∫ r in l..u, c₃ * r ^ 3 + c₂ * r ^ 2 + c₁ * r + c₀) =
      (c₃ * u ^ 4 / 4 + c₂ * u ^ 3 / 3 + c₁ * u ^ 2 / 2 + c₀ * u) -
      (c₃ * l ^ 4 / 4 + c₂ * l ^ 3 / 3 + c₁ * l ^ 2 / 2 + c₀ * l) := by
  have hd (r : ℝ) : HasDerivAt
      (fun x => c₃ * x ^ 4 / 4 + c₂ * x ^ 3 / 3 + c₁ * x ^ 2 / 2 + c₀ * x)
      (c₃ * r ^ 3 + c₂ * r ^ 2 + c₁ * r + c₀) r := by
    have h := hasDerivAt_id' r
    apply (((((h.pow 4).const_mul c₃).div_const 4).add
      (((h.pow 3).const_mul c₂).div_const 3)).add
      (((h.pow 2).const_mul c₁).div_const 2)).add (h.const_mul c₀) |>.congr_deriv
    norm_num <;> ring
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)
    ((by fun_prop : Continuous (fun r : ℝ => c₃ * r ^ 3 + c₂ * r ^ 2 + c₁ * r + c₀)).intervalIntegrable _ _)

/-- The two Baxter moment equations determine the factor coefficients. -/
theorem percusYevick_baxter_coefficients (η a b : ℝ) (hη : η < 1)
    (ha : a = 1 - 12 * η * (∫ r in (0 : ℝ)..1, percusYevickBaxterFactor a b r))
    (hb : b = 12 * η * (∫ r in (0 : ℝ)..1, r * percusYevickBaxterFactor a b r)) :
    a = (1 + 2 * η) / (1 - η) ^ 2 ∧ b = -(3 * η) / (2 * (1 - η) ^ 2) := by
  have hA : (∫ r in (0 : ℝ)..1, percusYevickBaxterFactor a b r) = -a / 3 - b / 2 := by
    have hPoly (r : ℝ) : percusYevickBaxterFactor a b r =
        0 * r ^ 3 + a / 2 * r ^ 2 + b * r + (-a / 2 - b) := by
      unfold percusYevickBaxterFactor
      ring
    simp_rw [hPoly]
    rw [baxter_integral_cubic]
    ring
  have hB : (∫ r in (0 : ℝ)..1, r * percusYevickBaxterFactor a b r) = -a / 8 - b / 6 := by
    have hPoly (r : ℝ) : r * percusYevickBaxterFactor a b r =
        a / 2 * r ^ 3 + b * r ^ 2 + (-a / 2 - b) * r + 0 := by
      unfold percusYevickBaxterFactor
      ring
    simp_rw [hPoly]
    rw [baxter_integral_cubic]
    ring
  rw [hA] at ha
  rw [hB] at hb
  have hn : 1 - η ≠ 0 := sub_ne_zero.mpr hη.ne'
  constructor
  · field_simp [hn]
    linear_combination (1 + 2 * η) * ha + 6 * η * hb
  · field_simp [hn]
    linear_combination -3 * η * ha + (2 - 8 * η) * hb

/-- The Baxter direct-correlation equation determines the core polynomial. -/
theorem percusYevick_baxter_core (η a b r c : ℝ) (hη : η < 1) (hr : 0 < r)
    (ha : a = 1 - 12 * η * (∫ x in (0 : ℝ)..1, percusYevickBaxterFactor a b x))
    (hb : b = 12 * η * (∫ x in (0 : ℝ)..1, x * percusYevickBaxterFactor a b x))
    (hDirect : r * c = -(a * r + b) +
      12 * η * (∫ x in r..1, (a * x + b) * percusYevickBaxterFactor a b (x - r))) :
    c = percusYevickCore η r := by
  have hI :
      (∫ x in r..1, (a * x + b) * percusYevickBaxterFactor a b (x - r)) =
        -a ^ 2 * r ^ 4 / 24 - a ^ 2 / 8 - a * b / 2 - b ^ 2 / 2 +
          r ^ 2 * (a ^ 2 / 2 + a * b + b ^ 2 / 2) + r * (-a ^ 2 / 3 - a * b / 2) := by
    have hPoly (x : ℝ) : (a * x + b) * percusYevickBaxterFactor a b (x - r) =
        (a ^ 2 / 2) * x ^ 3 + (-a ^ 2 * r + 3 * a * b / 2) * x ^ 2 +
          (a ^ 2 * r ^ 2 / 2 - a ^ 2 / 2 - 2 * a * b * r - a * b + b ^ 2) * x +
          (a * b * r ^ 2 / 2 - a * b / 2 - b ^ 2 * r - b ^ 2) := by
      unfold percusYevickBaxterFactor
      ring
    simp_rw [hPoly]
    rw [baxter_integral_cubic]
    ring
  obtain ⟨ha', hb'⟩ := percusYevick_baxter_coefficients η a b hη ha hb
  apply mul_left_cancel₀ hr.ne'
  rw [hDirect, hI, ha', hb']
  unfold percusYevickCore
  field_simp [sub_ne_zero.mpr hη.ne'] <;> ring

end Coelestis.SoftMatter
