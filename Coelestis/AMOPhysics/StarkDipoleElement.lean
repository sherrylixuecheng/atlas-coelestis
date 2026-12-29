import Coelestis.AMOPhysics.LinearStark
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# AM-04 · The hydrogen dipole matrix element ⟨2s|z|2p₀⟩ = −3a₀

Theory: in the linear Stark effect of hydrogen `n = 2` the only nonzero matrix element of `z`
within the level is `⟨2s|z|2p₀⟩ = −3a₀`. AM-04 takes this value as the entry of `starkZ`; here it
is computed from the hydrogen wavefunctions.

Setting and assumptions: Bohr radius `a₀ > 0` (`ha`). The hydrogen radial functions
`R₂₀(r) = (2√2 a₀^{3/2})⁻¹ (2 − r/a₀) e^{−r/2a₀}`, `R₂₁(r) = (2√6 a₀^{3/2})⁻¹ (r/a₀) e^{−r/2a₀}`
and spherical harmonics `Y₀₀ = 1/(2√π)`, `Y₁₀ = (√3/(2√π)) cos θ` are the standard (Condon–Shortley)
ones. In spherical coordinates `z = r cos θ` and `d³x = r² sin θ dr dθ dφ`, so the matrix element
separates as `(∫₀^∞ R₂₀ R₂₁ r³ dr) · (∫₀^π ∫₀^{2π} Y₀₀ cos θ Y₁₀ sin θ dφ dθ)`; this product is the
definition `hydrogenDipole2s2p0`. Version: the separated (radial × angular) form.
Proof sketch: the radial integrand is `(8√3 a₀³)⁻¹ ((2/a₀) r⁴ − r⁵/a₀²) e^{−r/a₀}`; Euler's integrals
`∫₀^∞ r^k e^{−r/a₀} dr = k! a₀^{k+1}` give `(48 − 120) a₀⁴/(8√3 a₀³) = −9a₀/√3`. The angular integral
is `(√3/2) ∫₀^π cos²θ sin θ dθ = (√3/2)(2/3) = √3/3`. The product is `−3a₀`.
Not covered: the three-dimensional integral over `ℝ³` itself (Fubini in spherical coordinates is
taken as the separation above), the selection rules for the other entries of `starkZ`, the
derivation of the radial functions from the Schrödinger equation (AM-02).
Catalogue id: AM-04 (proposed AM-04.7, AM-04.8). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.AMOPhysics

open MeasureTheory Set Real

/-- Hydrogen radial function `R₂₀`. -/
noncomputable def hydrogenR20 (a r : ℝ) : ℝ :=
  1 / (2 * √2 * √a ^ 3) * (2 - r / a) * Real.exp (-(r / (2 * a)))

/-- Hydrogen radial function `R₂₁`. -/
noncomputable def hydrogenR21 (a r : ℝ) : ℝ :=
  1 / (2 * √6 * √a ^ 3) * (r / a) * Real.exp (-(r / (2 * a)))

/-- Spherical harmonic `Y₀₀`. -/
noncomputable def hydrogenY00 : ℝ := 1 / (2 * √π)

/-- Spherical harmonic `Y₁₀(θ)`. -/
noncomputable def hydrogenY10 (θ : ℝ) : ℝ := √3 / (2 * √π) * Real.cos θ

/-- Radial factor `∫₀^∞ R₂₀ R₂₁ r³ dr` of `⟨2s|z|2p₀⟩`. -/
noncomputable def dipoleRadial2s2p (a : ℝ) : ℝ :=
  ∫ r in Ioi (0 : ℝ), hydrogenR20 a r * hydrogenR21 a r * r ^ 3

/-- Angular factor `∫₀^π ∫₀^{2π} Y₀₀ cos θ Y₁₀ sin θ dφ dθ` of `⟨2s|z|2p₀⟩`. -/
noncomputable def dipoleAngular : ℝ :=
  ∫ θ in (0 : ℝ)..π, 2 * π * (hydrogenY00 * Real.cos θ * hydrogenY10 θ) * Real.sin θ

/-- The matrix element `⟨2s|z|2p₀⟩` in separated spherical coordinates. -/
noncomputable def hydrogenDipole2s2p0 (a : ℝ) : ℝ := dipoleRadial2s2p a * dipoleAngular

/-- Euler integral `∫₀^∞ r^k e^{−b r} dr = k!/b^{k+1}`. -/
private theorem euler_integral (k : ℕ) {b : ℝ} (hb : 0 < b) :
    ∫ y in Ioi (0 : ℝ), y ^ k * Real.exp (-(b * y)) = k.factorial / b ^ (k + 1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (k : ℝ) + 1) (by positivity) hb
  have hcongr : ∫ y in Ioi (0 : ℝ), y ^ k * Real.exp (-(b * y)) =
      ∫ y in Ioi (0 : ℝ), y ^ ((k : ℝ) + 1 - 1) * Real.exp (-(b * y)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
    simp only [add_sub_cancel_right, Real.rpow_natCast]
  rw [hcongr, h, Real.Gamma_nat_eq_factorial]
  rw [show ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  rw [one_div, inv_pow]
  ring

/-- **Radial factor.** `∫₀^∞ R₂₀ R₂₁ r³ dr = −9a₀/√3`. -/
theorem dipoleRadial2s2p_eq {a : ℝ} (ha : 0 < a) :
    dipoleRadial2s2p a = -(9 * a / √3) := by
  have hb : 0 < 1 / a := by positivity
  have ha0 : a ≠ 0 := ha.ne'
  have hs3 : √3 ≠ 0 := by positivity
  have hInt : ∀ k : ℕ, IntegrableOn (fun r => r ^ k * Real.exp (-((1 / a) * r))) (Ioi 0) :=
    fun k => Integrable.of_integral_ne_zero (by rw [euler_integral k hb]; positivity)
  have h26 : √2 * √6 = 2 * √3 := by
    rw [← Real.sqrt_mul (by norm_num), show (2 : ℝ) * 6 = 2 ^ 2 * 3 by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have ha3 : √a ^ 6 = a ^ 3 := by
    rw [show √a ^ 6 = (√a ^ 2) ^ 3 by ring, Real.sq_sqrt ha.le]
  have hden : (2 * √2 * √a ^ 3) * (2 * √6 * √a ^ 3) = 8 * √3 * a ^ 3 := by
    calc (2 * √2 * √a ^ 3) * (2 * √6 * √a ^ 3) = 4 * (√2 * √6) * √a ^ 6 := by ring
      _ = 8 * √3 * a ^ 3 := by rw [h26, ha3]; ring
  have hpt : ∀ r : ℝ, hydrogenR20 a r * hydrogenR21 a r * r ^ 3 =
      1 / (8 * √3 * a ^ 3) * ((2 / a) * (r ^ 4 * Real.exp (-((1 / a) * r)))
        - (1 / a ^ 2) * (r ^ 5 * Real.exp (-((1 / a) * r)))) := by
    intro r
    have hE : Real.exp (-(r / (2 * a))) * Real.exp (-(r / (2 * a)))
        = Real.exp (-((1 / a) * r)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    simp only [hydrogenR20, hydrogenR21]
    calc _ = 1 / (2 * √2 * √a ^ 3) * (1 / (2 * √6 * √a ^ 3)) * ((2 - r / a) * (r / a) * r ^ 3)
          * (Real.exp (-(r / (2 * a))) * Real.exp (-(r / (2 * a)))) := by ring
      _ = _ := by rw [one_div_mul_one_div, hden, hE]; ring
  rw [dipoleRadial2s2p, setIntegral_congr_fun measurableSet_Ioi (fun r _ => hpt r),
    integral_const_mul, integral_sub (Integrable.const_mul (hInt 4) _) (Integrable.const_mul (hInt 5) _),
    integral_const_mul, integral_const_mul, euler_integral 4 hb, euler_integral 5 hb]
  rw [show Nat.factorial 4 = 24 from rfl, show Nat.factorial 5 = 120 from rfl]
  push_cast
  field_simp
  ring

/-- **Angular factor.** `∫₀^π ∫₀^{2π} Y₀₀ cos θ Y₁₀ sin θ dφ dθ = √3/3`. -/
theorem dipoleAngular_eq : dipoleAngular = √3 / 3 := by
  set sπ := √π with hsπ
  have hsπ0 : sπ ≠ 0 := by positivity
  have hsπ2 : sπ ^ 2 = π := Real.sq_sqrt pi_pos.le
  have hpt : ∀ θ : ℝ, 2 * π * (hydrogenY00 * Real.cos θ * hydrogenY10 θ) * Real.sin θ
      = √3 / 2 * (Real.cos θ ^ 2 * Real.sin θ) := by
    intro θ
    simp only [hydrogenY00, hydrogenY10]
    rw [← hsπ, ← hsπ2]
    field_simp
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) π,
      HasDerivAt (fun y => -(Real.cos y ^ 3) / 3) (Real.cos x ^ 2 * Real.sin x) x := by
    intro x _
    have h := (((Real.hasDerivAt_cos x).fun_pow 3).neg).div_const 3
    refine h.congr_deriv ?_
    norm_num <;> ring
  have hint : IntervalIntegrable (fun x => Real.cos x ^ 2 * Real.sin x) volume 0 π :=
    (by fun_prop : Continuous fun x => Real.cos x ^ 2 * Real.sin x).intervalIntegrable 0 π
  rw [dipoleAngular]
  simp_rw [hpt]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [Real.cos_pi, Real.cos_zero]
  ring

/-- **The dipole matrix element.** `⟨2s|z|2p₀⟩ = −3a₀`. -/
theorem hydrogenDipole2s2p0_eq {a : ℝ} (ha : 0 < a) : hydrogenDipole2s2p0 a = -3 * a := by
  have hs3 : √3 ≠ 0 := by positivity
  rw [hydrogenDipole2s2p0, dipoleRadial2s2p_eq ha, dipoleAngular_eq]
  field_simp
  ring

/-- **AM-04's input is the computed matrix element.** The `(2s, 2p₀)` entry `−3a₀` of `starkZ` is
`⟨2s|z|2p₀⟩` computed from the hydrogen wavefunctions. -/
theorem starkZ_eq_hydrogenDipole {a : ℝ} (ha : 0 < a) :
    starkZ a 0 1 = (hydrogenDipole2s2p0 a : ℂ) ∧ starkZ a 1 0 = (hydrogenDipole2s2p0 a : ℂ) := by
  rw [hydrogenDipole2s2p0_eq ha]
  simp [starkZ]

end Coelestis.AMOPhysics
