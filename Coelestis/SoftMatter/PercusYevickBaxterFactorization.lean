import Coelestis.SoftMatter.PercusYevickBaxterCore

/-!
# PS-21 · Baxter's Wiener–Hopf factorization of the Percus–Yevick hard-sphere direct correlation

Setting: three-dimensional hard spheres of unit diameter at packing fraction `η < 1`, number density
`ρ = 6η/π`, so `2πρ = 12η`. The Wertheim–Thiele direct correlation function `c` is the cubic
`percusYevickCore η` inside the core and zero outside. For a radial function supported in the unit ball
the three-dimensional Fourier transform is `ĉ(k) = (4π/k) ∫₀¹ r c(r) sin(kr) dr` (`k ≠ 0`); this radial
form is the definition used here (`percusYevickDirectTransform`).

Version: the factorization identity of Baxter (1968), in the form recalled by Coquand–Sperl
(arXiv:1912.06574, eqs. (1)–(3), (6), (7)): with the Baxter factor `Q(r) = a(r² − 1)/2 + b(r − 1)` on
`[0, 1]` (zero outside) and `Q̂(k) = 1 − 2πρ ∫₀¹ e^{ikr} Q(r) dr`,

  `1 − ρ ĉ(k) = Q̂(k) Q̂(−k)` for every real `k ≠ 0`,

where `a`, `b` solve Baxter's two moment equations (PS-72). Since `S(k) = 1/(1 − ρĉ(k))`, this is the
statement `S(k) = (Q̂(k) Q̂(−k))⁻¹`.

Proof sketch: `a`, `b` are explicit (`percusYevick_baxter_coefficients`). All integrals are polynomials
times `sin`/`cos` on `[0, 1]` with explicit antiderivatives. The identity is then polynomial in
`sin k`, `cos k`, `1/k`, `η` and `1/(1 − η)`, modulo `sin² + cos² = 1`.

Not covered: the derivation of the factorization from the Ornstein–Zernike equation and the
Percus–Yevick closure (existence of the Wiener–Hopf factor, Baxter's `h`-equation), and the virial
route.
-/

set_option autoImplicit false
namespace Coelestis.SoftMatter

open MeasureTheory

/-- Radial form of the three-dimensional Fourier transform of the Wertheim–Thiele direct correlation,
supported on the unit core. -/
noncomputable def percusYevickDirectTransform (η k : ℝ) : ℝ :=
  4 * Real.pi / k * ∫ r in (0 : ℝ)..1, r * percusYevickCore η r * Real.sin (k * r)

/-- Baxter's Wiener–Hopf factor `Q̂(k) = 1 − 12η ∫₀¹ e^{ikr} Q(r) dr` at unit diameter. -/
noncomputable def percusYevickBaxterTransform (η a b k : ℝ) : ℂ :=
  1 - 12 * η * ∫ r in (0 : ℝ)..1,
    Complex.exp (Complex.I * ((k * r : ℝ) : ℂ)) * (percusYevickBaxterFactor a b r : ℂ)

private theorem baxter_trigPoly_hasDerivAt (k p₀ p₁ p₂ p₃ p₄ q₀ q₁ q₂ q₃ q₄ x : ℝ) :
    HasDerivAt
      (fun r : ℝ => (p₀ + p₁ * r + p₂ * r ^ 2 + p₃ * r ^ 3 + p₄ * r ^ 4) * Real.sin (k * r) +
        (q₀ + q₁ * r + q₂ * r ^ 2 + q₃ * r ^ 3 + q₄ * r ^ 4) * Real.cos (k * r))
      ((p₁ + 2 * p₂ * x + 3 * p₃ * x ^ 2 + 4 * p₄ * x ^ 3 -
          k * (q₀ + q₁ * x + q₂ * x ^ 2 + q₃ * x ^ 3 + q₄ * x ^ 4)) * Real.sin (k * x) +
        (q₁ + 2 * q₂ * x + 3 * q₃ * x ^ 2 + 4 * q₄ * x ^ 3 +
          k * (p₀ + p₁ * x + p₂ * x ^ 2 + p₃ * x ^ 3 + p₄ * x ^ 4)) * Real.cos (k * x)) x := by
  have hid := hasDerivAt_id x
  have hpoly (c₀ c₁ c₂ c₃ c₄ : ℝ) : HasDerivAt
      (fun r : ℝ => c₀ + c₁ * r + c₂ * r ^ 2 + c₃ * r ^ 3 + c₄ * r ^ 4)
      (c₁ + 2 * c₂ * x + 3 * c₃ * x ^ 2 + 4 * c₄ * x ^ 3) x := by
    have h := ((((hasDerivAt_const x c₀).add (hid.const_mul c₁)).add
      ((hid.pow 2).const_mul c₂)).add ((hid.pow 3).const_mul c₃)).add ((hid.pow 4).const_mul c₄)
    exact h.congr_deriv (by first | (norm_num [id]; done) | (norm_num [id]; ring))
  have hk : HasDerivAt (fun r : ℝ => k * r) k x := by
    simpa using hid.const_mul k
  have hs := (Real.hasDerivAt_sin (k * x)).comp x hk
  have hc := (Real.hasDerivAt_cos (k * x)).comp x hk
  have h := ((hpoly p₀ p₁ p₂ p₃ p₄).mul hs).add ((hpoly q₀ q₁ q₂ q₃ q₄).mul hc)
  exact h.congr_deriv (by simp only [Function.comp_apply]; ring)

private theorem baxter_trigPoly_integral (k p₀ p₁ p₂ p₃ p₄ q₀ q₁ q₂ q₃ q₄ : ℝ) (f : ℝ → ℝ)
    (hf : ∀ x, f x =
      (p₁ + 2 * p₂ * x + 3 * p₃ * x ^ 2 + 4 * p₄ * x ^ 3 -
          k * (q₀ + q₁ * x + q₂ * x ^ 2 + q₃ * x ^ 3 + q₄ * x ^ 4)) * Real.sin (k * x) +
        (q₁ + 2 * q₂ * x + 3 * q₃ * x ^ 2 + 4 * q₄ * x ^ 3 +
          k * (p₀ + p₁ * x + p₂ * x ^ 2 + p₃ * x ^ 3 + p₄ * x ^ 4)) * Real.cos (k * x)) :
    (∫ x in (0 : ℝ)..1, f x) =
      (p₀ + p₁ + p₂ + p₃ + p₄) * Real.sin k + (q₀ + q₁ + q₂ + q₃ + q₄) * Real.cos k - q₀ := by
  have hfun : f = fun x =>
      (p₁ + 2 * p₂ * x + 3 * p₃ * x ^ 2 + 4 * p₄ * x ^ 3 -
          k * (q₀ + q₁ * x + q₂ * x ^ 2 + q₃ * x ^ 3 + q₄ * x ^ 4)) * Real.sin (k * x) +
        (q₁ + 2 * q₂ * x + 3 * q₃ * x ^ 2 + 4 * q₄ * x ^ 3 +
          k * (p₀ + p₁ * x + p₂ * x ^ 2 + p₃ * x ^ 3 + p₄ * x ^ 4)) * Real.cos (k * x) :=
    funext hf
  rw [hfun, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => baxter_trigPoly_hasDerivAt k p₀ p₁ p₂ p₃ p₄ q₀ q₁ q₂ q₃ q₄ x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp

/-- Cosine moment of the Baxter factor. -/
theorem percusYevick_baxter_cos_integral (a b k : ℝ) (hk : k ≠ 0) :
    (∫ r in (0 : ℝ)..1, Real.cos (k * r) * percusYevickBaxterFactor a b r) =
      (a + b) * Real.cos k / k ^ 2 - a * Real.sin k / k ^ 3 - b / k ^ 2 := by
  rw [baxter_trigPoly_integral k ((-a / 2 - b) / k - a / k ^ 3) (b / k) (a / (2 * k)) 0 0
    (b / k ^ 2) (a / k ^ 2) 0 0 0]
  · field_simp
    ring
  · intro x
    unfold percusYevickBaxterFactor
    field_simp
    ring

/-- Sine moment of the Baxter factor. -/
theorem percusYevick_baxter_sin_integral (a b k : ℝ) (hk : k ≠ 0) :
    (∫ r in (0 : ℝ)..1, Real.sin (k * r) * percusYevickBaxterFactor a b r) =
      (a + b) * Real.sin k / k ^ 2 + a * Real.cos k / k ^ 3 - a / k ^ 3 - a / (2 * k) - b / k := by
  rw [baxter_trigPoly_integral k (b / k ^ 2) (a / k ^ 2) 0 0 0
    (a / k ^ 3 + (a / 2 + b) / k) (-b / k) (-a / (2 * k)) 0 0]
  · field_simp
    ring
  · intro x
    unfold percusYevickBaxterFactor
    field_simp
    ring

/-- Sine moment of `r c(r)` for the Wertheim–Thiele core. -/
theorem percusYevick_core_sin_integral (η k : ℝ) (hk : k ≠ 0) :
    (∫ r in (0 : ℝ)..1, r * percusYevickCore η r * Real.sin (k * r)) =
      (-((1 + 2 * η) ^ 2 / (1 - η) ^ 4) / k ^ 2 + 2 * (6 * η * (1 + η / 2) ^ 2 / (1 - η) ^ 4) / k ^ 2 - η * (1 + 2 * η) ^ 2 / (2 * (1 - η) ^ 4) * (4 / k ^ 2 - 24 / k ^ 4)) * Real.sin k +
        ((1 + 2 * η) ^ 2 / (1 - η) ^ 4 / k + 6 * η * (1 + η / 2) ^ 2 / (1 - η) ^ 4 * (-1 / k + 2 / k ^ 3) -
          η * (1 + 2 * η) ^ 2 / (2 * (1 - η) ^ 4) * (-1 / k + 12 / k ^ 3 - 24 / k ^ 5)) * Real.cos k -
        (2 * (6 * η * (1 + η / 2) ^ 2 / (1 - η) ^ 4) / k ^ 3 + 24 * (η * (1 + 2 * η) ^ 2 / (2 * (1 - η) ^ 4)) / k ^ 5) := by
  set A := (1 + 2 * η) ^ 2 / (1 - η) ^ 4 with hA
  set B := 6 * η * (1 + η / 2) ^ 2 / (1 - η) ^ 4 with hB
  set D := η * (1 + 2 * η) ^ 2 / (2 * (1 - η) ^ 4) with hD
  rw [baxter_trigPoly_integral k (-A / k ^ 2) (2 * B / k ^ 2 + 24 * D / k ^ 4) 0 (-4 * D / k ^ 2) 0
    (2 * B / k ^ 3 + 24 * D / k ^ 5) (A / k) (-B / k - 12 * D / k ^ 3) 0 (D / k)]
  · field_simp
    ring
  · intro x
    have hc : x * percusYevickCore η x = -A * x + B * x ^ 2 - D * x ^ 4 := by
      rw [hA, hB, hD, percusYevickCore]
      ring
    rw [hc]
    field_simp
    ring

/-- The Baxter transform in terms of the cosine and sine moments of the factor. -/
theorem percusYevick_baxter_transform_eq (η a b k : ℝ) :
    percusYevickBaxterTransform η a b k =
      ((1 - 12 * η * ∫ r in (0 : ℝ)..1, Real.cos (k * r) * percusYevickBaxterFactor a b r : ℝ) : ℂ) -
        Complex.I * ((12 * η * ∫ r in (0 : ℝ)..1,
          Real.sin (k * r) * percusYevickBaxterFactor a b r : ℝ) : ℂ) := by
  have hfun : (fun r : ℝ => Complex.exp (Complex.I * ((k * r : ℝ) : ℂ)) *
      (percusYevickBaxterFactor a b r : ℂ)) = fun r : ℝ =>
      ((Real.cos (k * r) * percusYevickBaxterFactor a b r : ℝ) : ℂ) +
        Complex.I * ((Real.sin (k * r) * percusYevickBaxterFactor a b r : ℝ) : ℂ) := by
    funext r
    rw [mul_comm Complex.I, Complex.exp_mul_I]
    push_cast
    ring
  have hci : IntervalIntegrable (fun r : ℝ =>
      ((Real.cos (k * r) * percusYevickBaxterFactor a b r : ℝ) : ℂ)) volume 0 1 := by
    unfold percusYevickBaxterFactor
    exact Continuous.intervalIntegrable (by fun_prop) _ _
  have hsi : IntervalIntegrable (fun r : ℝ =>
      Complex.I * ((Real.sin (k * r) * percusYevickBaxterFactor a b r : ℝ) : ℂ)) volume 0 1 := by
    unfold percusYevickBaxterFactor
    exact Continuous.intervalIntegrable (by fun_prop) _ _
  rw [percusYevickBaxterTransform, hfun, intervalIntegral.integral_add hci hsi,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal]
  push_cast
  ring

/-- **Baxter factorization.** For the Percus–Yevick hard-sphere solution, `1 − ρĉ(k) = Q̂(k) Q̂(−k)`
for every real `k ≠ 0`, with `ρ = 6η/π` and `a`, `b` fixed by Baxter's moment equations. -/
theorem percusYevick_baxter_factorization (η a b k : ℝ) (hη : η < 1) (hk : k ≠ 0)
    (ha : a = 1 - 12 * η * (∫ r in (0 : ℝ)..1, percusYevickBaxterFactor a b r))
    (hb : b = 12 * η * (∫ r in (0 : ℝ)..1, r * percusYevickBaxterFactor a b r)) :
    ((1 - 6 * η / Real.pi * percusYevickDirectTransform η k : ℝ) : ℂ) =
      percusYevickBaxterTransform η a b k * percusYevickBaxterTransform η a b (-k) := by
  obtain ⟨ha', hb'⟩ := percusYevick_baxter_coefficients η a b hη ha hb
  rw [percusYevick_baxter_transform_eq, percusYevick_baxter_transform_eq]
  have hcneg : (∫ r in (0 : ℝ)..1, Real.cos (-k * r) * percusYevickBaxterFactor a b r) =
      ∫ r in (0 : ℝ)..1, Real.cos (k * r) * percusYevickBaxterFactor a b r := by
    simp_rw [neg_mul, Real.cos_neg]
  have hsneg : (∫ r in (0 : ℝ)..1, Real.sin (-k * r) * percusYevickBaxterFactor a b r) =
      -∫ r in (0 : ℝ)..1, Real.sin (k * r) * percusYevickBaxterFactor a b r := by
    simp_rw [neg_mul, Real.sin_neg, neg_mul]
    exact intervalIntegral.integral_neg
  rw [hcneg, hsneg]
  set Cc := ∫ r in (0 : ℝ)..1, Real.cos (k * r) * percusYevickBaxterFactor a b r with hCc
  set Ss := ∫ r in (0 : ℝ)..1, Real.sin (k * r) * percusYevickBaxterFactor a b r with hSs
  have hprod : (((1 - 12 * η * Cc : ℝ) : ℂ) - Complex.I * ((12 * η * Ss : ℝ) : ℂ)) *
      (((1 - 12 * η * Cc : ℝ) : ℂ) - Complex.I * ((12 * η * -Ss : ℝ) : ℂ)) =
      (((1 - 12 * η * Cc) ^ 2 + (12 * η * Ss) ^ 2 : ℝ) : ℂ) := by
    push_cast
    linear_combination (-(12 * (η : ℂ) * (Ss : ℂ)) ^ 2) * Complex.I_sq
  rw [hprod]
  congr 1
  have hL : 1 - 6 * η / Real.pi * percusYevickDirectTransform η k =
      1 - 24 * η / k * ∫ r in (0 : ℝ)..1, r * percusYevickCore η r * Real.sin (k * r) := by
    rw [percusYevickDirectTransform]
    field_simp
    ring
  rw [hL, percusYevick_core_sin_integral η k hk, hCc, hSs, percusYevick_baxter_cos_integral a b k hk,
    percusYevick_baxter_sin_integral a b k hk]
  set s := Real.sin k
  set c := Real.cos k
  have hsc : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq k
  set w := (1 - η)⁻¹ with hw_def
  have hw : w * (1 - η) = 1 := inv_mul_cancel₀ (sub_ne_zero.mpr hη.ne')
  set u := k⁻¹ with hu_def
  have hpow (n : ℕ) : ((1 - η) ^ n)⁻¹ = w ^ n := by rw [inv_pow]
  have hkpow (n : ℕ) : (k ^ n)⁻¹ = u ^ n := by rw [inv_pow]
  rw [ha', hb']
  simp only [div_eq_mul_inv, mul_inv, hpow, hkpow, ← hu_def]
  linear_combination
    (-(576 * η ^ 4 * u ^ 6 * w ^ 4 + 36 * η ^ 4 * u ^ 4 * w ^ 4 + 576 * η ^ 3 * u ^ 6 * w ^ 4 +
        144 * η ^ 3 * u ^ 4 * w ^ 4 + 144 * η ^ 2 * u ^ 6 * w ^ 4 + 144 * η ^ 2 * u ^ 4 * w ^ 4)) * hsc +
    (-(-12 * c * η ^ 3 * u ^ 2 * w ^ 3 - 12 * c * η ^ 2 * u ^ 2 * w ^ 3 + 12 * c * η ^ 2 * u ^ 2 * w ^ 2 +
        24 * c * η * u ^ 2 * w ^ 3 + 24 * c * η * u ^ 2 * w ^ 2 + 48 * η ^ 3 * s * u ^ 3 * w ^ 3 -
        36 * η ^ 3 * u ^ 2 * w ^ 3 - 24 * η ^ 2 * s * u ^ 3 * w ^ 3 - 48 * η ^ 2 * s * u ^ 3 * w ^ 2 +
        36 * η ^ 2 * u ^ 2 * w ^ 3 + 36 * η ^ 2 * u ^ 2 * w ^ 2 - 24 * η * s * u ^ 3 * w ^ 3 -
        24 * η * s * u ^ 3 * w ^ 2)) * hw

end Coelestis.SoftMatter
