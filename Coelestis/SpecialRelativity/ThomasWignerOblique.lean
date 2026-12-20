import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Coelestis.SpecialRelativity.ThomasWigner

/-!
# SR-11 extension · Thomas–Wigner rotation for two boosts at an arbitrary angle (proof)

**Theory.** A boost with speed `v₁` along `x` followed by a boost with speed `v₂` along the unit
vector `n = (cos φ, sin φ)` is again a pure boost followed by a spatial rotation (the
Thomas–Wigner rotation). With `γ₁ = γ(v₁)`, `γ₂ = γ(v₂)` and `p = v₁ v₂ cos φ` (the dot product of
the two velocities),

  `B(v₂ n) B(v₁ x̂) = R(θ) B(w)`,
  `w = ((v₁ + v₂ cos φ) / (1 + p), v₂ sin φ / (γ₁ (1 + p)))`,  `γ_w = γ₁ γ₂ (1 + p)`,
  `θ = 2 arctan (γ₁ γ₂ v₁ v₂ sin φ / (1 + γ_w + γ₁ + γ₂))`,

so that `tan (θ / 2) = γ₁ γ₂ v₁ v₂ sin φ / (1 + γ_w + γ₁ + γ₂)`, and, with
`D = (1 + γ_w)(1 + γ₁)(1 + γ₂)`,
`cos θ = (1 + γ_w + γ₁ + γ₂)² / D - 1` and `sin θ = γ₁ γ₂ v₁ v₂ sin φ (1 + γ_w + γ₁ + γ₂) / D`.
The angle is given as an explicit real number, the representative in `(-π, π)`. Its sign is that
of `v₁ v₂ sin φ`. For `φ = π / 2` these reduce to the perpendicular formulas of SR-11
(`cos θ = (γ₁ + γ₂)/(1 + γ₁γ₂)`, `sin θ = γ₁γ₂v₁v₂/(1 + γ₁γ₂)`); for `φ = 0` the rotation is
trivial and `w` is the collinear velocity sum of SR-02.

**Setting.** 1+2 dimensions, `c = 1`, explicit `3 × 3` matrices in `(t, x, y)` with Physlib's
passive sign convention, reusing SR-11's `planeGamma`, `planeBoostX`, `planeBoost` and
`planeRotation`. A product `M₂ M₁` applies `M₁` first. Because a rotation of the plane carries
every configuration of two boosts to one with the first boost along `x`, fixing the first boost
on the `x` axis loses no generality up to conjugation by a rotation (that conjugation is not
stated here).

**Assumptions** (explicit hypotheses): `|v₁| < 1`, `|v₂| < 1`; `φ` is any real angle.

**Proof sketch.** `1 - |w|² = (1 - v₁²)(1 - v₂²)/(1 + p)²`, which gives `|w| < 1` and
`γ_w = γ₁γ₂(1 + p)`. The double-angle formulas give
`cos θ (K² + N²) = K² - N²` and `sin θ (K² + N²) = 2 N K` for `θ = 2 arctan (N / K)`, and
`K² + N² = 2 D` for `K = 1 + γ_w + γ₁ + γ₂`, `N = γ₁γ₂v₁v₂ sin φ` (using `γᵢ²(1 - vᵢ²) = 1` and
`cos² φ + sin² φ = 1`). The nine matrix entries are then polynomial identities modulo these
relations; each is closed by `linear_combination` with a certificate computed offline and
checked symbolically.

**Not covered.** The opposite order of the two boosts; uniqueness of the decomposition for
oblique boosts (proved only for perpendicular boosts in SR-11); conjugation by a rotation to
put the first boost on another axis; 3+1 dimensions; Thomas precession of an accelerated frame
and its small-velocity limit.

Catalogue id: SR-11 extension (proposed; not registered). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.SpecialRelativity

open Matrix

private theorem sq_lt_one_of_abs_lt' {v : ℝ} (hv : |v| < 1) : v ^ 2 < 1 := by
  have := sq_lt_sq' (abs_lt.mp hv).1 (abs_lt.mp hv).2
  simpa using this

private theorem planeGamma_pos_rel {wx wy : ℝ} (hw : wx ^ 2 + wy ^ 2 < 1) :
    0 < planeGamma wx wy ∧ planeGamma wx wy ^ 2 * (1 - (wx ^ 2 + wy ^ 2)) = 1 := by
  have hpos : 0 < 1 - (wx ^ 2 + wy ^ 2) := by linarith
  have hs := Real.sqrt_pos.mpr hpos
  refine ⟨by unfold planeGamma; positivity, ?_⟩
  unfold planeGamma
  rw [div_pow, Real.sq_sqrt hpos.le]
  field_simp

private theorem one_add_dot_pos {v₁ v₂ c : ℝ} (hv₁ : |v₁| < 1) (hv₂ : |v₂| < 1) (hc : |c| ≤ 1) :
    0 < 1 + v₁ * v₂ * c := by
  have h12 : |v₁| * |v₂| < 1 := by nlinarith [abs_nonneg v₁, abs_nonneg v₂]
  have habs : |v₁ * v₂ * c| < 1 := by
    rw [abs_mul, abs_mul]
    calc |v₁| * |v₂| * |c| ≤ |v₁| * |v₂| * 1 := by gcongr
      _ < 1 := by linarith
  linarith [neg_abs_le (v₁ * v₂ * c)]

/-- The Lorentz factor of `v₂ (cos φ, sin φ)` is that of `v₂` along an axis. -/
private theorem planeGamma_polar (v₂ φ : ℝ) :
    planeGamma (v₂ * Real.cos φ) (v₂ * Real.sin φ) = planeGamma v₂ 0 := by
  unfold planeGamma
  rw [show (v₂ * Real.cos φ) ^ 2 + (v₂ * Real.sin φ) ^ 2 = v₂ ^ 2 + 0 ^ 2 by
    linear_combination v₂ ^ 2 * Real.cos_sq_add_sin_sq φ]

private theorem cos_two_arctan_div {K N : ℝ} (hK : 0 < K) :
    Real.cos (2 * Real.arctan (N / K)) * (K ^ 2 + N ^ 2) = K ^ 2 - N ^ 2 := by
  have hu : (1 + (N / K) ^ 2) * (1 + (N / K) ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  have htK : N / K * K = N := div_mul_cancel₀ N hK.ne'
  rw [Real.cos_two_mul, Real.cos_sq_arctan]
  linear_combination 2 * K ^ 2 * hu - 2 * (1 + (N / K) ^ 2)⁻¹ * (N + N / K * K) * htK

private theorem sin_two_arctan_div {K N : ℝ} (hK : 0 < K) :
    Real.sin (2 * Real.arctan (N / K)) * (K ^ 2 + N ^ 2) = 2 * N * K := by
  have hr : Real.sqrt (1 + (N / K) ^ 2) * Real.sqrt (1 + (N / K) ^ 2) = 1 + (N / K) ^ 2 :=
    Real.mul_self_sqrt (by positivity)
  have hri : Real.sqrt (1 + (N / K) ^ 2) * (Real.sqrt (1 + (N / K) ^ 2))⁻¹ = 1 :=
    mul_inv_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne'
  have htK : N / K * K = N := div_mul_cancel₀ N hK.ne'
  rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
  linear_combination
    (-2 * (K * (Real.sqrt (1 + (N / K) ^ 2))⁻¹ ^ 2 * (N / K) ^ 2 - K
      + N * (Real.sqrt (1 + (N / K) ^ 2))⁻¹ ^ 2 * (N / K))) * htK
    + (-2 * K ^ 2 * (Real.sqrt (1 + (N / K) ^ 2))⁻¹ ^ 2 * (N / K)) * hr
    + (2 * K ^ 2 * (N / K) * (Real.sqrt (1 + (N / K) ^ 2) * (Real.sqrt (1 + (N / K) ^ 2))⁻¹ + 1)) * hri

/-- Explicit-matrix core of the decomposition: the entries of `B(v₂ n) B(v₁ x̂)` and `R(θ) B(w)`
agree modulo the algebraic relations satisfied by the Lorentz factors, the composite velocity
and the angle. Here `a, b, g` stand for `γ₁, γ₂, γ_w` and `C, S` for `cos θ, sin θ`. -/
private theorem oblique_core {v₁ v₂ c s wx wy a b g C S : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hgpos : 0 < g)
    (hrela : a ^ 2 * (1 - v₁ ^ 2) = 1) (hrelb : b ^ 2 * (1 - v₂ ^ 2) = 1)
    (hcs : c ^ 2 + s ^ 2 = 1) (hg : g = a * b * (1 + v₁ * v₂ * c))
    (hwx : wx * (1 + v₁ * v₂ * c) = v₁ + v₂ * c)
    (hwy : wy * (a * (1 + v₁ * v₂ * c)) = v₂ * s)
    (hC : C * ((1 + g) * (1 + a) * (1 + b)) =
      (1 + g + a + b) ^ 2 - (1 + g) * (1 + a) * (1 + b))
    (hS : S * ((1 + g) * (1 + a) * (1 + b)) = a * b * v₁ * v₂ * s * (1 + g + a + b)) :
    !![b, -b * (v₂ * c), -b * (v₂ * s);
       -b * (v₂ * c), 1 + b ^ 2 * (v₂ * c) ^ 2 / (1 + b), b ^ 2 * (v₂ * c) * (v₂ * s) / (1 + b);
       -b * (v₂ * s), b ^ 2 * (v₂ * c) * (v₂ * s) / (1 + b), 1 + b ^ 2 * (v₂ * s) ^ 2 / (1 + b)] *
      !![a, -a * v₁, 0; -a * v₁, a, 0; 0, 0, 1] =
    !![(1 : ℝ), 0, 0; 0, C, -S; 0, S, C] *
      !![g, -g * wx, -g * wy;
         -g * wx, 1 + g ^ 2 * wx ^ 2 / (1 + g), g ^ 2 * wx * wy / (1 + g);
         -g * wy, g ^ 2 * wx * wy / (1 + g), 1 + g ^ 2 * wy ^ 2 / (1 + g)] := by
  have hia : (1 + a) * (1 + a)⁻¹ = 1 := mul_inv_cancel₀ (by linarith : (0 : ℝ) < 1 + a).ne'
  have hib : (1 + b) * (1 + b)⁻¹ = 1 := mul_inv_cancel₀ (by linarith : (0 : ℝ) < 1 + b).ne'
  have hig : (1 + g) * (1 + g)⁻¹ = 1 := mul_inv_cancel₀ (by linarith : (0 : ℝ) < 1 + g).ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff,
      -mul_eq_zero]
  · first
    | linear_combination (-1) * hg
    | linear_combination (1) * hg
  · first
    | linear_combination (wx) * hg
          + (a*b) * hwx
    | linear_combination (-wx) * hg
          + (-a*b) * hwx
  · first
    | linear_combination (wy) * hg
          + (b) * hwy
    | linear_combination (-wy) * hg
          + (-b) * hwy
  · first
    | linear_combination (b*c*(1 + a)⁻¹*(1 + b)⁻¹*(1 + g)⁻¹*v₂*(-a*b^2*c*v₁*v₂ - a*b^2 + a + b^2*c^2*v₂^2 + b^2*s^2*v₂^2 - b^2 + 1)) * hrela
          + ((1 + a)⁻¹*(1 + b)⁻¹*(1 + g)⁻¹*(a + 1)*(c^2 + s^2)*(a*b*c*v₂ + a*b*v₁ + a*v₁ - b*c*v₂)) * hrelb
          + (-(1 + a)⁻¹*(1 + b)⁻¹*(1 + g)⁻¹*(a + 1)*(b - 1)*(b + 1)*(a*b*c*v₂ + a*b*v₁ + a*v₁ - b*c*v₂)) * hcs
          + (-(1 + a)⁻¹*(1 + b)⁻¹*(1 + g)⁻¹*(-a^2*b^2*c*v₁^2*v₂ + a^2*b^2*c*v₂ + a^2*b*s*v₁*v₂*wy + a^2*v₁ - a^2*wx + a*b^2*c^2*v₁*v₂^2 + a*b^2*s^2*v₁*v₂^2 + a*b^2*s*v₁*v₂*wy - a*b^2*v₁ - a*b*c*g*v₂ + a*b*g*s*v₁*v₂*wy - a*b*g*v₁ + a*b*g*wx + a*b*s*v₁*v₂*wy - a*b*wx - a*g*wx + a*v₁ - a*wx - b^2*wx - b*g*wx - b*wx - g^2*wx - g*wx)) * hg
          + (a*b*(1 + a)⁻¹*(1 + b)⁻¹*(1 + g)⁻¹*(a^2 - a*b*g + a*b + a*g + a + b^2 + b*g + b + g^2 + g)) * hwx
          + (-a*b^2*(1 + a)⁻¹*(1 + b)⁻¹*(1 + g)⁻¹*s*v₁*v₂*(a + b + g + 1)) * hwy
          + (g*(1 + a)⁻¹*(1 + b)⁻¹*(1 + g)⁻¹*wx) * hC
          + (-g*(1 + a)⁻¹*(1 + b)⁻¹*(1 + g)⁻¹*wy) * hS
          + (-C*b*g*(1 + b)⁻¹*wx - C*g*(1 + b)⁻¹*wx + S*b*g*(1 + b)⁻¹*wy + S*g*(1 + b)⁻¹*wy + a*b^2*c^2*(1 + b)⁻¹*v₁*v₂^2 + a*b*c*v₂ + a*v₁) * hia
          + (-C*g*wx + S*g*wy + a^2*b*c*(1 + a)⁻¹*v₂ + a^2*(1 + a)⁻¹*v₁ + a*b*c*(1 + a)⁻¹*v₂ + a*(1 + a)⁻¹*v₁) * hib
          + ((1 + a)⁻¹*(1 + b)⁻¹*(a + 1)*(-C*b*g*wx - C*g*wx + S*b*g*wy + S*g*wy + a*b^2*c^2*v₁*v₂^2 + a*b^2*c*v₂ + a*b*c*v₂ + a*b*v₁ + a*v₁)) * hig
    | linear_combination (-b*c*(1 + a)⁻¹*(1 + b)⁻¹*(1 + g)⁻¹*v₂*(-a*b^2*c*v₁*v₂ - a*b^2 + a + b^2*c^2*v₂^2 + b^2*s^2*v₂^2 - b^2 + 1)) * hrela
          + (-(1 + a)⁻¹*(1 + b)⁻¹*(1 + g)⁻¹*(a + 1)*(c^2 + s^2)*(a*b*c*v₂ + a*b*v₁ + a*v₁ - b*c*v₂)) * hrelb
          + ((1 + a)⁻¹*(1 + b)⁻¹*(1 + g)⁻¹*(a + 1)*(b - 1)*(b + 1)*(a*b*c*v₂ + a*b*v₁ + a*v₁ - b*c*v₂)) * hcs
          + ((1 + a)⁻¹*(1 + b)⁻¹*(1 + g)⁻¹*(-a^2*b^2*c*v₁^2*v₂ + a^2*b^2*c*v₂ + a^2*b*s*v₁*v₂*wy + a^2*v₁ - a^2*wx + a*b^2*c^2*v₁*v₂^2 + a*b^2*s^2*v₁*v₂^2 + a*b^2*s*v₁*v₂*wy - a*b^2*v₁ - a*b*c*g*v₂ + a*b*g*s*v₁*v₂*wy - a*b*g*v₁ + a*b*g*wx + a*b*s*v₁*v₂*wy - a*b*wx - a*g*wx + a*v₁ - a*wx - b^2*wx - b*g*wx - b*wx - g^2*wx - g*wx)) * hg
          + (-a*b*(1 + a)⁻¹*(1 + b)⁻¹*(1 + g)⁻¹*(a^2 - a*b*g + a*b + a*g + a + b^2 + b*g + b + g^2 + g)) * hwx
          + (a*b^2*(1 + a)⁻¹*(1 + b)⁻¹*(1 + g)⁻¹*s*v₁*v₂*(a + b + g + 1)) * hwy
          + (-g*(1 + a)⁻¹*(1 + b)⁻¹*(1 + g)⁻¹*wx) * hC
          + (g*(1 + a)⁻¹*(1 + b)⁻¹*(1 + g)⁻¹*wy) * hS
          + (C*b*g*(1 + b)⁻¹*wx + C*g*(1 + b)⁻¹*wx - S*b*g*(1 + b)⁻¹*wy - S*g*(1 + b)⁻¹*wy - a*b^2*c^2*(1 + b)⁻¹*v₁*v₂^2 - a*b*c*v₂ - a*v₁) * hia
          + (C*g*wx - S*g*wy - a^2*b*c*(1 + a)⁻¹*v₂ - a^2*(1 + a)⁻¹*v₁ - a*b*c*(1 + a)⁻¹*v₂ - a*(1 + a)⁻¹*v₁) * hib
          + (-(1 + a)⁻¹*(1 + b)⁻¹*(a + 1)*(-C*b*g*wx - C*g*wx + S*b*g*wy + S*g*wy + a*b^2*c^2*v₁*v₂^2 + a*b^2*c*v₂ + a*b*c*v₂ + a*b*v₁ + a*v₁)) * hig
  · first
    | linear_combination (-b^2*(1 + a)⁻¹*(1 + b)⁻¹*(1 + g)⁻¹^2*(-a^2*b^2*c^3*v₁*v₂^3 - a^2*b^2*c^2*v₁^2*v₂^2 - a^2*b^2*c^2*v₂^2 - a^2*b^2*c*v₁*v₂ + a^2*b*c^3*v₁*v₂^3 + a^2*b*c^2*v₂^2 - a^2*b*c*v₁*v₂ - a^2*b + a^2*c^2*v₂^2 - a^2 + a*b^2*c^4*v₂^4 + a*b^2*c^3*v₁*v₂^3 + a*b^2*c^2*s^2*v₂^4 + a*b^2*c*s^2*v₁*v₂^3 - a*b^2*c*v₁*v₂ + a*b^2*s^2*v₂^2 - a*b^2 + a*b*c^2*v₂^2 - a*b*c*v₁*v₂ + a*b*s^2*v₂^2 - 2*a*b + 2*a*c^2*v₂^2 - a + b^2*c^2*v₂^2 + b^2*s^2*v₂^2 - b^2 + b*c^2*v₂^2 + b*s^2*v₂^2 - b)) * hrela
          + (-(1 + a)⁻¹*(1 + b)⁻¹*(1 + g)⁻¹^2*(a + 1)*(a^2*b^2*c^4*v₂^2 + a^2*b^2*c^4 + 2*a^2*b^2*c^3*v₁*v₂ + a^2*b^2*c^2*s^2*v₂^2 + a^2*b^2*c^2*s^2 + 2*a^2*b^2*c*s^2*v₁*v₂ + a^2*b^2*s^2 + a^2*b*c^3*v₁*v₂ + a^2*b*c^2 + a^2*b*c*s^2*v₁*v₂ + a^2*b*s^2 - a^2*c^4 - a^2*c^2*s^2 + a^2*c^2 - a*b^2*c^4*v₂^2 - a*b^2*c^4 - a*b^2*c^3*v₁*v₂ - a*b^2*c^2*s^2*v₂^2 - a*b^2*c^2*s^2 + a*b^2*c^2 - a*b^2*c*s^2*v₁*v₂ + a*c^4 + a*c^2*s^2 - a*c^2 - b^2*c^2 - b^2*s^2 - b*c^2 - b*s^2)) * hrelb
          + ((1 + a)⁻¹*(1 + b)⁻¹*(1 + g)⁻¹^2*(a + 1)*(b - 1)*(b + 1)*(a^2*b^2*c^2 + 2*a^2*b^2*c*v₁*v₂ + a^2*b^2 + a^2*b*c*v₁*v₂ + a^2*b - a^2*c^2 - a*b^2*c^2 - a*b^2*c*v₁*v₂ + a*c^2 - b^2 - b)) * hcs
          + ((1 + a)⁻¹*(1 + b)⁻¹*(1 + g)⁻¹*(-a^3*b^3*c^2*(1 + g)⁻¹*v₁^2*v₂^2 + a^3*b^3*c^2*(1 + g)⁻¹*v₂^2 - a^3*b^3*c*(1 + g)⁻¹*v₁^3*v₂ + a^3*b^3*c*(1 + g)⁻¹*v₁*v₂ + a^3*b^2*c^2*(1 + g)⁻¹*v₁^2*v₂^2 - a^3*b^2*c^2*(1 + g)⁻¹*v₂^2 + a^3*b^2*c*(1 + g)⁻¹*s*v₁*v₂^2*wy + a^3*b^2*(1 + g)⁻¹*s*v₁^2*v₂*wy - a^3*b^2*(1 + g)⁻¹*v₁^2 + a^3*b^2*(1 + g)⁻¹ + a^3*b*c*(1 + g)⁻¹*v₁*v₂ - a^3*b*c*(1 + g)⁻¹*v₂*wx - a^3*b*(1 + g)⁻¹*v₁*wx + a^3*b*(1 + g)⁻¹ + a^2*b^3*c^3*(1 + g)⁻¹*v₁*v₂^3 + a^2*b^3*c^2*(1 + g)⁻¹*v₁^2*v₂^2 + a^2*b^3*c*(1 + g)⁻¹*s^2*v₁*v₂^3 + a^2*b^3*c*(1 + g)⁻¹*s*v₁*v₂^2*wy - a^2*b^3*c*(1 + g)⁻¹*v₁*v₂ + a^2*b^3*(1 + g)⁻¹*s^2*v₁^2*v₂^2 + a^2*b^3*(1 + g)⁻¹*s*v₁^2*v₂*wy - a^2*b^3*(1 + g)⁻¹*v₁^2 - a^2*b^2*c^2*g*(1 + g)⁻¹*v₂^2 + a^2*b^2*c^2*v₂^2 + a^2*b^2*c*g*(1 + g)⁻¹*s*v₁*v₂^2*wy - 2*a^2*b^2*c*g*(1 + g)⁻¹*v₁*v₂ + a^2*b^2*c*g*(1 + g)⁻¹*v₂*wx + a^2*b^2*c*(1 + g)⁻¹*s*v₁*v₂^2*wy - a^2*b^2*c*(1 + g)⁻¹*v₂*wx + a^2*b^2*c*v₁*v₂ + a^2*b^2*g*(1 + g)⁻¹*s*v₁^2*v₂*wy - a^2*b^2*g*(1 + g)⁻¹*v₁^2 + a^2*b^2*g*(1 + g)⁻¹*v₁*wx + a^2*b^2*(1 + g)⁻¹*s*v₁^2*v₂*wy - a^2*b^2*(1 + g)⁻¹*v₁^2 - a^2*b^2*(1 + g)⁻¹*v₁*wx + a^2*b^2*(1 + g)⁻¹ - a^2*b*c*g*(1 + g)⁻¹*v₂*wx + a^2*b*c*(1 + g)⁻¹*v₁*v₂ - a^2*b*c*(1 + g)⁻¹*v₂*wx + a^2*b*c*v₁*v₂ + a^2*b*g*(1 + g)⁻¹*s*v₁*v₂*wx*wy - a^2*b*g*(1 + g)⁻¹*v₁*wx - a^2*b*(1 + g)⁻¹*v₁*wx + a^2*b*(1 + g)⁻¹ + a^2*b - a^2*g*(1 + g)⁻¹*wx^2 + a^2 - a*b^3*c*(1 + g)⁻¹*v₂*wx - a*b^3*(1 + g)⁻¹*v₁*wx + a*b^2*c^2*(1 + g)⁻¹*v₂^2 + a*b^2*c^2*v₂^2 - a*b^2*c*g*(1 + g)⁻¹*v₂*wx - a*b^2*c*(1 + g)⁻¹*v₂*wx + a*b^2*c*v₁*v₂ + a*b^2*g*(1 + g)⁻¹*s*v₁*v₂*wx*wy - a*b^2*g*(1 + g)⁻¹*v₁*wx - a*b^2*(1 + g)⁻¹*v₁*wx - a*b^2*(1 + g)⁻¹ - a*b*c*g^2*(1 + g)⁻¹*v₂*wx - a*b*c*g*(1 + g)⁻¹*v₂*wx + a*b*g^2*(1 + g)⁻¹*s*v₁*v₂*wx*wy - a*b*g^2*(1 + g)⁻¹*v₁*wx + a*b*g^2*(1 + g)⁻¹*wx^2 + a*b*g*(1 + g)⁻¹*s*v₁*v₂*wx*wy - a*b*g*(1 + g)⁻¹*v₁*wx - a*b*g*(1 + g)⁻¹*wx^2 - a*b*(1 + g)⁻¹ + a*b - a*g^2*(1 + g)⁻¹*wx^2 - a*g*(1 + g)⁻¹*wx^2 - b^2*g*(1 + g)⁻¹*wx^2 - b^2*(1 + g)⁻¹ - b*g^2*(1 + g)⁻¹*wx^2 - b*g*(1 + g)⁻¹*wx^2 - b*(1 + g)⁻¹ - b - g^3*(1 + g)⁻¹*wx^2 - g^2*(1 + g)⁻¹*wx^2 - g - 1)) * hg
          + (a*b*(1 + a)⁻¹*(1 + b)⁻¹*(1 + g)⁻¹^2*(-a^3*b*c*v₂ - a^3*b*v₁ + a^2*b^2*c*g*v₂ - a^2*b^2*c*v₂ + a^2*b^2*g*v₁ - a^2*b^2*v₁ - a^2*b*c*g*v₂ - a^2*b*c*v₂ + a^2*b*g*s*v₁*v₂*wy - a^2*b*g*v₁ - a^2*b*v₁ - a^2*g*wx - a*b^3*c*v₂ - a*b^3*v₁ - a*b^2*c*g*v₂ - a*b^2*c*v₂ + a*b^2*g*s*v₁*v₂*wy - a*b^2*g*v₁ - a*b^2*v₁ - a*b*c*g^2*v₂ - a*b*c*g*v₂ + a*b*g^2*s*v₁*v₂*wy - a*b*g^2*v₁ + a*b*g^2*wx + a*b*g*s*v₁*v₂*wy - a*b*g*v₁ - a*b*g*wx - a*g^2*wx - a*g*wx - b^2*g*wx - b*g^2*wx - b*g*wx - g^3*wx - g^2*wx)) * hwx
          + (a^2*b^3*(1 + a)⁻¹*(1 + b)⁻¹*(1 + g)⁻¹^2*s*v₁*v₂*(c*v₂ + v₁)*(a + b + g + 1)) * hwy
          + (-(1 + a)⁻¹*(1 + b)⁻¹*(1 + g)⁻¹*(g^2*(1 + g)⁻¹*wx^2 + 1)) * hC
          + (g^2*(1 + a)⁻¹*(1 + b)⁻¹*(1 + g)⁻¹^2*wx*wy) * hS
          + (C*b*g^2*(1 + b)⁻¹*(1 + g)⁻¹*wx^2 + C*b*(1 + b)⁻¹ + C*g^2*(1 + b)⁻¹*(1 + g)⁻¹*wx^2 + C*(1 + b)⁻¹ - S*b*g^2*(1 + b)⁻¹*(1 + g)⁻¹*wx*wy - S*g^2*(1 + b)⁻¹*(1 + g)⁻¹*wx*wy - a*b^2*c^2*(1 + b)⁻¹*v₂^2 - a*b*c*v₁*v₂ - a) * hia
          + (C*g^2*(1 + g)⁻¹*wx^2 + C - S*g^2*(1 + g)⁻¹*wx*wy - a^2*b*c*(1 + a)⁻¹*v₁*v₂ - a^2*(1 + a)⁻¹ - a*b*c*(1 + a)⁻¹*v₁*v₂ - a*(1 + a)⁻¹) * hib
          + (-(1 + a)⁻¹*(1 + b)⁻¹*(-C*a*b*g^2*(1 + g)⁻¹*wx^2 - C*a*b - C*a*g^2*(1 + g)⁻¹*wx^2 - C*a - C*b*g^2*(1 + g)⁻¹*wx^2 - C*b - C*g^2*(1 + g)⁻¹*wx^2 - C + S*a*b*g^2*(1 + g)⁻¹*wx*wy + S*a*g^2*(1 + g)⁻¹*wx*wy + S*b*g^2*(1 + g)⁻¹*wx*wy + S*g^2*(1 + g)⁻¹*wx*wy + a^3*b^3*c^3*(1 + g)⁻¹*v₁*v₂^3 + a^3*b^3*c^2*(1 + g)⁻¹*v₁^2*v₂^2 + a^3*b^3*c^2*(1 + g)⁻¹*v₂^2 + a^3*b^3*c*(1 + g)⁻¹*v₁*v₂ + a^3*b^2*c^2*(1 + g)⁻¹*v₁^2*v₂^2 + 2*a^3*b^2*c*(1 + g)⁻¹*v₁*v₂ + a^3*b^2*(1 + g)⁻¹ + a^3*b*c*(1 + g)⁻¹*v₁*v₂ + a^3*b*(1 + g)⁻¹ + a^2*b^3*c^3*(1 + g)⁻¹*v₁*v₂^3 + a^2*b^3*c^2*(1 + g)⁻¹*v₁^2*v₂^2 + a^2*b^3*c^2*(1 + g)⁻¹*v₂^2 + a^2*b^3*c*(1 + g)⁻¹*v₁*v₂ + a^2*b^2*c^2*(1 + g)⁻¹*v₂^2 + a^2*b^2*c^2*v₂^2 + 2*a^2*b^2*c*(1 + g)⁻¹*v₁*v₂ + a^2*b^2*c*v₁*v₂ + a^2*b^2*(1 + g)⁻¹ + a^2*b*c*(1 + g)⁻¹*v₁*v₂ + a^2*b*c*v₁*v₂ + a^2*b*(1 + g)⁻¹ + a^2*b + a^2 + a*b^2*c^2*(1 + g)⁻¹*v₂^2 + a*b^2*c^2*v₂^2 + a*b^2*c*v₁*v₂ - a*b^2*(1 + g)⁻¹ + a*b*c*v₁*v₂ - a*b*(1 + g)⁻¹ + a*b + a - b^2*(1 + g)⁻¹ - b*(1 + g)⁻¹)) * hig
    | linear_combination (b^2*(1 + a)⁻¹*(1 + b)⁻¹*(1 + g)⁻¹^2*(-a^2*b^2*c^3*v₁*v₂^3 - a^2*b^2*c^2*v₁^2*v₂^2 - a^2*b^2*c^2*v₂^2 - a^2*b^2*c*v₁*v₂ + a^2*b*c^3*v₁*v₂^3 + a^2*b*c^2*v₂^2 - a^2*b*c*v₁*v₂ - a^2*b + a^2*c^2*v₂^2 - a^2 + a*b^2*c^4*v₂^4 + a*b^2*c^3*v₁*v₂^3 + a*b^2*c^2*s^2*v₂^4 + a*b^2*c*s^2*v₁*v₂^3 - a*b^2*c*v₁*v₂ + a*b^2*s^2*v₂^2 - a*b^2 + a*b*c^2*v₂^2 - a*b*c*v₁*v₂ + a*b*s^2*v₂^2 - 2*a*b + 2*a*c^2*v₂^2 - a + b^2*c^2*v₂^2 + b^2*s^2*v₂^2 - b^2 + b*c^2*v₂^2 + b*s^2*v₂^2 - b)) * hrela
          + ((1 + a)⁻¹*(1 + b)⁻¹*(1 + g)⁻¹^2*(a + 1)*(a^2*b^2*c^4*v₂^2 + a^2*b^2*c^4 + 2*a^2*b^2*c^3*v₁*v₂ + a^2*b^2*c^2*s^2*v₂^2 + a^2*b^2*c^2*s^2 + 2*a^2*b^2*c*s^2*v₁*v₂ + a^2*b^2*s^2 + a^2*b*c^3*v₁*v₂ + a^2*b*c^2 + a^2*b*c*s^2*v₁*v₂ + a^2*b*s^2 - a^2*c^4 - a^2*c^2*s^2 + a^2*c^2 - a*b^2*c^4*v₂^2 - a*b^2*c^4 - a*b^2*c^3*v₁*v₂ - a*b^2*c^2*s^2*v₂^2 - a*b^2*c^2*s^2 + a*b^2*c^2 - a*b^2*c*s^2*v₁*v₂ + a*c^4 + a*c^2*s^2 - a*c^2 - b^2*c^2 - b^2*s^2 - b*c^2 - b*s^2)) * hrelb
          + (-(1 + a)⁻¹*(1 + b)⁻¹*(1 + g)⁻¹^2*(a + 1)*(b - 1)*(b + 1)*(a^2*b^2*c^2 + 2*a^2*b^2*c*v₁*v₂ + a^2*b^2 + a^2*b*c*v₁*v₂ + a^2*b - a^2*c^2 - a*b^2*c^2 - a*b^2*c*v₁*v₂ + a*c^2 - b^2 - b)) * hcs
          + (-(1 + a)⁻¹*(1 + b)⁻¹*(1 + g)⁻¹*(-a^3*b^3*c^2*(1 + g)⁻¹*v₁^2*v₂^2 + a^3*b^3*c^2*(1 + g)⁻¹*v₂^2 - a^3*b^3*c*(1 + g)⁻¹*v₁^3*v₂ + a^3*b^3*c*(1 + g)⁻¹*v₁*v₂ + a^3*b^2*c^2*(1 + g)⁻¹*v₁^2*v₂^2 - a^3*b^2*c^2*(1 + g)⁻¹*v₂^2 + a^3*b^2*c*(1 + g)⁻¹*s*v₁*v₂^2*wy + a^3*b^2*(1 + g)⁻¹*s*v₁^2*v₂*wy - a^3*b^2*(1 + g)⁻¹*v₁^2 + a^3*b^2*(1 + g)⁻¹ + a^3*b*c*(1 + g)⁻¹*v₁*v₂ - a^3*b*c*(1 + g)⁻¹*v₂*wx - a^3*b*(1 + g)⁻¹*v₁*wx + a^3*b*(1 + g)⁻¹ + a^2*b^3*c^3*(1 + g)⁻¹*v₁*v₂^3 + a^2*b^3*c^2*(1 + g)⁻¹*v₁^2*v₂^2 + a^2*b^3*c*(1 + g)⁻¹*s^2*v₁*v₂^3 + a^2*b^3*c*(1 + g)⁻¹*s*v₁*v₂^2*wy - a^2*b^3*c*(1 + g)⁻¹*v₁*v₂ + a^2*b^3*(1 + g)⁻¹*s^2*v₁^2*v₂^2 + a^2*b^3*(1 + g)⁻¹*s*v₁^2*v₂*wy - a^2*b^3*(1 + g)⁻¹*v₁^2 - a^2*b^2*c^2*g*(1 + g)⁻¹*v₂^2 + a^2*b^2*c^2*v₂^2 + a^2*b^2*c*g*(1 + g)⁻¹*s*v₁*v₂^2*wy - 2*a^2*b^2*c*g*(1 + g)⁻¹*v₁*v₂ + a^2*b^2*c*g*(1 + g)⁻¹*v₂*wx + a^2*b^2*c*(1 + g)⁻¹*s*v₁*v₂^2*wy - a^2*b^2*c*(1 + g)⁻¹*v₂*wx + a^2*b^2*c*v₁*v₂ + a^2*b^2*g*(1 + g)⁻¹*s*v₁^2*v₂*wy - a^2*b^2*g*(1 + g)⁻¹*v₁^2 + a^2*b^2*g*(1 + g)⁻¹*v₁*wx + a^2*b^2*(1 + g)⁻¹*s*v₁^2*v₂*wy - a^2*b^2*(1 + g)⁻¹*v₁^2 - a^2*b^2*(1 + g)⁻¹*v₁*wx + a^2*b^2*(1 + g)⁻¹ - a^2*b*c*g*(1 + g)⁻¹*v₂*wx + a^2*b*c*(1 + g)⁻¹*v₁*v₂ - a^2*b*c*(1 + g)⁻¹*v₂*wx + a^2*b*c*v₁*v₂ + a^2*b*g*(1 + g)⁻¹*s*v₁*v₂*wx*wy - a^2*b*g*(1 + g)⁻¹*v₁*wx - a^2*b*(1 + g)⁻¹*v₁*wx + a^2*b*(1 + g)⁻¹ + a^2*b - a^2*g*(1 + g)⁻¹*wx^2 + a^2 - a*b^3*c*(1 + g)⁻¹*v₂*wx - a*b^3*(1 + g)⁻¹*v₁*wx + a*b^2*c^2*(1 + g)⁻¹*v₂^2 + a*b^2*c^2*v₂^2 - a*b^2*c*g*(1 + g)⁻¹*v₂*wx - a*b^2*c*(1 + g)⁻¹*v₂*wx + a*b^2*c*v₁*v₂ + a*b^2*g*(1 + g)⁻¹*s*v₁*v₂*wx*wy - a*b^2*g*(1 + g)⁻¹*v₁*wx - a*b^2*(1 + g)⁻¹*v₁*wx - a*b^2*(1 + g)⁻¹ - a*b*c*g^2*(1 + g)⁻¹*v₂*wx - a*b*c*g*(1 + g)⁻¹*v₂*wx + a*b*g^2*(1 + g)⁻¹*s*v₁*v₂*wx*wy - a*b*g^2*(1 + g)⁻¹*v₁*wx + a*b*g^2*(1 + g)⁻¹*wx^2 + a*b*g*(1 + g)⁻¹*s*v₁*v₂*wx*wy - a*b*g*(1 + g)⁻¹*v₁*wx - a*b*g*(1 + g)⁻¹*wx^2 - a*b*(1 + g)⁻¹ + a*b - a*g^2*(1 + g)⁻¹*wx^2 - a*g*(1 + g)⁻¹*wx^2 - b^2*g*(1 + g)⁻¹*wx^2 - b^2*(1 + g)⁻¹ - b*g^2*(1 + g)⁻¹*wx^2 - b*g*(1 + g)⁻¹*wx^2 - b*(1 + g)⁻¹ - b - g^3*(1 + g)⁻¹*wx^2 - g^2*(1 + g)⁻¹*wx^2 - g - 1)) * hg
          + (-a*b*(1 + a)⁻¹*(1 + b)⁻¹*(1 + g)⁻¹^2*(-a^3*b*c*v₂ - a^3*b*v₁ + a^2*b^2*c*g*v₂ - a^2*b^2*c*v₂ + a^2*b^2*g*v₁ - a^2*b^2*v₁ - a^2*b*c*g*v₂ - a^2*b*c*v₂ + a^2*b*g*s*v₁*v₂*wy - a^2*b*g*v₁ - a^2*b*v₁ - a^2*g*wx - a*b^3*c*v₂ - a*b^3*v₁ - a*b^2*c*g*v₂ - a*b^2*c*v₂ + a*b^2*g*s*v₁*v₂*wy - a*b^2*g*v₁ - a*b^2*v₁ - a*b*c*g^2*v₂ - a*b*c*g*v₂ + a*b*g^2*s*v₁*v₂*wy - a*b*g^2*v₁ + a*b*g^2*wx + a*b*g*s*v₁*v₂*wy - a*b*g*v₁ - a*b*g*wx - a*g^2*wx - a*g*wx - b^2*g*wx - b*g^2*wx - b*g*wx - g^3*wx - g^2*wx)) * hwx
          + (-a^2*b^3*(1 + a)⁻¹*(1 + b)⁻¹*(1 + g)⁻¹^2*s*v₁*v₂*(c*v₂ + v₁)*(a + b + g + 1)) * hwy
          + ((1 + a)⁻¹*(1 + b)⁻¹*(1 + g)⁻¹*(g^2*(1 + g)⁻¹*wx^2 + 1)) * hC
          + (-g^2*(1 + a)⁻¹*(1 + b)⁻¹*(1 + g)⁻¹^2*wx*wy) * hS
          + (-C*b*g^2*(1 + b)⁻¹*(1 + g)⁻¹*wx^2 - C*b*(1 + b)⁻¹ - C*g^2*(1 + b)⁻¹*(1 + g)⁻¹*wx^2 - C*(1 + b)⁻¹ + S*b*g^2*(1 + b)⁻¹*(1 + g)⁻¹*wx*wy + S*g^2*(1 + b)⁻¹*(1 + g)⁻¹*wx*wy + a*b^2*c^2*(1 + b)⁻¹*v₂^2 + a*b*c*v₁*v₂ + a) * hia
          + (-C*g^2*(1 + g)⁻¹*wx^2 - C + S*g^2*(1 + g)⁻¹*wx*wy + a^2*b*c*(1 + a)⁻¹*v₁*v₂ + a^2*(1 + a)⁻¹ + a*b*c*(1 + a)⁻¹*v₁*v₂ + a*(1 + a)⁻¹) * hib
          + ((1 + a)⁻¹*(1 + b)⁻¹*(-C*a*b*g^2*(1 + g)⁻¹*wx^2 - C*a*b - C*a*g^2*(1 + g)⁻¹*wx^2 - C*a - C*b*g^2*(1 + g)⁻¹*wx^2 - C*b - C*g^2*(1 + g)⁻¹*wx^2 - C + S*a*b*g^2*(1 + g)⁻¹*wx*wy + S*a*g^2*(1 + g)⁻¹*wx*wy + S*b*g^2*(1 + g)⁻¹*wx*wy + S*g^2*(1 + g)⁻¹*wx*wy + a^3*b^3*c^3*(1 + g)⁻¹*v₁*v₂^3 + a^3*b^3*c^2*(1 + g)⁻¹*v₁^2*v₂^2 + a^3*b^3*c^2*(1 + g)⁻¹*v₂^2 + a^3*b^3*c*(1 + g)⁻¹*v₁*v₂ + a^3*b^2*c^2*(1 + g)⁻¹*v₁^2*v₂^2 + 2*a^3*b^2*c*(1 + g)⁻¹*v₁*v₂ + a^3*b^2*(1 + g)⁻¹ + a^3*b*c*(1 + g)⁻¹*v₁*v₂ + a^3*b*(1 + g)⁻¹ + a^2*b^3*c^3*(1 + g)⁻¹*v₁*v₂^3 + a^2*b^3*c^2*(1 + g)⁻¹*v₁^2*v₂^2 + a^2*b^3*c^2*(1 + g)⁻¹*v₂^2 + a^2*b^3*c*(1 + g)⁻¹*v₁*v₂ + a^2*b^2*c^2*(1 + g)⁻¹*v₂^2 + a^2*b^2*c^2*v₂^2 + 2*a^2*b^2*c*(1 + g)⁻¹*v₁*v₂ + a^2*b^2*c*v₁*v₂ + a^2*b^2*(1 + g)⁻¹ + a^2*b*c*(1 + g)⁻¹*v₁*v₂ + a^2*b*c*v₁*v₂ + a^2*b*(1 + g)⁻¹ + a^2*b + a^2 + a*b^2*c^2*(1 + g)⁻¹*v₂^2 + a*b^2*c^2*v₂^2 + a*b^2*c*v₁*v₂ - a*b^2*(1 + g)⁻¹ + a*b*c*v₁*v₂ - a*b*(1 + g)⁻¹ + a*b + a - b^2*(1 + g)⁻¹ - b*(1 + g)⁻¹)) * hig
  · first
    | linear_combination (-b^2*c*(1 + a)⁻¹*(1 + b)⁻¹*(1 + g)⁻¹^2*s*v₂^2*(-a*b^2*c*v₁*v₂ - a*b^2 + a*b*c*v₁*v₂ + a*b + a + b^2*c^2*v₂^2 + b^2*s^2*v₂^2 - b^2 + 2)) * hrela
          + (-(1 + a)⁻¹*(1 + b)⁻¹*(1 + g)⁻¹^2*s*(a + 1)*(a*b^2*c^3*v₂^2 + a*b^2*c^3 + a*b^2*c^2*v₁*v₂ + a*b^2*c*s^2*v₂^2 + a*b^2*c*s^2 - a*b^2*c + a*b^2*s^2*v₁*v₂ + a*b*c^2*v₁*v₂ + a*b*s^2*v₁*v₂ - a*c^3 - a*c*s^2 + a*c - b^2*c^3*v₂^2 - b^2*c^3 - b^2*c*s^2*v₂^2 - b^2*c*s^2 + b^2*c + c^3 + c*s^2 - c)) * hrelb
          + ((1 + a)⁻¹*(1 + b)⁻¹*(1 + g)⁻¹^2*s*(a + 1)*(b - 1)*(b + 1)^2*(a*b*c + a*b*v₁*v₂ - a*c - b*c + c)) * hcs
          + ((1 + a)⁻¹*(1 + b)⁻¹*(1 + g)⁻¹*(-a^3*b*c*(1 + g)⁻¹*v₂*wy - a^3*b*(1 + g)⁻¹*v₁*wy - a^2*b^3*c*(1 + g)⁻¹*s*v₁^2*v₂^2 + a^2*b^3*c*(1 + g)⁻¹*s*v₂^2 + a^2*b^2*c*g*(1 + g)⁻¹*v₂*wy + a^2*b^2*c*(1 + g)⁻¹*s*v₁^2*v₂^2 - a^2*b^2*c*(1 + g)⁻¹*s*v₂^2 - a^2*b^2*c*(1 + g)⁻¹*v₂*wy + a^2*b^2*g*(1 + g)⁻¹*v₁*wy + a^2*b^2*(1 + g)⁻¹*s^2*v₁*v₂^2*wy - a^2*b^2*(1 + g)⁻¹*v₁*wy - a^2*b*c*g*(1 + g)⁻¹*v₂*wy - a^2*b*c*(1 + g)⁻¹*v₂*wy + a^2*b*g*(1 + g)⁻¹*s*v₁*v₂*wy^2 - a^2*b*g*(1 + g)⁻¹*v₁*wy + a^2*b*(1 + g)⁻¹*s*v₁*v₂ - a^2*b*(1 + g)⁻¹*v₁*wy - a^2*g*(1 + g)⁻¹*wx*wy + a*b^3*c^2*(1 + g)⁻¹*s*v₁*v₂^3 - a*b^3*c*(1 + g)⁻¹*v₂*wy + a*b^3*(1 + g)⁻¹*s^3*v₁*v₂^3 + a*b^3*(1 + g)⁻¹*s^2*v₁*v₂^2*wy - a*b^3*(1 + g)⁻¹*s*v₁*v₂ - a*b^3*(1 + g)⁻¹*v₁*wy - a*b^2*c*g*(1 + g)⁻¹*s*v₂^2 - a*b^2*c*g*(1 + g)⁻¹*v₂*wy - a*b^2*c*(1 + g)⁻¹*v₂*wy + a*b^2*c*s*v₂^2 + a*b^2*g*(1 + g)⁻¹*s^2*v₁*v₂^2*wy + a*b^2*g*(1 + g)⁻¹*s*v₁*v₂*wy^2 - a*b^2*g*(1 + g)⁻¹*s*v₁*v₂ - a*b^2*g*(1 + g)⁻¹*v₁*wy + a*b^2*(1 + g)⁻¹*s^2*v₁*v₂^2*wy - a*b^2*(1 + g)⁻¹*v₁*wy - a*b*c*g^2*(1 + g)⁻¹*v₂*wy - a*b*c*g*(1 + g)⁻¹*v₂*wy + a*b*g^2*(1 + g)⁻¹*s*v₁*v₂*wy^2 - a*b*g^2*(1 + g)⁻¹*v₁*wy + a*b*g^2*(1 + g)⁻¹*wx*wy + a*b*g*(1 + g)⁻¹*s*v₁*v₂*wy^2 - a*b*g*(1 + g)⁻¹*v₁*wy - a*b*g*(1 + g)⁻¹*wx*wy + a*b*(1 + g)⁻¹*s*v₁*v₂ + a*b*s*v₁*v₂ - a*g^2*(1 + g)⁻¹*wx*wy - a*g*(1 + g)⁻¹*wx*wy + b^2*c*(1 + g)⁻¹*s*v₂^2 + b^2*c*s*v₂^2 - b^2*g*(1 + g)⁻¹*wx*wy - b*g^2*(1 + g)⁻¹*wx*wy - b*g*(1 + g)⁻¹*wx*wy - g^3*(1 + g)⁻¹*wx*wy - g^2*(1 + g)⁻¹*wx*wy)) * hg
          + (-a*b*g*(1 + a)⁻¹*(1 + b)⁻¹*(1 + g)⁻¹^2*wy*(a^2 - a*b*g + a*b + a*g + a + b^2 + b*g + b + g^2 + g)) * hwx
          + (a*b^2*(1 + a)⁻¹*(1 + b)⁻¹*(1 + g)⁻¹^2*(-a^2*c*v₂ - a^2*v₁ + a*b*c*g*v₂ - a*b*c*v₂ + a*b*g*v₁ + a*b*s^2*v₁*v₂^2 - a*b*v₁ - a*c*g*v₂ - a*c*v₂ + a*g*s*v₁*v₂*wy - a*g*v₁ - a*v₁ - b^2*c*v₂ + b^2*s^2*v₁*v₂^2 - b^2*v₁ - b*c*g*v₂ - b*c*v₂ + b*g*s^2*v₁*v₂^2 + b*g*s*v₁*v₂*wy - b*g*v₁ + b*s^2*v₁*v₂^2 - b*v₁ - c*g^2*v₂ - c*g*v₂ + g^2*s*v₁*v₂*wy - g^2*v₁ + g*s*v₁*v₂*wy - g*v₁)) * hwy
          + (-g^2*(1 + a)⁻¹*(1 + b)⁻¹*(1 + g)⁻¹^2*wx*wy) * hC
          + ((1 + a)⁻¹*(1 + b)⁻¹*(1 + g)⁻¹*(g^2*(1 + g)⁻¹*wy^2 + 1)) * hS
          + (-(1 + b)⁻¹*(-C*b*g^2*(1 + g)⁻¹*wx*wy - C*g^2*(1 + g)⁻¹*wx*wy + S*b*g^2*(1 + g)⁻¹*wy^2 + S*b + S*g^2*(1 + g)⁻¹*wy^2 + S + b^2*c*s*v₂^2)) * hia
          + (C*g^2*(1 + g)⁻¹*wx*wy - S*g^2*(1 + g)⁻¹*wy^2 - S) * hib
          + (-(1 + a)⁻¹*(1 + b)⁻¹*(-C*a*b*g^2*(1 + g)⁻¹*wx*wy - C*a*g^2*(1 + g)⁻¹*wx*wy - C*b*g^2*(1 + g)⁻¹*wx*wy - C*g^2*(1 + g)⁻¹*wx*wy + S*a*b*g^2*(1 + g)⁻¹*wy^2 + S*a*b + S*a*g^2*(1 + g)⁻¹*wy^2 + S*a + S*b*g^2*(1 + g)⁻¹*wy^2 + S*b + S*g^2*(1 + g)⁻¹*wy^2 + S + a^2*b^3*c^2*(1 + g)⁻¹*s*v₁*v₂^3 + a^2*b^3*c*(1 + g)⁻¹*s*v₂^2 + a^2*b^2*c*(1 + g)⁻¹*s*v₁^2*v₂^2 + a^2*b^2*(1 + g)⁻¹*s*v₁*v₂ + a^2*b*(1 + g)⁻¹*s*v₁*v₂ + a*b^3*c^2*(1 + g)⁻¹*s*v₁*v₂^3 + a*b^3*c*(1 + g)⁻¹*s*v₂^2 + a*b^2*c*(1 + g)⁻¹*s*v₂^2 + a*b^2*c*s*v₂^2 + a*b^2*(1 + g)⁻¹*s*v₁*v₂ + a*b*(1 + g)⁻¹*s*v₁*v₂ + b^2*c*(1 + g)⁻¹*s*v₂^2 + b^2*c*s*v₂^2)) * hig
    | linear_combination (b^2*c*(1 + a)⁻¹*(1 + b)⁻¹*(1 + g)⁻¹^2*s*v₂^2*(-a*b^2*c*v₁*v₂ - a*b^2 + a*b*c*v₁*v₂ + a*b + a + b^2*c^2*v₂^2 + b^2*s^2*v₂^2 - b^2 + 2)) * hrela
          + ((1 + a)⁻¹*(1 + b)⁻¹*(1 + g)⁻¹^2*s*(a + 1)*(a*b^2*c^3*v₂^2 + a*b^2*c^3 + a*b^2*c^2*v₁*v₂ + a*b^2*c*s^2*v₂^2 + a*b^2*c*s^2 - a*b^2*c + a*b^2*s^2*v₁*v₂ + a*b*c^2*v₁*v₂ + a*b*s^2*v₁*v₂ - a*c^3 - a*c*s^2 + a*c - b^2*c^3*v₂^2 - b^2*c^3 - b^2*c*s^2*v₂^2 - b^2*c*s^2 + b^2*c + c^3 + c*s^2 - c)) * hrelb
          + (-(1 + a)⁻¹*(1 + b)⁻¹*(1 + g)⁻¹^2*s*(a + 1)*(b - 1)*(b + 1)^2*(a*b*c + a*b*v₁*v₂ - a*c - b*c + c)) * hcs
          + (-(1 + a)⁻¹*(1 + b)⁻¹*(1 + g)⁻¹*(-a^3*b*c*(1 + g)⁻¹*v₂*wy - a^3*b*(1 + g)⁻¹*v₁*wy - a^2*b^3*c*(1 + g)⁻¹*s*v₁^2*v₂^2 + a^2*b^3*c*(1 + g)⁻¹*s*v₂^2 + a^2*b^2*c*g*(1 + g)⁻¹*v₂*wy + a^2*b^2*c*(1 + g)⁻¹*s*v₁^2*v₂^2 - a^2*b^2*c*(1 + g)⁻¹*s*v₂^2 - a^2*b^2*c*(1 + g)⁻¹*v₂*wy + a^2*b^2*g*(1 + g)⁻¹*v₁*wy + a^2*b^2*(1 + g)⁻¹*s^2*v₁*v₂^2*wy - a^2*b^2*(1 + g)⁻¹*v₁*wy - a^2*b*c*g*(1 + g)⁻¹*v₂*wy - a^2*b*c*(1 + g)⁻¹*v₂*wy + a^2*b*g*(1 + g)⁻¹*s*v₁*v₂*wy^2 - a^2*b*g*(1 + g)⁻¹*v₁*wy + a^2*b*(1 + g)⁻¹*s*v₁*v₂ - a^2*b*(1 + g)⁻¹*v₁*wy - a^2*g*(1 + g)⁻¹*wx*wy + a*b^3*c^2*(1 + g)⁻¹*s*v₁*v₂^3 - a*b^3*c*(1 + g)⁻¹*v₂*wy + a*b^3*(1 + g)⁻¹*s^3*v₁*v₂^3 + a*b^3*(1 + g)⁻¹*s^2*v₁*v₂^2*wy - a*b^3*(1 + g)⁻¹*s*v₁*v₂ - a*b^3*(1 + g)⁻¹*v₁*wy - a*b^2*c*g*(1 + g)⁻¹*s*v₂^2 - a*b^2*c*g*(1 + g)⁻¹*v₂*wy - a*b^2*c*(1 + g)⁻¹*v₂*wy + a*b^2*c*s*v₂^2 + a*b^2*g*(1 + g)⁻¹*s^2*v₁*v₂^2*wy + a*b^2*g*(1 + g)⁻¹*s*v₁*v₂*wy^2 - a*b^2*g*(1 + g)⁻¹*s*v₁*v₂ - a*b^2*g*(1 + g)⁻¹*v₁*wy + a*b^2*(1 + g)⁻¹*s^2*v₁*v₂^2*wy - a*b^2*(1 + g)⁻¹*v₁*wy - a*b*c*g^2*(1 + g)⁻¹*v₂*wy - a*b*c*g*(1 + g)⁻¹*v₂*wy + a*b*g^2*(1 + g)⁻¹*s*v₁*v₂*wy^2 - a*b*g^2*(1 + g)⁻¹*v₁*wy + a*b*g^2*(1 + g)⁻¹*wx*wy + a*b*g*(1 + g)⁻¹*s*v₁*v₂*wy^2 - a*b*g*(1 + g)⁻¹*v₁*wy - a*b*g*(1 + g)⁻¹*wx*wy + a*b*(1 + g)⁻¹*s*v₁*v₂ + a*b*s*v₁*v₂ - a*g^2*(1 + g)⁻¹*wx*wy - a*g*(1 + g)⁻¹*wx*wy + b^2*c*(1 + g)⁻¹*s*v₂^2 + b^2*c*s*v₂^2 - b^2*g*(1 + g)⁻¹*wx*wy - b*g^2*(1 + g)⁻¹*wx*wy - b*g*(1 + g)⁻¹*wx*wy - g^3*(1 + g)⁻¹*wx*wy - g^2*(1 + g)⁻¹*wx*wy)) * hg
          + (a*b*g*(1 + a)⁻¹*(1 + b)⁻¹*(1 + g)⁻¹^2*wy*(a^2 - a*b*g + a*b + a*g + a + b^2 + b*g + b + g^2 + g)) * hwx
          + (-a*b^2*(1 + a)⁻¹*(1 + b)⁻¹*(1 + g)⁻¹^2*(-a^2*c*v₂ - a^2*v₁ + a*b*c*g*v₂ - a*b*c*v₂ + a*b*g*v₁ + a*b*s^2*v₁*v₂^2 - a*b*v₁ - a*c*g*v₂ - a*c*v₂ + a*g*s*v₁*v₂*wy - a*g*v₁ - a*v₁ - b^2*c*v₂ + b^2*s^2*v₁*v₂^2 - b^2*v₁ - b*c*g*v₂ - b*c*v₂ + b*g*s^2*v₁*v₂^2 + b*g*s*v₁*v₂*wy - b*g*v₁ + b*s^2*v₁*v₂^2 - b*v₁ - c*g^2*v₂ - c*g*v₂ + g^2*s*v₁*v₂*wy - g^2*v₁ + g*s*v₁*v₂*wy - g*v₁)) * hwy
          + (g^2*(1 + a)⁻¹*(1 + b)⁻¹*(1 + g)⁻¹^2*wx*wy) * hC
          + (-(1 + a)⁻¹*(1 + b)⁻¹*(1 + g)⁻¹*(g^2*(1 + g)⁻¹*wy^2 + 1)) * hS
          + ((1 + b)⁻¹*(-C*b*g^2*(1 + g)⁻¹*wx*wy - C*g^2*(1 + g)⁻¹*wx*wy + S*b*g^2*(1 + g)⁻¹*wy^2 + S*b + S*g^2*(1 + g)⁻¹*wy^2 + S + b^2*c*s*v₂^2)) * hia
          + (-C*g^2*(1 + g)⁻¹*wx*wy + S*g^2*(1 + g)⁻¹*wy^2 + S) * hib
          + ((1 + a)⁻¹*(1 + b)⁻¹*(-C*a*b*g^2*(1 + g)⁻¹*wx*wy - C*a*g^2*(1 + g)⁻¹*wx*wy - C*b*g^2*(1 + g)⁻¹*wx*wy - C*g^2*(1 + g)⁻¹*wx*wy + S*a*b*g^2*(1 + g)⁻¹*wy^2 + S*a*b + S*a*g^2*(1 + g)⁻¹*wy^2 + S*a + S*b*g^2*(1 + g)⁻¹*wy^2 + S*b + S*g^2*(1 + g)⁻¹*wy^2 + S + a^2*b^3*c^2*(1 + g)⁻¹*s*v₁*v₂^3 + a^2*b^3*c*(1 + g)⁻¹*s*v₂^2 + a^2*b^2*c*(1 + g)⁻¹*s*v₁^2*v₂^2 + a^2*b^2*(1 + g)⁻¹*s*v₁*v₂ + a^2*b*(1 + g)⁻¹*s*v₁*v₂ + a*b^3*c^2*(1 + g)⁻¹*s*v₁*v₂^3 + a*b^3*c*(1 + g)⁻¹*s*v₂^2 + a*b^2*c*(1 + g)⁻¹*s*v₂^2 + a*b^2*c*s*v₂^2 + a*b^2*(1 + g)⁻¹*s*v₁*v₂ + a*b*(1 + g)⁻¹*s*v₁*v₂ + b^2*c*(1 + g)⁻¹*s*v₂^2 + b^2*c*s*v₂^2)) * hig
  · first
    | linear_combination (-b^2*(1 + a)⁻¹*(1 + b)⁻¹*(1 + g)⁻¹*s*v₂*(a*b*c*v₁*v₂ + a*b + a + b + 1)) * hrela
          + ((1 + a)⁻¹*(1 + b)⁻¹*(1 + g)⁻¹*(a^2*b^2*s*v₁^2*v₂ - a^2*b^2*s*v₂ + a^2*b*s*v₁*v₂*wx - a^2*b*s*v₂ + a^2*wy + a*b^2*s*v₁*v₂*wx - a*b^2*s*v₂ + a*b*g*s*v₁*v₂*wx - a*b*g*wy + a*b*s*v₁*v₂*wx + a*b*wy + a*g*wy + a*wy + b^2*s*v₂ + b^2*wy + b*g*s*v₂ + b*g*wy + b*s*v₂ + b*wy + g^2*wy + g*wy)) * hg
          + (a^2*b^2*(1 + a)⁻¹*(1 + b)⁻¹*(1 + g)⁻¹*s*v₁*v₂*(a + b + g + 1)) * hwx
          + (b*(1 + a)⁻¹*(1 + b)⁻¹*(1 + g)⁻¹*(a^2 - a*b*g + a*b + a*g + a + b^2 + b*g + b + g^2 + g)) * hwy
          + (g*(1 + a)⁻¹*(1 + b)⁻¹*(1 + g)⁻¹*wy) * hC
          + (g*(1 + a)⁻¹*(1 + b)⁻¹*(1 + g)⁻¹*wx) * hS
          + (-C*b*g*(1 + b)⁻¹*wy - C*g*(1 + b)⁻¹*wy - S*b*g*(1 + b)⁻¹*wx - S*g*(1 + b)⁻¹*wx + a*b^2*c*(1 + b)⁻¹*s*v₁*v₂^2 + a*b*s*v₂) * hia
          + (-C*g*wy - S*g*wx + a^2*b*(1 + a)⁻¹*s*v₂ + a*b*(1 + a)⁻¹*s*v₂) * hib
          + ((1 + a)⁻¹*(1 + b)⁻¹*(a + 1)*(-C*b*g*wy - C*g*wy - S*b*g*wx - S*g*wx + a*b^2*c*s*v₁*v₂^2 + a*b^2*s*v₂ + a*b*s*v₂)) * hig
    | linear_combination (b^2*(1 + a)⁻¹*(1 + b)⁻¹*(1 + g)⁻¹*s*v₂*(a*b*c*v₁*v₂ + a*b + a + b + 1)) * hrela
          + (-(1 + a)⁻¹*(1 + b)⁻¹*(1 + g)⁻¹*(a^2*b^2*s*v₁^2*v₂ - a^2*b^2*s*v₂ + a^2*b*s*v₁*v₂*wx - a^2*b*s*v₂ + a^2*wy + a*b^2*s*v₁*v₂*wx - a*b^2*s*v₂ + a*b*g*s*v₁*v₂*wx - a*b*g*wy + a*b*s*v₁*v₂*wx + a*b*wy + a*g*wy + a*wy + b^2*s*v₂ + b^2*wy + b*g*s*v₂ + b*g*wy + b*s*v₂ + b*wy + g^2*wy + g*wy)) * hg
          + (-a^2*b^2*(1 + a)⁻¹*(1 + b)⁻¹*(1 + g)⁻¹*s*v₁*v₂*(a + b + g + 1)) * hwx
          + (-b*(1 + a)⁻¹*(1 + b)⁻¹*(1 + g)⁻¹*(a^2 - a*b*g + a*b + a*g + a + b^2 + b*g + b + g^2 + g)) * hwy
          + (-g*(1 + a)⁻¹*(1 + b)⁻¹*(1 + g)⁻¹*wy) * hC
          + (-g*(1 + a)⁻¹*(1 + b)⁻¹*(1 + g)⁻¹*wx) * hS
          + (C*b*g*(1 + b)⁻¹*wy + C*g*(1 + b)⁻¹*wy + S*b*g*(1 + b)⁻¹*wx + S*g*(1 + b)⁻¹*wx - a*b^2*c*(1 + b)⁻¹*s*v₁*v₂^2 - a*b*s*v₂) * hia
          + (C*g*wy + S*g*wx - a^2*b*(1 + a)⁻¹*s*v₂ - a*b*(1 + a)⁻¹*s*v₂) * hib
          + (-(1 + a)⁻¹*(1 + b)⁻¹*(a + 1)*(-C*b*g*wy - C*g*wy - S*b*g*wx - S*g*wx + a*b^2*c*s*v₁*v₂^2 + a*b^2*s*v₂ + a*b*s*v₂)) * hig
  · first
    | linear_combination (a*b^2*(1 + a)⁻¹*(1 + b)⁻¹*(1 + g)⁻¹^2*s*v₂*(a*b^2*c^2*v₁*v₂^2 + a*b^2*c*v₁^2*v₂ + a*b^2*c*v₂ + a*b^2*v₁ - a*b*c^2*v₁*v₂^2 + a*b*v₁ + b^2*c*v₂ + b^2*v₁ + b*c*v₂ + b*v₁ - c*v₂)) * hrela
          + (-(1 + a)⁻¹*(1 + b)⁻¹*(1 + g)⁻¹*(a^3*b^3*c*(1 + g)⁻¹*s*v₁^2*v₂^2 - a^3*b^3*c*(1 + g)⁻¹*s*v₂^2 + a^3*b^3*(1 + g)⁻¹*s*v₁^3*v₂ - a^3*b^3*(1 + g)⁻¹*s*v₁*v₂ - a^3*b^2*c*(1 + g)⁻¹*s*v₁^2*v₂^2 + a^3*b^2*c*(1 + g)⁻¹*s*v₁*v₂^2*wx + a^3*b^2*(1 + g)⁻¹*s*v₁^2*v₂*wx - a^3*b^2*(1 + g)⁻¹*s*v₁*v₂ + a^3*b*c*(1 + g)⁻¹*v₂*wy + a^3*b*(1 + g)⁻¹*v₁*wy + a^2*b^3*c*(1 + g)⁻¹*s*v₁*v₂^2*wx - a^2*b^3*c*(1 + g)⁻¹*s*v₂^2 + a^2*b^3*(1 + g)⁻¹*s*v₁^2*v₂*wx - a^2*b^3*(1 + g)⁻¹*s*v₁*v₂ + a^2*b^2*c*g*(1 + g)⁻¹*s*v₁*v₂^2*wx - a^2*b^2*c*g*(1 + g)⁻¹*v₂*wy + a^2*b^2*c*(1 + g)⁻¹*s*v₁*v₂^2*wx + a^2*b^2*c*(1 + g)⁻¹*v₂*wy - a^2*b^2*c*s*v₂^2 + a^2*b^2*g*(1 + g)⁻¹*s*v₁^2*v₂*wx - a^2*b^2*g*(1 + g)⁻¹*v₁*wy + a^2*b^2*(1 + g)⁻¹*s*v₁^2*v₂*wx + a^2*b^2*(1 + g)⁻¹*v₁*wy - a^2*b^2*s*v₁*v₂ + a^2*b*c*g*(1 + g)⁻¹*v₂*wy + a^2*b*c*(1 + g)⁻¹*v₂*wy + a^2*b*g*(1 + g)⁻¹*s*v₁*v₂*wx^2 + a^2*b*g*(1 + g)⁻¹*v₁*wy + a^2*b*(1 + g)⁻¹*v₁*wy - a^2*b*s*v₁*v₂ + a^2*g*(1 + g)⁻¹*wx*wy + a*b^3*c*(1 + g)⁻¹*s*v₂^2 + a*b^3*c*(1 + g)⁻¹*v₂*wy + a*b^3*(1 + g)⁻¹*s*v₁*v₂ + a*b^3*(1 + g)⁻¹*v₁*wy + a*b^2*c*g*(1 + g)⁻¹*s*v₂^2 + a*b^2*c*g*(1 + g)⁻¹*v₂*wy + a*b^2*c*(1 + g)⁻¹*v₂*wy - a*b^2*c*s*v₂^2 + a*b^2*g*(1 + g)⁻¹*s*v₁*v₂*wx^2 + a*b^2*g*(1 + g)⁻¹*s*v₁*v₂ + a*b^2*g*(1 + g)⁻¹*v₁*wy + a*b^2*(1 + g)⁻¹*s*v₁*v₂ + a*b^2*(1 + g)⁻¹*v₁*wy - a*b^2*s*v₁*v₂ + a*b*c*g^2*(1 + g)⁻¹*v₂*wy + a*b*c*g*(1 + g)⁻¹*v₂*wy + a*b*g^2*(1 + g)⁻¹*s*v₁*v₂*wx^2 + a*b*g^2*(1 + g)⁻¹*v₁*wy - a*b*g^2*(1 + g)⁻¹*wx*wy + a*b*g*(1 + g)⁻¹*s*v₁*v₂*wx^2 + a*b*g*(1 + g)⁻¹*v₁*wy + a*b*g*(1 + g)⁻¹*wx*wy + a*g^2*(1 + g)⁻¹*wx*wy + a*g*(1 + g)⁻¹*wx*wy + b^2*g*(1 + g)⁻¹*wx*wy + b*g^2*(1 + g)⁻¹*wx*wy + b*g*(1 + g)⁻¹*wx*wy + g^3*(1 + g)⁻¹*wx*wy + g^2*(1 + g)⁻¹*wx*wy)) * hg
          + (-a*b*(1 + a)⁻¹*(1 + b)⁻¹*(1 + g)⁻¹^2*(a^3*b^2*c*s*v₁*v₂^2 + a^3*b^2*s*v₁^2*v₂ + a^2*b^3*c*s*v₁*v₂^2 + a^2*b^3*s*v₁^2*v₂ + a^2*b^2*c*g*s*v₁*v₂^2 + a^2*b^2*c*s*v₁*v₂^2 + a^2*b^2*g*s*v₁^2*v₂ + a^2*b^2*s*v₁^2*v₂ + a^2*b*g*s*v₁*v₂*wx + a^2*g*wy + a*b^2*g*s*v₁*v₂*wx + a*b*g^2*s*v₁*v₂*wx - a*b*g^2*wy + a*b*g*s*v₁*v₂*wx + a*b*g*wy + a*g^2*wy + a*g*wy + b^2*g*wy + b*g^2*wy + b*g*wy + g^3*wy + g^2*wy)) * hwx
          + (-a*b^2*(1 + a)⁻¹*(1 + b)⁻¹*(1 + g)⁻¹^2*(c*v₂ + v₁)*(a^2 - a*b*g + a*b + a*g + a + b^2 + b*g + b + g^2 + g)) * hwy
          + (-g^2*(1 + a)⁻¹*(1 + b)⁻¹*(1 + g)⁻¹^2*wx*wy) * hC
          + (-(1 + a)⁻¹*(1 + b)⁻¹*(1 + g)⁻¹*(g^2*(1 + g)⁻¹*wx^2 + 1)) * hS
          + (C*b*g^2*(1 + b)⁻¹*(1 + g)⁻¹*wx*wy + C*g^2*(1 + b)⁻¹*(1 + g)⁻¹*wx*wy + S*b*g^2*(1 + b)⁻¹*(1 + g)⁻¹*wx^2 + S*b*(1 + b)⁻¹ + S*g^2*(1 + b)⁻¹*(1 + g)⁻¹*wx^2 + S*(1 + b)⁻¹ - a*b^2*c*(1 + b)⁻¹*s*v₂^2 - a*b*s*v₁*v₂) * hia
          + (C*g^2*(1 + g)⁻¹*wx*wy + S*g^2*(1 + g)⁻¹*wx^2 + S - a^2*b*(1 + a)⁻¹*s*v₁*v₂ - a*b*(1 + a)⁻¹*s*v₁*v₂) * hib
          + (-(1 + a)⁻¹*(1 + b)⁻¹*(-C*a*b*g^2*(1 + g)⁻¹*wx*wy - C*a*g^2*(1 + g)⁻¹*wx*wy - C*b*g^2*(1 + g)⁻¹*wx*wy - C*g^2*(1 + g)⁻¹*wx*wy - S*a*b*g^2*(1 + g)⁻¹*wx^2 - S*a*b - S*a*g^2*(1 + g)⁻¹*wx^2 - S*a - S*b*g^2*(1 + g)⁻¹*wx^2 - S*b - S*g^2*(1 + g)⁻¹*wx^2 - S + a^3*b^3*c^2*(1 + g)⁻¹*s*v₁*v₂^3 + a^3*b^3*c*(1 + g)⁻¹*s*v₁^2*v₂^2 + a^3*b^3*c*(1 + g)⁻¹*s*v₂^2 + a^3*b^3*(1 + g)⁻¹*s*v₁*v₂ + a^3*b^2*c*(1 + g)⁻¹*s*v₁^2*v₂^2 + a^3*b^2*(1 + g)⁻¹*s*v₁*v₂ + a^2*b^3*c^2*(1 + g)⁻¹*s*v₁*v₂^3 + a^2*b^3*c*(1 + g)⁻¹*s*v₁^2*v₂^2 + a^2*b^3*c*(1 + g)⁻¹*s*v₂^2 + a^2*b^3*(1 + g)⁻¹*s*v₁*v₂ + a^2*b^2*c*(1 + g)⁻¹*s*v₂^2 + a^2*b^2*c*s*v₂^2 + a^2*b^2*(1 + g)⁻¹*s*v₁*v₂ + a^2*b^2*s*v₁*v₂ + a^2*b*s*v₁*v₂ + a*b^2*c*(1 + g)⁻¹*s*v₂^2 + a*b^2*c*s*v₂^2 + a*b^2*s*v₁*v₂ + a*b*s*v₁*v₂)) * hig
    | linear_combination (-a*b^2*(1 + a)⁻¹*(1 + b)⁻¹*(1 + g)⁻¹^2*s*v₂*(a*b^2*c^2*v₁*v₂^2 + a*b^2*c*v₁^2*v₂ + a*b^2*c*v₂ + a*b^2*v₁ - a*b*c^2*v₁*v₂^2 + a*b*v₁ + b^2*c*v₂ + b^2*v₁ + b*c*v₂ + b*v₁ - c*v₂)) * hrela
          + ((1 + a)⁻¹*(1 + b)⁻¹*(1 + g)⁻¹*(a^3*b^3*c*(1 + g)⁻¹*s*v₁^2*v₂^2 - a^3*b^3*c*(1 + g)⁻¹*s*v₂^2 + a^3*b^3*(1 + g)⁻¹*s*v₁^3*v₂ - a^3*b^3*(1 + g)⁻¹*s*v₁*v₂ - a^3*b^2*c*(1 + g)⁻¹*s*v₁^2*v₂^2 + a^3*b^2*c*(1 + g)⁻¹*s*v₁*v₂^2*wx + a^3*b^2*(1 + g)⁻¹*s*v₁^2*v₂*wx - a^3*b^2*(1 + g)⁻¹*s*v₁*v₂ + a^3*b*c*(1 + g)⁻¹*v₂*wy + a^3*b*(1 + g)⁻¹*v₁*wy + a^2*b^3*c*(1 + g)⁻¹*s*v₁*v₂^2*wx - a^2*b^3*c*(1 + g)⁻¹*s*v₂^2 + a^2*b^3*(1 + g)⁻¹*s*v₁^2*v₂*wx - a^2*b^3*(1 + g)⁻¹*s*v₁*v₂ + a^2*b^2*c*g*(1 + g)⁻¹*s*v₁*v₂^2*wx - a^2*b^2*c*g*(1 + g)⁻¹*v₂*wy + a^2*b^2*c*(1 + g)⁻¹*s*v₁*v₂^2*wx + a^2*b^2*c*(1 + g)⁻¹*v₂*wy - a^2*b^2*c*s*v₂^2 + a^2*b^2*g*(1 + g)⁻¹*s*v₁^2*v₂*wx - a^2*b^2*g*(1 + g)⁻¹*v₁*wy + a^2*b^2*(1 + g)⁻¹*s*v₁^2*v₂*wx + a^2*b^2*(1 + g)⁻¹*v₁*wy - a^2*b^2*s*v₁*v₂ + a^2*b*c*g*(1 + g)⁻¹*v₂*wy + a^2*b*c*(1 + g)⁻¹*v₂*wy + a^2*b*g*(1 + g)⁻¹*s*v₁*v₂*wx^2 + a^2*b*g*(1 + g)⁻¹*v₁*wy + a^2*b*(1 + g)⁻¹*v₁*wy - a^2*b*s*v₁*v₂ + a^2*g*(1 + g)⁻¹*wx*wy + a*b^3*c*(1 + g)⁻¹*s*v₂^2 + a*b^3*c*(1 + g)⁻¹*v₂*wy + a*b^3*(1 + g)⁻¹*s*v₁*v₂ + a*b^3*(1 + g)⁻¹*v₁*wy + a*b^2*c*g*(1 + g)⁻¹*s*v₂^2 + a*b^2*c*g*(1 + g)⁻¹*v₂*wy + a*b^2*c*(1 + g)⁻¹*v₂*wy - a*b^2*c*s*v₂^2 + a*b^2*g*(1 + g)⁻¹*s*v₁*v₂*wx^2 + a*b^2*g*(1 + g)⁻¹*s*v₁*v₂ + a*b^2*g*(1 + g)⁻¹*v₁*wy + a*b^2*(1 + g)⁻¹*s*v₁*v₂ + a*b^2*(1 + g)⁻¹*v₁*wy - a*b^2*s*v₁*v₂ + a*b*c*g^2*(1 + g)⁻¹*v₂*wy + a*b*c*g*(1 + g)⁻¹*v₂*wy + a*b*g^2*(1 + g)⁻¹*s*v₁*v₂*wx^2 + a*b*g^2*(1 + g)⁻¹*v₁*wy - a*b*g^2*(1 + g)⁻¹*wx*wy + a*b*g*(1 + g)⁻¹*s*v₁*v₂*wx^2 + a*b*g*(1 + g)⁻¹*v₁*wy + a*b*g*(1 + g)⁻¹*wx*wy + a*g^2*(1 + g)⁻¹*wx*wy + a*g*(1 + g)⁻¹*wx*wy + b^2*g*(1 + g)⁻¹*wx*wy + b*g^2*(1 + g)⁻¹*wx*wy + b*g*(1 + g)⁻¹*wx*wy + g^3*(1 + g)⁻¹*wx*wy + g^2*(1 + g)⁻¹*wx*wy)) * hg
          + (a*b*(1 + a)⁻¹*(1 + b)⁻¹*(1 + g)⁻¹^2*(a^3*b^2*c*s*v₁*v₂^2 + a^3*b^2*s*v₁^2*v₂ + a^2*b^3*c*s*v₁*v₂^2 + a^2*b^3*s*v₁^2*v₂ + a^2*b^2*c*g*s*v₁*v₂^2 + a^2*b^2*c*s*v₁*v₂^2 + a^2*b^2*g*s*v₁^2*v₂ + a^2*b^2*s*v₁^2*v₂ + a^2*b*g*s*v₁*v₂*wx + a^2*g*wy + a*b^2*g*s*v₁*v₂*wx + a*b*g^2*s*v₁*v₂*wx - a*b*g^2*wy + a*b*g*s*v₁*v₂*wx + a*b*g*wy + a*g^2*wy + a*g*wy + b^2*g*wy + b*g^2*wy + b*g*wy + g^3*wy + g^2*wy)) * hwx
          + (a*b^2*(1 + a)⁻¹*(1 + b)⁻¹*(1 + g)⁻¹^2*(c*v₂ + v₁)*(a^2 - a*b*g + a*b + a*g + a + b^2 + b*g + b + g^2 + g)) * hwy
          + (g^2*(1 + a)⁻¹*(1 + b)⁻¹*(1 + g)⁻¹^2*wx*wy) * hC
          + ((1 + a)⁻¹*(1 + b)⁻¹*(1 + g)⁻¹*(g^2*(1 + g)⁻¹*wx^2 + 1)) * hS
          + (-C*b*g^2*(1 + b)⁻¹*(1 + g)⁻¹*wx*wy - C*g^2*(1 + b)⁻¹*(1 + g)⁻¹*wx*wy - S*b*g^2*(1 + b)⁻¹*(1 + g)⁻¹*wx^2 - S*b*(1 + b)⁻¹ - S*g^2*(1 + b)⁻¹*(1 + g)⁻¹*wx^2 - S*(1 + b)⁻¹ + a*b^2*c*(1 + b)⁻¹*s*v₂^2 + a*b*s*v₁*v₂) * hia
          + (-C*g^2*(1 + g)⁻¹*wx*wy - S*g^2*(1 + g)⁻¹*wx^2 - S + a^2*b*(1 + a)⁻¹*s*v₁*v₂ + a*b*(1 + a)⁻¹*s*v₁*v₂) * hib
          + ((1 + a)⁻¹*(1 + b)⁻¹*(-C*a*b*g^2*(1 + g)⁻¹*wx*wy - C*a*g^2*(1 + g)⁻¹*wx*wy - C*b*g^2*(1 + g)⁻¹*wx*wy - C*g^2*(1 + g)⁻¹*wx*wy - S*a*b*g^2*(1 + g)⁻¹*wx^2 - S*a*b - S*a*g^2*(1 + g)⁻¹*wx^2 - S*a - S*b*g^2*(1 + g)⁻¹*wx^2 - S*b - S*g^2*(1 + g)⁻¹*wx^2 - S + a^3*b^3*c^2*(1 + g)⁻¹*s*v₁*v₂^3 + a^3*b^3*c*(1 + g)⁻¹*s*v₁^2*v₂^2 + a^3*b^3*c*(1 + g)⁻¹*s*v₂^2 + a^3*b^3*(1 + g)⁻¹*s*v₁*v₂ + a^3*b^2*c*(1 + g)⁻¹*s*v₁^2*v₂^2 + a^3*b^2*(1 + g)⁻¹*s*v₁*v₂ + a^2*b^3*c^2*(1 + g)⁻¹*s*v₁*v₂^3 + a^2*b^3*c*(1 + g)⁻¹*s*v₁^2*v₂^2 + a^2*b^3*c*(1 + g)⁻¹*s*v₂^2 + a^2*b^3*(1 + g)⁻¹*s*v₁*v₂ + a^2*b^2*c*(1 + g)⁻¹*s*v₂^2 + a^2*b^2*c*s*v₂^2 + a^2*b^2*(1 + g)⁻¹*s*v₁*v₂ + a^2*b^2*s*v₁*v₂ + a^2*b*s*v₁*v₂ + a*b^2*c*(1 + g)⁻¹*s*v₂^2 + a*b^2*c*s*v₂^2 + a*b^2*s*v₁*v₂ + a*b*s*v₁*v₂)) * hig
  · first
    | linear_combination (b^2*(1 + a)⁻¹*(1 + b)⁻¹*(1 + g)⁻¹^2*v₂^2*(a*b^2*c*s^2*v₁*v₂ + a*b^2*s^2 + a*b*c^3*v₁*v₂ + a*b*c^2 + a*b*s^2 + b^2*s^2 + b*s^2 + c^2)) * hrela
          + ((1 + a)⁻¹*(1 + b)⁻¹*(1 + g)⁻¹^2*(a - 1)*(a + 1)*(c^2 + s^2)*(a*b*c*v₁*v₂ + a*b + 1)) * hrelb
          + (-(1 + a)⁻¹*(1 + b)⁻¹*(1 + g)⁻¹^2*(a - 1)*(a + 1)*(b - 1)*(b + 1)*(a*b*c*v₁*v₂ + a*b + 1)) * hcs
          + (-(1 + a)⁻¹*(1 + b)⁻¹*(1 + g)⁻¹*(a^3*b^2*c*(1 + g)⁻¹*s*v₁*v₂^2*wy + a^3*b^2*(1 + g)⁻¹*s*v₁^2*v₂*wy + a^2*b^3*c*(1 + g)⁻¹*s*v₁*v₂^2*wy + a^2*b^3*(1 + g)⁻¹*s^2*v₁^2*v₂^2 - a^2*b^3*(1 + g)⁻¹*s^2*v₂^2 + a^2*b^3*(1 + g)⁻¹*s*v₁^2*v₂*wy + a^2*b^2*c^2*(1 + g)⁻¹*v₁^2*v₂^2 + a^2*b^2*c*g*(1 + g)⁻¹*s*v₁*v₂^2*wy + a^2*b^2*c*(1 + g)⁻¹*s*v₁*v₂^2*wy + a^2*b^2*g*(1 + g)⁻¹*s*v₁^2*v₂*wy + a^2*b^2*(1 + g)⁻¹*s*v₁^2*v₂*wy - a^2*b^2*(1 + g)⁻¹ + a^2*b*g*(1 + g)⁻¹*s*v₁*v₂*wx*wy + a^2*b*(1 + g)⁻¹*s*v₂*wy + a^2*g*(1 + g)⁻¹*wy^2 + a^2*(1 + g)⁻¹ - a*b^3*(1 + g)⁻¹*s^2*v₂^2 + a*b^2*g*(1 + g)⁻¹*s*v₁*v₂*wx*wy - a*b^2*g*(1 + g)⁻¹*s*v₂*wy + a*b^2*(1 + g)⁻¹*s*v₂*wy - a*b^2*s^2*v₂^2 + a*b*c*v₁*v₂ + a*b*g^2*(1 + g)⁻¹*s*v₁*v₂*wx*wy - a*b*g^2*(1 + g)⁻¹*wy^2 + a*b*g*(1 + g)⁻¹*s*v₁*v₂*wx*wy + a*b*g*(1 + g)⁻¹*s*v₂*wy + a*b*g*(1 + g)⁻¹*wy^2 + a*b*(1 + g)⁻¹*s*v₂*wy - a*b + a*g^2*(1 + g)⁻¹*wy^2 + a*g*(1 + g)⁻¹*wy^2 + b^3*(1 + g)⁻¹*s^2*v₂^2 + b^3*(1 + g)⁻¹*s*v₂*wy + b^2*g*(1 + g)⁻¹*s^2*v₂^2 + b^2*g*(1 + g)⁻¹*s*v₂*wy + b^2*g*(1 + g)⁻¹*wy^2 + b^2*(1 + g)⁻¹*s*v₂*wy + b^2*(1 + g)⁻¹ - b^2*s^2*v₂^2 + b*g^2*(1 + g)⁻¹*s*v₂*wy + b*g^2*(1 + g)⁻¹*wy^2 + b*g*(1 + g)⁻¹*s*v₂*wy + b*g*(1 + g)⁻¹*wy^2 + g^3*(1 + g)⁻¹*wy^2 + g^2*(1 + g)⁻¹*wy^2 + g - (1 + g)⁻¹)) * hg
          + (-a^2*b^2*g*(1 + a)⁻¹*(1 + b)⁻¹*(1 + g)⁻¹^2*s*v₁*v₂*wy*(a + b + g + 1)) * hwx
          + (-b*(1 + a)⁻¹*(1 + b)⁻¹*(1 + g)⁻¹^2*(a^3*b^2*c*s*v₁*v₂^2 + a^3*b^2*s*v₁^2*v₂ + a^2*b^3*c*s*v₁*v₂^2 + a^2*b^3*s*v₁^2*v₂ + a^2*b^2*c*g*s*v₁*v₂^2 + a^2*b^2*c*s*v₁*v₂^2 + a^2*b^2*g*s*v₁^2*v₂ + a^2*b^2*s*v₁^2*v₂ + a^2*b*s*v₂ + a^2*g*wy - a*b^2*g*s*v₂ + a*b^2*s*v₂ - a*b*g^2*wy + a*b*g*s*v₂ + a*b*g*wy + a*b*s*v₂ + a*g^2*wy + a*g*wy + b^3*s*v₂ + b^2*g*s*v₂ + b^2*g*wy + b^2*s*v₂ + b*g^2*s*v₂ + b*g^2*wy + b*g*s*v₂ + b*g*wy + g^3*wy + g^2*wy)) * hwy
          + (-(1 + a)⁻¹*(1 + b)⁻¹*(1 + g)⁻¹*(g^2*(1 + g)⁻¹*wy^2 + 1)) * hC
          + (-g^2*(1 + a)⁻¹*(1 + b)⁻¹*(1 + g)⁻¹^2*wx*wy) * hS
          + (C*b*g^2*(1 + b)⁻¹*(1 + g)⁻¹*wy^2 + C*b*(1 + b)⁻¹ + C*g^2*(1 + b)⁻¹*(1 + g)⁻¹*wy^2 + C*(1 + b)⁻¹ + S*b*g^2*(1 + b)⁻¹*(1 + g)⁻¹*wx*wy + S*g^2*(1 + b)⁻¹*(1 + g)⁻¹*wx*wy - b^2*(1 + b)⁻¹*s^2*v₂^2 - 1) * hia
          + (C*g^2*(1 + g)⁻¹*wy^2 + C + S*g^2*(1 + g)⁻¹*wx*wy - a*(1 + a)⁻¹ - (1 + a)⁻¹) * hib
          + (-(1 + a)⁻¹*(1 + b)⁻¹*(-C*a*b*g^2*(1 + g)⁻¹*wy^2 - C*a*b - C*a*g^2*(1 + g)⁻¹*wy^2 - C*a - C*b*g^2*(1 + g)⁻¹*wy^2 - C*b - C*g^2*(1 + g)⁻¹*wy^2 - C - S*a*b*g^2*(1 + g)⁻¹*wx*wy - S*a*g^2*(1 + g)⁻¹*wx*wy - S*b*g^2*(1 + g)⁻¹*wx*wy - S*g^2*(1 + g)⁻¹*wx*wy + a^2*b^3*c*(1 + g)⁻¹*s^2*v₁*v₂^3 + a^2*b^3*(1 + g)⁻¹*s^2*v₂^2 - a^2*b^2*c^2*(1 + g)⁻¹*v₁^2*v₂^2 + a^2*b^2*(1 + g)⁻¹ - a^2*(1 + g)⁻¹ + a*b^3*c*(1 + g)⁻¹*s^2*v₁*v₂^3 + a*b^3*(1 + g)⁻¹*s^2*v₂^2 + a*b^2*(1 + g)⁻¹*s^2*v₂^2 + a*b^2*s^2*v₂^2 + a*b + a + b^2*(1 + g)⁻¹*s^2*v₂^2 - b^2*(1 + g)⁻¹ + b^2*s^2*v₂^2 + b
          + (1 + g)⁻¹ + 1)) * hig
    | linear_combination (-b^2*(1 + a)⁻¹*(1 + b)⁻¹*(1 + g)⁻¹^2*v₂^2*(a*b^2*c*s^2*v₁*v₂ + a*b^2*s^2 + a*b*c^3*v₁*v₂ + a*b*c^2 + a*b*s^2 + b^2*s^2 + b*s^2 + c^2)) * hrela
          + (-(1 + a)⁻¹*(1 + b)⁻¹*(1 + g)⁻¹^2*(a - 1)*(a + 1)*(c^2 + s^2)*(a*b*c*v₁*v₂ + a*b + 1)) * hrelb
          + ((1 + a)⁻¹*(1 + b)⁻¹*(1 + g)⁻¹^2*(a - 1)*(a + 1)*(b - 1)*(b + 1)*(a*b*c*v₁*v₂ + a*b + 1)) * hcs
          + ((1 + a)⁻¹*(1 + b)⁻¹*(1 + g)⁻¹*(a^3*b^2*c*(1 + g)⁻¹*s*v₁*v₂^2*wy + a^3*b^2*(1 + g)⁻¹*s*v₁^2*v₂*wy + a^2*b^3*c*(1 + g)⁻¹*s*v₁*v₂^2*wy + a^2*b^3*(1 + g)⁻¹*s^2*v₁^2*v₂^2 - a^2*b^3*(1 + g)⁻¹*s^2*v₂^2 + a^2*b^3*(1 + g)⁻¹*s*v₁^2*v₂*wy + a^2*b^2*c^2*(1 + g)⁻¹*v₁^2*v₂^2 + a^2*b^2*c*g*(1 + g)⁻¹*s*v₁*v₂^2*wy + a^2*b^2*c*(1 + g)⁻¹*s*v₁*v₂^2*wy + a^2*b^2*g*(1 + g)⁻¹*s*v₁^2*v₂*wy + a^2*b^2*(1 + g)⁻¹*s*v₁^2*v₂*wy - a^2*b^2*(1 + g)⁻¹ + a^2*b*g*(1 + g)⁻¹*s*v₁*v₂*wx*wy + a^2*b*(1 + g)⁻¹*s*v₂*wy + a^2*g*(1 + g)⁻¹*wy^2 + a^2*(1 + g)⁻¹ - a*b^3*(1 + g)⁻¹*s^2*v₂^2 + a*b^2*g*(1 + g)⁻¹*s*v₁*v₂*wx*wy - a*b^2*g*(1 + g)⁻¹*s*v₂*wy + a*b^2*(1 + g)⁻¹*s*v₂*wy - a*b^2*s^2*v₂^2 + a*b*c*v₁*v₂ + a*b*g^2*(1 + g)⁻¹*s*v₁*v₂*wx*wy - a*b*g^2*(1 + g)⁻¹*wy^2 + a*b*g*(1 + g)⁻¹*s*v₁*v₂*wx*wy + a*b*g*(1 + g)⁻¹*s*v₂*wy + a*b*g*(1 + g)⁻¹*wy^2 + a*b*(1 + g)⁻¹*s*v₂*wy - a*b + a*g^2*(1 + g)⁻¹*wy^2 + a*g*(1 + g)⁻¹*wy^2 + b^3*(1 + g)⁻¹*s^2*v₂^2 + b^3*(1 + g)⁻¹*s*v₂*wy + b^2*g*(1 + g)⁻¹*s^2*v₂^2 + b^2*g*(1 + g)⁻¹*s*v₂*wy + b^2*g*(1 + g)⁻¹*wy^2 + b^2*(1 + g)⁻¹*s*v₂*wy + b^2*(1 + g)⁻¹ - b^2*s^2*v₂^2 + b*g^2*(1 + g)⁻¹*s*v₂*wy + b*g^2*(1 + g)⁻¹*wy^2 + b*g*(1 + g)⁻¹*s*v₂*wy + b*g*(1 + g)⁻¹*wy^2 + g^3*(1 + g)⁻¹*wy^2 + g^2*(1 + g)⁻¹*wy^2 + g - (1 + g)⁻¹)) * hg
          + (a^2*b^2*g*(1 + a)⁻¹*(1 + b)⁻¹*(1 + g)⁻¹^2*s*v₁*v₂*wy*(a + b + g + 1)) * hwx
          + (b*(1 + a)⁻¹*(1 + b)⁻¹*(1 + g)⁻¹^2*(a^3*b^2*c*s*v₁*v₂^2 + a^3*b^2*s*v₁^2*v₂ + a^2*b^3*c*s*v₁*v₂^2 + a^2*b^3*s*v₁^2*v₂ + a^2*b^2*c*g*s*v₁*v₂^2 + a^2*b^2*c*s*v₁*v₂^2 + a^2*b^2*g*s*v₁^2*v₂ + a^2*b^2*s*v₁^2*v₂ + a^2*b*s*v₂ + a^2*g*wy - a*b^2*g*s*v₂ + a*b^2*s*v₂ - a*b*g^2*wy + a*b*g*s*v₂ + a*b*g*wy + a*b*s*v₂ + a*g^2*wy + a*g*wy + b^3*s*v₂ + b^2*g*s*v₂ + b^2*g*wy + b^2*s*v₂ + b*g^2*s*v₂ + b*g^2*wy + b*g*s*v₂ + b*g*wy + g^3*wy + g^2*wy)) * hwy
          + ((1 + a)⁻¹*(1 + b)⁻¹*(1 + g)⁻¹*(g^2*(1 + g)⁻¹*wy^2 + 1)) * hC
          + (g^2*(1 + a)⁻¹*(1 + b)⁻¹*(1 + g)⁻¹^2*wx*wy) * hS
          + (-C*b*g^2*(1 + b)⁻¹*(1 + g)⁻¹*wy^2 - C*b*(1 + b)⁻¹ - C*g^2*(1 + b)⁻¹*(1 + g)⁻¹*wy^2 - C*(1 + b)⁻¹ - S*b*g^2*(1 + b)⁻¹*(1 + g)⁻¹*wx*wy - S*g^2*(1 + b)⁻¹*(1 + g)⁻¹*wx*wy + b^2*(1 + b)⁻¹*s^2*v₂^2 + 1) * hia
          + (-C*g^2*(1 + g)⁻¹*wy^2 - C - S*g^2*(1 + g)⁻¹*wx*wy + a*(1 + a)⁻¹
          + (1 + a)⁻¹) * hib
          + ((1 + a)⁻¹*(1 + b)⁻¹*(-C*a*b*g^2*(1 + g)⁻¹*wy^2 - C*a*b - C*a*g^2*(1 + g)⁻¹*wy^2 - C*a - C*b*g^2*(1 + g)⁻¹*wy^2 - C*b - C*g^2*(1 + g)⁻¹*wy^2 - C - S*a*b*g^2*(1 + g)⁻¹*wx*wy - S*a*g^2*(1 + g)⁻¹*wx*wy - S*b*g^2*(1 + g)⁻¹*wx*wy - S*g^2*(1 + g)⁻¹*wx*wy + a^2*b^3*c*(1 + g)⁻¹*s^2*v₁*v₂^3 + a^2*b^3*(1 + g)⁻¹*s^2*v₂^2 - a^2*b^2*c^2*(1 + g)⁻¹*v₁^2*v₂^2 + a^2*b^2*(1 + g)⁻¹ - a^2*(1 + g)⁻¹ + a*b^3*c*(1 + g)⁻¹*s^2*v₁*v₂^3 + a*b^3*(1 + g)⁻¹*s^2*v₂^2 + a*b^2*(1 + g)⁻¹*s^2*v₂^2 + a*b^2*s^2*v₂^2 + a*b + a + b^2*(1 + g)⁻¹*s^2*v₂^2 - b^2*(1 + g)⁻¹ + b^2*s^2*v₂^2 + b
          + (1 + g)⁻¹ + 1)) * hig
/-- **SR-11 extension · Composite velocity of two oblique boosts.** For `|v₁|, |v₂| < 1` and any
angle `φ`, the velocity `w = ((v₁ + v₂ cos φ)/(1 + v₁v₂ cos φ), v₂ sin φ/(γ₁(1 + v₁v₂ cos φ)))` is
below light speed and its Lorentz factor is `γ₁ γ₂ (1 + v₁ v₂ cos φ)`. -/
theorem thomasWigner_oblique_velocity {v₁ v₂ φ : ℝ} (hv₁ : |v₁| < 1) (hv₂ : |v₂| < 1) :
    ((v₁ + v₂ * Real.cos φ) / (1 + v₁ * v₂ * Real.cos φ)) ^ 2 +
        (v₂ * Real.sin φ / (planeGamma v₁ 0 * (1 + v₁ * v₂ * Real.cos φ))) ^ 2 < 1 ∧
      planeGamma ((v₁ + v₂ * Real.cos φ) / (1 + v₁ * v₂ * Real.cos φ))
          (v₂ * Real.sin φ / (planeGamma v₁ 0 * (1 + v₁ * v₂ * Real.cos φ))) =
        planeGamma v₁ 0 * planeGamma v₂ 0 * (1 + v₁ * v₂ * Real.cos φ) := by
  have h1 := sq_lt_one_of_abs_lt' hv₁
  have h2 := sq_lt_one_of_abs_lt' hv₂
  have hcs := Real.cos_sq_add_sin_sq φ
  obtain ⟨ha, hrela'⟩ := planeGamma_pos_rel (wx := v₁) (wy := 0) (by simpa using h1)
  have hW := one_add_dot_pos hv₁ hv₂ (Real.abs_cos_le_one φ)
  set a := planeGamma v₁ 0 with ha_def
  have hrela : a ^ 2 * (1 - v₁ ^ 2) = 1 := by linear_combination hrela'
  set W := 1 + v₁ * v₂ * Real.cos φ with hW_def
  set wx := (v₁ + v₂ * Real.cos φ) / W with hwx_def
  set wy := v₂ * Real.sin φ / (a * W) with hwy_def
  have haW : 0 < a * W := mul_pos ha hW
  have hwx : wx * W = v₁ + v₂ * Real.cos φ := div_mul_cancel₀ _ hW.ne'
  have hwy : wy * (a * W) = v₂ * Real.sin φ := div_mul_cancel₀ _ haW.ne'
  have hnum : (1 - (wx ^ 2 + wy ^ 2)) * (a * W) ^ 2 = 1 - v₂ ^ 2 := by
    linear_combination (-a ^ 2 * (W * wx + Real.cos φ * v₂ + v₁)) * hwx
      + (-W * a * wy - Real.sin φ * v₂) * hwy
      + (a ^ 2 * (W + Real.cos φ * v₁ * v₂ + 1)) * hW_def
      + (-(Real.cos φ * v₂ - 1) * (Real.cos φ * v₂ + 1)) * hrela
      + (-v₂ ^ 2) * hcs
  have hsq : 0 < (a * W) ^ 2 := pow_pos haW 2
  have hpos : 0 < 1 - (wx ^ 2 + wy ^ 2) := by nlinarith
  refine ⟨by linarith, ?_⟩
  have hden : 1 - (wx ^ 2 + wy ^ 2) = (1 - v₂ ^ 2) / (a * W) ^ 2 :=
    eq_div_of_mul_eq hsq.ne' hnum
  unfold planeGamma
  rw [show v₂ ^ 2 + (0 : ℝ) ^ 2 = v₂ ^ 2 by norm_num, hden,
    Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq haW.le, one_div_div]
  ring

/-- **SR-11 extension · Thomas–Wigner angle of two oblique boosts.** With `γ_w = γ₁γ₂(1 + p)`,
`p = v₁ v₂ cos φ`, `K = 1 + γ_w + γ₁ + γ₂`, `D = (1 + γ_w)(1 + γ₁)(1 + γ₂)` and
`θ = 2 arctan (γ₁γ₂v₁v₂ sin φ / K)`: `cos θ = K² / D - 1` and `sin θ = γ₁γ₂v₁v₂ sin φ · K / D`. -/
theorem thomasWigner_oblique_angle {v₁ v₂ φ : ℝ} (hv₁ : |v₁| < 1) (hv₂ : |v₂| < 1) :
    Real.cos (2 * Real.arctan (planeGamma v₁ 0 * planeGamma v₂ 0 * v₁ * v₂ * Real.sin φ /
        (1 + planeGamma v₁ 0 * planeGamma v₂ 0 * (1 + v₁ * v₂ * Real.cos φ) +
          planeGamma v₁ 0 + planeGamma v₂ 0))) =
      (1 + planeGamma v₁ 0 * planeGamma v₂ 0 * (1 + v₁ * v₂ * Real.cos φ) +
          planeGamma v₁ 0 + planeGamma v₂ 0) ^ 2 /
        ((1 + planeGamma v₁ 0 * planeGamma v₂ 0 * (1 + v₁ * v₂ * Real.cos φ)) *
          (1 + planeGamma v₁ 0) * (1 + planeGamma v₂ 0)) - 1 ∧
    Real.sin (2 * Real.arctan (planeGamma v₁ 0 * planeGamma v₂ 0 * v₁ * v₂ * Real.sin φ /
        (1 + planeGamma v₁ 0 * planeGamma v₂ 0 * (1 + v₁ * v₂ * Real.cos φ) +
          planeGamma v₁ 0 + planeGamma v₂ 0))) =
      planeGamma v₁ 0 * planeGamma v₂ 0 * v₁ * v₂ * Real.sin φ *
          (1 + planeGamma v₁ 0 * planeGamma v₂ 0 * (1 + v₁ * v₂ * Real.cos φ) +
            planeGamma v₁ 0 + planeGamma v₂ 0) /
        ((1 + planeGamma v₁ 0 * planeGamma v₂ 0 * (1 + v₁ * v₂ * Real.cos φ)) *
          (1 + planeGamma v₁ 0) * (1 + planeGamma v₂ 0)) := by
  have h1 := sq_lt_one_of_abs_lt' hv₁
  have h2 := sq_lt_one_of_abs_lt' hv₂
  have hcs := Real.cos_sq_add_sin_sq φ
  obtain ⟨ha, hrela'⟩ := planeGamma_pos_rel (wx := v₁) (wy := 0) (by simpa using h1)
  obtain ⟨hb, hrelb'⟩ := planeGamma_pos_rel (wx := v₂) (wy := 0) (by simpa using h2)
  have hW := one_add_dot_pos hv₁ hv₂ (Real.abs_cos_le_one φ)
  set a := planeGamma v₁ 0 with ha_def
  set b := planeGamma v₂ 0 with hb_def
  have hrela : a ^ 2 * (1 - v₁ ^ 2) = 1 := by linear_combination hrela'
  have hrelb : b ^ 2 * (1 - v₂ ^ 2) = 1 := by linear_combination hrelb'
  have hG : 0 < 1 + a * b * (1 + v₁ * v₂ * Real.cos φ) := by
    have := mul_pos (mul_pos ha hb) hW
    linarith
  have hK : 0 < 1 + a * b * (1 + v₁ * v₂ * Real.cos φ) + a + b := by linarith
  have hDpos : 0 < (1 + a * b * (1 + v₁ * v₂ * Real.cos φ)) * (1 + a) * (1 + b) :=
    mul_pos (mul_pos hG (by linarith)) (by linarith)
  set K := 1 + a * b * (1 + v₁ * v₂ * Real.cos φ) + a + b with hK_def
  set N := a * b * v₁ * v₂ * Real.sin φ with hN_def
  set D := (1 + a * b * (1 + v₁ * v₂ * Real.cos φ)) * (1 + a) * (1 + b) with hD_def
  have hc2 : Real.cos (2 * Real.arctan (N / K)) * (K ^ 2 + N ^ 2) = K ^ 2 - N ^ 2 :=
    cos_two_arctan_div hK
  have hs2 : Real.sin (2 * Real.arctan (N / K)) * (K ^ 2 + N ^ 2) = 2 * N * K :=
    sin_two_arctan_div hK
  have hD : K ^ 2 + N ^ 2 = 2 * D := by
    linear_combination (K + (1 + a * b * (1 + v₁ * v₂ * Real.cos φ) + a + b)) * hK_def
      + (N + a * b * v₁ * v₂ * Real.sin φ) * hN_def - 2 * hD_def
      + (-b ^ 2 * v₂ ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2)) * hrela
      + (-(a - 1) * (a + 1) * (Real.cos φ ^ 2 + Real.sin φ ^ 2)) * hrelb
      + ((a - 1) * (a + 1) * (b - 1) * (b + 1)) * hcs
  constructor
  · rw [eq_sub_iff_add_eq, eq_div_iff hDpos.ne']
    linear_combination (1 / 2) * hc2 - ((Real.cos (2 * Real.arctan (N / K)) + 1) / 2) * hD
  · rw [eq_div_iff hDpos.ne']
    linear_combination (1 / 2) * hs2 - (Real.sin (2 * Real.arctan (N / K)) / 2) * hD

/-- **SR-11 extension · Thomas–Wigner decomposition of two oblique boosts.** For `|v₁|, |v₂| < 1`
and any angle `φ`, the boost `v₁` along `x` followed by the boost `v₂` along `(cos φ, sin φ)` is
the pure boost with velocity `w = ((v₁ + v₂ cos φ)/(1 + p), v₂ sin φ/(γ₁(1 + p)))`,
`p = v₁ v₂ cos φ`, followed by the rotation through
`θ = 2 arctan (γ₁γ₂v₁v₂ sin φ / (1 + γ₁γ₂(1 + p) + γ₁ + γ₂))`. -/
theorem thomasWigner_oblique_decomposition {v₁ v₂ φ : ℝ} (hv₁ : |v₁| < 1) (hv₂ : |v₂| < 1) :
    planeBoost (v₂ * Real.cos φ) (v₂ * Real.sin φ) * planeBoostX v₁ =
      planeRotation (2 * Real.arctan (planeGamma v₁ 0 * planeGamma v₂ 0 * v₁ * v₂ * Real.sin φ /
          (1 + planeGamma v₁ 0 * planeGamma v₂ 0 * (1 + v₁ * v₂ * Real.cos φ) +
            planeGamma v₁ 0 + planeGamma v₂ 0))) *
        planeBoost ((v₁ + v₂ * Real.cos φ) / (1 + v₁ * v₂ * Real.cos φ))
          (v₂ * Real.sin φ / (planeGamma v₁ 0 * (1 + v₁ * v₂ * Real.cos φ))) := by
  obtain ⟨hwlt, hgw⟩ := thomasWigner_oblique_velocity (φ := φ) hv₁ hv₂
  obtain ⟨hcosθ, hsinθ⟩ := thomasWigner_oblique_angle (φ := φ) hv₁ hv₂
  have h1 := sq_lt_one_of_abs_lt' hv₁
  have h2 := sq_lt_one_of_abs_lt' hv₂
  have hcs := Real.cos_sq_add_sin_sq φ
  obtain ⟨ha, hrela'⟩ := planeGamma_pos_rel (wx := v₁) (wy := 0) (by simpa using h1)
  obtain ⟨hb, hrelb'⟩ := planeGamma_pos_rel (wx := v₂) (wy := 0) (by simpa using h2)
  obtain ⟨hg, -⟩ := planeGamma_pos_rel hwlt
  have hW := one_add_dot_pos hv₁ hv₂ (Real.abs_cos_le_one φ)
  have hbeq := planeGamma_polar v₂ φ
  set a := planeGamma v₁ 0 with ha_def
  set b := planeGamma v₂ 0 with hb_def
  set wx := (v₁ + v₂ * Real.cos φ) / (1 + v₁ * v₂ * Real.cos φ) with hwx_def
  set wy := v₂ * Real.sin φ / (a * (1 + v₁ * v₂ * Real.cos φ)) with hwy_def
  set θ := 2 * Real.arctan (a * b * v₁ * v₂ * Real.sin φ /
    (1 + a * b * (1 + v₁ * v₂ * Real.cos φ) + a + b)) with hθ
  have hrela : a ^ 2 * (1 - v₁ ^ 2) = 1 := by linear_combination hrela'
  have hb' : 0 < planeGamma (v₂ * Real.cos φ) (v₂ * Real.sin φ) := by rw [hbeq]; exact hb
  have hrelb : planeGamma (v₂ * Real.cos φ) (v₂ * Real.sin φ) ^ 2 * (1 - v₂ ^ 2) = 1 := by
    rw [hbeq]; linear_combination hrelb'
  have hG : 0 < 1 + a * b * (1 + v₁ * v₂ * Real.cos φ) := by
    have := mul_pos (mul_pos ha hb) hW
    linarith
  have hDpos : 0 < (1 + a * b * (1 + v₁ * v₂ * Real.cos φ)) * (1 + a) * (1 + b) :=
    mul_pos (mul_pos hG (by linarith)) (by linarith)
  have hgrel : planeGamma wx wy =
      a * planeGamma (v₂ * Real.cos φ) (v₂ * Real.sin φ) * (1 + v₁ * v₂ * Real.cos φ) := by
    rw [hgw, hbeq]
  have hwx : wx * (1 + v₁ * v₂ * Real.cos φ) = v₁ + v₂ * Real.cos φ :=
    div_mul_cancel₀ _ hW.ne'
  have hwy : wy * (a * (1 + v₁ * v₂ * Real.cos φ)) = v₂ * Real.sin φ :=
    div_mul_cancel₀ _ (mul_pos ha hW).ne'
  have hC : Real.cos θ * ((1 + planeGamma wx wy) * (1 + a) *
        (1 + planeGamma (v₂ * Real.cos φ) (v₂ * Real.sin φ))) =
      (1 + planeGamma wx wy + a + planeGamma (v₂ * Real.cos φ) (v₂ * Real.sin φ)) ^ 2 -
        (1 + planeGamma wx wy) * (1 + a) *
          (1 + planeGamma (v₂ * Real.cos φ) (v₂ * Real.sin φ)) := by
    rw [hgw, hbeq, hcosθ, sub_mul, div_mul_cancel₀ _ hDpos.ne', one_mul]
  have hS : Real.sin θ * ((1 + planeGamma wx wy) * (1 + a) *
        (1 + planeGamma (v₂ * Real.cos φ) (v₂ * Real.sin φ))) =
      a * planeGamma (v₂ * Real.cos φ) (v₂ * Real.sin φ) * v₁ * v₂ * Real.sin φ *
        (1 + planeGamma wx wy + a + planeGamma (v₂ * Real.cos φ) (v₂ * Real.sin φ)) := by
    rw [hgw, hbeq, hsinθ, div_mul_cancel₀ _ hDpos.ne']
  have key := oblique_core ha hb' hg hrela hrelb hcs hgrel hwx hwy hC hS
  exact key

end Coelestis.SpecialRelativity
