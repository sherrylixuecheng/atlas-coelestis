import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# CM-01 · Kepler problem: conservation laws, conic orbits and the Laplace–Runge–Lenz vector (proof)

**Theory.** A particle of mass `m > 0` moves under the attractive inverse-square central force
`F = -k r / |r|³` (`k > 0`; potential `V = -k / |r|`), the Kepler problem of planetary motion
(and, with `k = Z e² / 4πε₀`, the classical hydrogen atom). Besides the energy
`E = m|v|²/2 - k/|r|`, the motion conserves the angular momentum `L = r × p` (`p = m v`) and the
Laplace–Runge–Lenz vector `A = p × L - m k r̂`. Dotting `A` with `r` gives the orbit equation
`r · A = |L|² - m k |r|`, so with `θ` the angle between `r` and the fixed vector `A`,
`|r| (m k + |A| cos θ) = |L|²`, i.e. `|r| = (|L|² / (m k)) / (1 + e cos θ)` with eccentricity
`e = |A| / (m k)`: the orbit is a conic section with a focus at the centre of force (Kepler's
first law, extended to parabolas and hyperbolas). `A` lies in the orbital plane `r · L = 0` and
points to the pericentre; `e² = 1 + 2 E |L|² / (m k²)`, so for `L ≠ 0` the orbit is an ellipse
(`e < 1`) exactly when `E < 0`. The areal velocity `|r × v| / 2 = |L| / (2 m)` is constant
(Kepler's second law, in differential form).

**Setting.** Finite-dimensional: vectors of `ℝ³` as `Fin 3 → ℝ`, Mathlib's cross product `⨯₃`
and dot product `⬝ᵥ`; `keplerNorm x = √(x ⬝ᵥ x)` is the Euclidean length. A trajectory is a pair
of functions `r, v : ℝ → ℝ³` defined for all times with `HasDerivAt` hypotheses (`ṙ = v`,
`m v̇ = -k r/|r|³`) and `r t ≠ 0` for all `t` (structure `IsKeplerMotion`). Conserved quantities
are compared with their values at `t = 0`. The angle `θ` enters through the hypothesis
`r · A = |r| |A| cos θ` (it is the polar angle in the orbital plane measured from the pericentre
direction; any `θ` works when `A = 0`).

**Assumptions** (explicit hypotheses): `0 < m` where the force law is divided by `m`; `0 < k` and
`L ≠ 0` for the polar form and the eccentricity statements. Angular-momentum conservation and the
orbit identity `r · A = |L|² - m k |r|` hold with no sign assumptions. The existence of solutions
for given initial data is not asserted; the hypotheses are satisfied, e.g., by circular orbits
(see the test file).

**Not covered.** Kepler's third law `T² = 4π² m a³ / k` (no period or semi-major axis is
defined here); the integrated form of the second law (equal areas swept in equal times as an
integral of the areal velocity — immediate from the constant rate, but not stated); the
time dependence along the orbit (Kepler's equation, which the vendored stoodfast-lean and physlib
treat separately); collision orbits (`L = 0`, radial motion through the centre); the two-body
reduction to a fixed centre (reduced mass); the quantum Laplace–Runge–Lenz vector
(physlib `QuantumMechanics.Hydrogen.LaplaceRungeLenzVector`).

**Proof sketch.** Differentiate componentwise: `L̇ = v × p + r × ṗ = 0` because `ṗ ∥ r`;
`Ȧ = ṗ × L - m k d(r̂)/dt = 0` by the vector triple product and `d|r|/dt = r · v / |r|`, using
`|r|² = r · r`; `Ė = 0` likewise. The orbit equation and `|A|² = m²k² + 2 m E |L|²` are algebraic
identities at each instant (`r · (p × L) = L · L`, `p ⊥ L`); conservation then fixes `A` and `L`
along the motion, and dividing by `m k (1 + e cos θ) > 0` gives the polar form.

Catalogue id CM-01 (propositions CM-01.1–CM-01.12); statements in
`CoelestisStatements/ClassicalMechanics/Kepler.lean`.
-/

namespace Coelestis.ClassicalMechanics

open Matrix

/-- Euclidean length `|x| = √(x · x)` of a vector of `ℝ³` (`Fin 3 → ℝ` carries the sup norm in
Mathlib, so the Euclidean length is written out). -/
noncomputable def keplerNorm (x : Fin 3 → ℝ) : ℝ := √(x ⬝ᵥ x)

/-- Angular momentum `L = r × p` about the centre of force, with momentum `p = m v`. -/
def keplerAngularMomentum (m : ℝ) (r v : Fin 3 → ℝ) : Fin 3 → ℝ := r ⨯₃ (m • v)

/-- Laplace–Runge–Lenz vector `A = p × L - m k r̂`, with `p = m v`, `L = r × p`, `r̂ = r / |r|`. -/
noncomputable def laplaceRungeLenz (m k : ℝ) (r v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (m • v) ⨯₃ keplerAngularMomentum m r v - (m * k / keplerNorm r) • r

/-- Total energy `E = m |v|² / 2 - k / |r|` in the potential `V(r) = -k / |r|`. -/
noncomputable def keplerEnergy (m k : ℝ) (r v : Fin 3 → ℝ) : ℝ :=
  m * (v ⬝ᵥ v) / 2 - k / keplerNorm r

/-- A Kepler motion of a particle of mass `m` under the central force `F = -k r / |r|³`, defined
for all times: the position `r t` never hits the centre, `ṙ = v` and `m v̇ = -k r / |r|³`
(written `v̇ = -(k / (m |r|³)) r`). -/
structure IsKeplerMotion (m k : ℝ) (r v : ℝ → Fin 3 → ℝ) : Prop where
  /-- The particle never reaches the centre of force. -/
  ne_zero : ∀ t, r t ≠ 0
  /-- The velocity is the time derivative of the position. -/
  hasDerivAt_pos : ∀ t, HasDerivAt r (v t) t
  /-- Newton's second law with the inverse-square central force. -/
  hasDerivAt_vel : ∀ t, HasDerivAt v (-(k / (m * keplerNorm (r t) ^ 3)) • r t) t

/-! ### Calculus and algebra helpers -/

private theorem hasDerivAt_cross {a b : ℝ → Fin 3 → ℝ} {a' b' : Fin 3 → ℝ} {t : ℝ}
    (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t) :
    HasDerivAt (fun s => a s ⨯₃ b s) (a' ⨯₃ b t + a t ⨯₃ b') t := by
  rw [hasDerivAt_pi] at ha hb ⊢
  intro i
  fin_cases i
  · refine (((ha 1).mul (hb 2)).sub ((ha 2).mul (hb 1))).congr_deriv ?_
    simp [cross_apply]; ring
  · refine (((ha 2).mul (hb 0)).sub ((ha 0).mul (hb 2))).congr_deriv ?_
    simp [cross_apply]; ring
  · refine (((ha 0).mul (hb 1)).sub ((ha 1).mul (hb 0))).congr_deriv ?_
    simp [cross_apply]; ring

private theorem hasDerivAt_dot {a b : ℝ → Fin 3 → ℝ} {a' b' : Fin 3 → ℝ} {t : ℝ}
    (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t) :
    HasDerivAt (fun s => a s ⬝ᵥ b s) (a' ⬝ᵥ b t + a t ⬝ᵥ b') t := by
  rw [hasDerivAt_pi] at ha hb
  refine ((((ha 0).mul (hb 0)).add ((ha 1).mul (hb 1))).add ((ha 2).mul (hb 2))).congr_deriv ?_
    |>.congr_of_eventuallyEq ?_
  · simp [dotProduct, Fin.sum_univ_three]; ring
  · exact Filter.Eventually.of_forall fun s => by simp [dotProduct, Fin.sum_univ_three]

private theorem keplerNorm_nonneg (x : Fin 3 → ℝ) : 0 ≤ keplerNorm x := Real.sqrt_nonneg _

private theorem keplerNorm_ne_zero {x : Fin 3 → ℝ} (h : x ≠ 0) : keplerNorm x ≠ 0 := by
  have hpos : x ⬝ᵥ x ≠ 0 := by
    intro h'; exact h (dotProduct_self_eq_zero.mp h')
  exact Real.sqrt_ne_zero'.mpr
    (lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)) (Ne.symm hpos))

private theorem keplerNorm_sq (x : Fin 3 → ℝ) :
    keplerNorm x ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  unfold keplerNorm
  rw [Real.sq_sqrt]
  · simp [dotProduct, Fin.sum_univ_three]; ring
  · exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

private theorem keplerNorm_smul (c : ℝ) (x : Fin 3 → ℝ) :
    keplerNorm (c • x) = |c| * keplerNorm x := by
  unfold keplerNorm
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg c)]
  congr 1
  simp [dotProduct, Fin.sum_univ_three]; ring

private theorem hasDerivAt_keplerNorm {r : ℝ → Fin 3 → ℝ} {v : Fin 3 → ℝ} {t : ℝ}
    (hr : HasDerivAt r v t) (h0 : r t ≠ 0) :
    HasDerivAt (fun s => keplerNorm (r s)) ((r t ⬝ᵥ v) / keplerNorm (r t)) t := by
  have hpos : r t ⬝ᵥ r t ≠ 0 := by
    intro h; exact h0 (dotProduct_self_eq_zero.mp h)
  refine ((hasDerivAt_dot hr hr).sqrt hpos).congr_deriv ?_
  have hs0 := keplerNorm_ne_zero h0
  unfold keplerNorm at hs0 ⊢
  rw [dotProduct_comm v (r t)]
  field_simp
  ring

private theorem hasDerivAt_angularMomentum {m k : ℝ} {r v : ℝ → Fin 3 → ℝ}
    (hK : IsKeplerMotion m k r v) (t : ℝ) :
    HasDerivAt (fun s => keplerAngularMomentum m (r s) (v s)) 0 t := by
  refine (hasDerivAt_cross (hK.hasDerivAt_pos t)
    ((hK.hasDerivAt_vel t).const_smul m)).congr_deriv ?_
  simp [map_smul, cross_self]

private theorem hasDerivAt_laplaceRungeLenz {m k : ℝ} (hm : 0 < m) {r v : ℝ → Fin 3 → ℝ}
    (hK : IsKeplerMotion m k r v) (t : ℝ) :
    HasDerivAt (fun s => laplaceRungeLenz m k (r s) (v s)) 0 t := by
  have hs := hasDerivAt_keplerNorm (hK.hasDerivAt_pos t) (hK.ne_zero t)
  have hs0 := keplerNorm_ne_zero (hK.ne_zero t)
  have h1 := hasDerivAt_cross ((hK.hasDerivAt_vel t).const_smul m)
    (hasDerivAt_angularMomentum hK t)
  have h2 := ((hs.inv hs0).const_mul (m * k)).smul (hK.hasDerivAt_pos t)
  refine ((h1.sub h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by
    simp [laplaceRungeLenz, div_eq_mul_inv])).congr_deriv ?_
  have hsq := keplerNorm_sq (r t)
  have hm0 : m ≠ 0 := hm.ne'
  funext i
  fin_cases i
  · simp [cross_apply, keplerAngularMomentum, dotProduct, Fin.sum_univ_three]
    field_simp
    linear_combination (-(m * k * v t 0)) * hsq
  · simp [cross_apply, keplerAngularMomentum, dotProduct, Fin.sum_univ_three]
    field_simp
    linear_combination (-(m * k * v t 1)) * hsq
  · simp [cross_apply, keplerAngularMomentum, dotProduct, Fin.sum_univ_three]
    field_simp
    linear_combination (-(m * k * v t 2)) * hsq

private theorem hasDerivAt_keplerEnergy {m k : ℝ} (hm : 0 < m) {r v : ℝ → Fin 3 → ℝ}
    (hK : IsKeplerMotion m k r v) (t : ℝ) :
    HasDerivAt (fun s => keplerEnergy m k (r s) (v s)) 0 t := by
  have hs := hasDerivAt_keplerNorm (hK.hasDerivAt_pos t) (hK.ne_zero t)
  have hs0 := keplerNorm_ne_zero (hK.ne_zero t)
  have hm0 : m ≠ 0 := hm.ne'
  have h1 := ((hasDerivAt_dot (hK.hasDerivAt_vel t) (hK.hasDerivAt_vel t)).const_mul m).div_const 2
  have h2 := (hs.inv hs0).const_mul k
  refine ((h1.sub h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by
    simp [keplerEnergy, div_eq_mul_inv])).congr_deriv ?_
  simp [dotProduct, Fin.sum_univ_three]
  field_simp
  ring

/-! ### Conservation laws -/

/-- **Conservation of angular momentum.** Along a Kepler motion, `L = r × p` is constant. -/
theorem kepler_angularMomentum_const {m k : ℝ} {r v : ℝ → Fin 3 → ℝ}
    (hK : IsKeplerMotion m k r v) (t : ℝ) :
    keplerAngularMomentum m (r t) (v t) = keplerAngularMomentum m (r 0) (v 0) := by
  exact is_const_of_deriv_eq_zero (fun s => (hasDerivAt_angularMomentum hK s).differentiableAt)
    (fun s => (hasDerivAt_angularMomentum hK s).deriv) t 0

/-- **Conservation of the Laplace–Runge–Lenz vector.** For `m > 0`, along a Kepler motion
`A = p × L - m k r̂` is constant. -/
theorem kepler_laplaceRungeLenz_const {m k : ℝ} (hm : 0 < m) {r v : ℝ → Fin 3 → ℝ}
    (hK : IsKeplerMotion m k r v) (t : ℝ) :
    laplaceRungeLenz m k (r t) (v t) = laplaceRungeLenz m k (r 0) (v 0) := by
  exact is_const_of_deriv_eq_zero
    (fun s => (hasDerivAt_laplaceRungeLenz hm hK s).differentiableAt)
    (fun s => (hasDerivAt_laplaceRungeLenz hm hK s).deriv) t 0

/-- **Conservation of energy.** For `m > 0`, along a Kepler motion
`E = m |v|² / 2 - k / |r|` is constant. -/
theorem kepler_energy_const {m k : ℝ} (hm : 0 < m) {r v : ℝ → Fin 3 → ℝ}
    (hK : IsKeplerMotion m k r v) (t : ℝ) :
    keplerEnergy m k (r t) (v t) = keplerEnergy m k (r 0) (v 0) := by
  exact is_const_of_deriv_eq_zero
    (fun s => (hasDerivAt_keplerEnergy hm hK s).differentiableAt)
    (fun s => (hasDerivAt_keplerEnergy hm hK s).deriv) t 0

/-! ### Geometry of the orbit -/

/-- **The orbit is planar.** The position stays in the plane through the centre orthogonal to the
(constant) angular momentum: `r(t) · L = 0`. -/
theorem kepler_position_dot_angularMomentum {m k : ℝ} {r v : ℝ → Fin 3 → ℝ}
    (hK : IsKeplerMotion m k r v) (t : ℝ) :
    r t ⬝ᵥ keplerAngularMomentum m (r 0) (v 0) = 0 := by
  rw [← kepler_angularMomentum_const hK t, keplerAngularMomentum, dot_self_cross]

/-- **`A` lies in the orbital plane:** `A · L = 0` for every position and velocity. -/
theorem laplaceRungeLenz_dot_angularMomentum (m k : ℝ) (r v : Fin 3 → ℝ) :
    laplaceRungeLenz m k r v ⬝ᵥ keplerAngularMomentum m r v = 0 := by
  simp [laplaceRungeLenz, keplerAngularMomentum, cross_apply, dotProduct, Fin.sum_univ_three]
  ring

/-- **Orbit identity.** For every position and velocity, `r · A = |L|² - m k |r|`. -/
theorem position_dot_laplaceRungeLenz (m k : ℝ) (r v : Fin 3 → ℝ) :
    r ⬝ᵥ laplaceRungeLenz m k r v =
      keplerNorm (keplerAngularMomentum m r v) ^ 2 - m * k * keplerNorm r := by
  rw [keplerNorm_sq]
  by_cases h0 : r = 0
  · subst h0
    simp [laplaceRungeLenz, keplerAngularMomentum, keplerNorm, cross_apply]
  have hs0 := keplerNorm_ne_zero h0
  have hsq := keplerNorm_sq r
  simp [laplaceRungeLenz, keplerAngularMomentum, cross_apply, dotProduct, Fin.sum_univ_three]
  field_simp
  linear_combination (m * k) * hsq

/-- **Length of the Laplace–Runge–Lenz vector.** For `m ≠ 0` and `r ≠ 0`,
`|A|² = (m k)² + 2 m E |L|²`. -/
theorem laplaceRungeLenz_normSq (m k : ℝ) (hm : m ≠ 0) (r v : Fin 3 → ℝ) (h0 : r ≠ 0) :
    keplerNorm (laplaceRungeLenz m k r v) ^ 2 =
      (m * k) ^ 2 + 2 * m * keplerEnergy m k r v * keplerNorm (keplerAngularMomentum m r v) ^ 2 := by
  rw [keplerNorm_sq, keplerNorm_sq]
  have hs0 := keplerNorm_ne_zero h0
  have hsq := keplerNorm_sq r
  simp [laplaceRungeLenz, keplerEnergy, keplerAngularMomentum, cross_apply, dotProduct,
    Fin.sum_univ_three]
  field_simp
  linear_combination (-k ^ 2) * hsq

/-! ### Kepler's laws -/

/-- **Conic orbit equation.** Along a Kepler motion with `m > 0`, if `θ` is the angle between
`r(t)` and the constant vector `A` (`r · A = |r| |A| cos θ`), then
`|r| (m k + |A| cos θ) = |L|²`. -/
theorem kepler_orbit_conic {m k : ℝ} (hm : 0 < m) {r v : ℝ → Fin 3 → ℝ}
    (hK : IsKeplerMotion m k r v) (t θ : ℝ)
    (hθ : r t ⬝ᵥ laplaceRungeLenz m k (r 0) (v 0) =
      keplerNorm (r t) * keplerNorm (laplaceRungeLenz m k (r 0) (v 0)) * Real.cos θ) :
    keplerNorm (r t) * (m * k + keplerNorm (laplaceRungeLenz m k (r 0) (v 0)) * Real.cos θ) =
      keplerNorm (keplerAngularMomentum m (r 0) (v 0)) ^ 2 := by
  have h := position_dot_laplaceRungeLenz m k (r t) (v t)
  rw [kepler_laplaceRungeLenz_const hm hK t, kepler_angularMomentum_const hK t, hθ] at h
  linarith

/-- **Kepler's first law (polar form).** For `m, k > 0` and nonzero angular momentum, with `θ`
the angle between `r(t)` and `A` and eccentricity `e = |A| / (m k)`: `1 + e cos θ > 0` and
`|r| = (|L|² / (m k)) / (1 + e cos θ)`, a conic with a focus at the centre of force. -/
theorem kepler_orbit_polar {m k : ℝ} (hm : 0 < m) (hk : 0 < k) {r v : ℝ → Fin 3 → ℝ}
    (hK : IsKeplerMotion m k r v) (hL : keplerAngularMomentum m (r 0) (v 0) ≠ 0) (t θ : ℝ)
    (hθ : r t ⬝ᵥ laplaceRungeLenz m k (r 0) (v 0) =
      keplerNorm (r t) * keplerNorm (laplaceRungeLenz m k (r 0) (v 0)) * Real.cos θ) :
    0 < 1 + keplerNorm (laplaceRungeLenz m k (r 0) (v 0)) / (m * k) * Real.cos θ ∧
    keplerNorm (r t) = (keplerNorm (keplerAngularMomentum m (r 0) (v 0)) ^ 2 / (m * k)) /
      (1 + keplerNorm (laplaceRungeLenz m k (r 0) (v 0)) / (m * k) * Real.cos θ) := by
  have h := kepler_orbit_conic hm hK t θ hθ
  have hmk : 0 < m * k := mul_pos hm hk
  have hLpos : 0 < keplerNorm (keplerAngularMomentum m (r 0) (v 0)) ^ 2 := by
    have := keplerNorm_ne_zero hL
    positivity
  have hs : 0 < keplerNorm (r t) :=
    lt_of_le_of_ne (keplerNorm_nonneg _) (keplerNorm_ne_zero (hK.ne_zero t)).symm
  set a := keplerNorm (laplaceRungeLenz m k (r 0) (v 0)) * Real.cos θ with ha
  have hden : 0 < m * k + a := by
    by_contra hneg
    have hle : m * k + a ≤ 0 := not_lt.mp hneg
    nlinarith
  have hrw : keplerNorm (laplaceRungeLenz m k (r 0) (v 0)) / (m * k) * Real.cos θ =
      a / (m * k) := by
    rw [ha]; ring
  rw [hrw]
  have hden' : 0 < 1 + a / (m * k) := by
    have : 1 + a / (m * k) = (m * k + a) / (m * k) := by field_simp
    rw [this]; positivity
  refine ⟨hden', ?_⟩
  rw [eq_div_iff hden'.ne']
  field_simp
  linarith

/-- **Eccentricity and energy.** For `m, k > 0`, the eccentricity `e = |A| / (m k)` satisfies
`e² = 1 + 2 E |L|² / (m k²)`. -/
theorem kepler_eccentricity_sq {m k : ℝ} (hm : 0 < m) (hk : 0 < k) {r v : ℝ → Fin 3 → ℝ}
    (hK : IsKeplerMotion m k r v) :
    (keplerNorm (laplaceRungeLenz m k (r 0) (v 0)) / (m * k)) ^ 2 =
      1 + 2 * keplerEnergy m k (r 0) (v 0) * keplerNorm (keplerAngularMomentum m (r 0) (v 0)) ^ 2 /
        (m * k ^ 2) := by
  have hk0 : k ≠ 0 := hk.ne'
  rw [div_pow, laplaceRungeLenz_normSq m k hm.ne' (r 0) (v 0) (hK.ne_zero 0)]
  field_simp

/-- **Bound orbits are ellipses.** For `m, k > 0` and nonzero angular momentum, the eccentricity
is below `1` (an ellipse, or a circle when `A = 0`) exactly when the energy is negative. -/
theorem kepler_eccentricity_lt_one_iff {m k : ℝ} (hm : 0 < m) (hk : 0 < k)
    {r v : ℝ → Fin 3 → ℝ} (hK : IsKeplerMotion m k r v)
    (hL : keplerAngularMomentum m (r 0) (v 0) ≠ 0) :
    keplerNorm (laplaceRungeLenz m k (r 0) (v 0)) / (m * k) < 1 ↔
      keplerEnergy m k (r 0) (v 0) < 0 := by
  have he := kepler_eccentricity_sq hm hk hK
  have hLpos : 0 < keplerNorm (keplerAngularMomentum m (r 0) (v 0)) ^ 2 := by
    have := keplerNorm_ne_zero hL
    positivity
  have hnn : 0 ≤ keplerNorm (laplaceRungeLenz m k (r 0) (v 0)) / (m * k) :=
    div_nonneg (keplerNorm_nonneg _) (mul_pos hm hk).le
  have hmk2 : 0 < m * k ^ 2 := by positivity
  rw [← sq_lt_one_iff₀ hnn, he]
  constructor
  · intro h
    have hneg : 2 * keplerEnergy m k (r 0) (v 0) *
        keplerNorm (keplerAngularMomentum m (r 0) (v 0)) ^ 2 / (m * k ^ 2) < 0 := by linarith
    rw [div_neg_iff] at hneg
    rcases hneg with ⟨_, h2⟩ | ⟨h1, _⟩
    · linarith
    · nlinarith
  · intro h
    have hneg : 2 * keplerEnergy m k (r 0) (v 0) *
        keplerNorm (keplerAngularMomentum m (r 0) (v 0)) ^ 2 / (m * k ^ 2) < 0 :=
      div_neg_of_neg_of_pos (by nlinarith) hmk2
    linarith

/-- **Kepler's second law (differential form).** For `m > 0`, the areal velocity
`|r × v| / 2` is constant along a Kepler motion and equals `|L| / (2 m)`. -/
theorem kepler_arealVelocity_const {m k : ℝ} (hm : 0 < m) {r v : ℝ → Fin 3 → ℝ}
    (hK : IsKeplerMotion m k r v) (t : ℝ) :
    keplerNorm (r t ⨯₃ v t) / 2 = keplerNorm (keplerAngularMomentum m (r 0) (v 0)) / (2 * m) := by
  rw [← kepler_angularMomentum_const hK t, keplerAngularMomentum, map_smul, keplerNorm_smul,
    abs_of_pos hm]
  field_simp

end Coelestis.ClassicalMechanics
