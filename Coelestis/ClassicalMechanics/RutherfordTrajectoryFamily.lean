import Coelestis.ClassicalMechanics.RutherfordScatteringMap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Topology.Order.IntermediateValue

/-!
# CM-12 · Rutherford scattering: the family of repulsive Coulomb trajectories

**What changes against CM-12.9–CM-12.14.** Those results hold along any global solution of
`m r̈ = κ r/|r|³` with positive energy and nonzero angular momentum, but no such solution was
constructed, so the impact-parameter function `θ ↦ (κ/2E) cot(θ/2)` of the cross section was
only the inverse of the map `b ↦ θ` (CM-12.5). Here, for every mass `m > 0`, force constant
`κ > 0`, energy `E > 0` and impact parameter `b > 0`, a global solution is written down, and the
scattering angle of CM-12.12/CM-12.14 along it is the deflection angle `θ(b)` of CM-12.3.

**Setting.** CM-01 `IsKeplerMotion m (−κ)`: `r, v : ℝ → ℝ³`, `r ≠ 0`, `ṙ = v`,
`m v̇ = κ r/|r|³`, for all real times. Energy and angular momentum are taken at `t = 0`, as in
CM-12.12–CM-12.14.

**Results.**
* CM-12.15 (`repulsive_kepler_exists`): for all `m, κ, E, b > 0` there is a global solution with
  energy `E`, nonzero angular momentum and impact parameter `|L|/√(2mE) = b`.
* CM-12.16 (`repulsive_scattering_family`): along that solution the scattering angle (the angle
  between incoming and outgoing velocities, CM-12.12) is `θ(b) = π − 2 arccos(1/√(1 + (2Eb/κ)²))`.
* CM-12.17 (`repulsive_impactParameter_of_angle`): for every `θ ∈ (0, π)` some trajectory of
  energy `E` is scattered through `θ`, every trajectory of energy `E` and `L ≠ 0` scattered
  through `θ` has impact parameter `(κ/2E) cot(θ/2)`, and the cross section of this
  impact-parameter function at `θ` is `(κ/(4E))²/sin⁴(θ/2)`.

**Construction (proof sketch).** With semi-major axis `a = κ/(2E)`, `s = b/a`, eccentricity
`e = √(1 + s²) > 1` and time scale `τ = √(m a³/κ)`, the hyperbola branch
`x(ξ) = a (cosh ξ + e)`, `y(ξ) = a s sinh ξ`, `z = 0` has `|r(ξ)| = a (e cosh ξ + 1)` and, with the
hyperbolic Kepler equation `t = τ (e sinh ξ + ξ)`,
`dr/dt = (a/τ) (sinh ξ, s cosh ξ, 0)/(e cosh ξ + 1)` and
`d²r/dt² = (a/(τ² (e cosh ξ + 1)³)) (cosh ξ + e, s sinh ξ, 0) = (κ/(m |r|³)) r`.
The map `ξ ↦ τ (e sinh ξ + ξ)` is continuous, strictly increasing and unbounded in both
directions, hence an order isomorphism of `ℝ`; its inverse `ξ(t)` has derivative
`1/(τ (e cosh ξ + 1))` (`HasDerivAt.of_local_left_inverse`). At `t = 0` (`ξ = 0`),
`r = (a(1 + e), 0, 0)` and `v = (0, a s/(τ(e + 1)), 0)`, which give energy `κ/(2a) = E` and
`|L|/√(2mE) = a s = b`. CM-12.16 and CM-12.17 then follow from CM-12.14, CM-12.4, CM-12.5 and
CM-12.7.

**Not covered.** Uniqueness of solutions for given initial data (not needed here: CM-12.14 holds
for every solution); the attractive case; the identification of `dσ/dΩ` with a particle count,
which stays the definition of CM-12.7; finite-time (non-global) solutions.

Catalogue id: CM-12. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics

open Matrix Filter Topology Set Real

/-! ### Vectors of `ℝ³` written as `![x, y, z]` -/

private theorem rtf_vec3_ext {x0 x1 x2 y0 y1 y2 : ℝ} (h0 : x0 = y0) (h1 : x1 = y1) (h2 : x2 = y2) :
    (![x0, x1, x2] : Fin 3 → ℝ) = ![y0, y1, y2] := by
  subst h0 h1 h2
  rfl

private theorem rtf_vec3_smul (c x0 x1 x2 : ℝ) :
    c • (![x0, x1, x2] : Fin 3 → ℝ) = ![c * x0, c * x1, c * x2] := by
  funext i
  fin_cases i <;> simp

private theorem rtf_dot3 (x0 x1 x2 y0 y1 y2 : ℝ) :
    (![x0, x1, x2] : Fin 3 → ℝ) ⬝ᵥ ![y0, y1, y2] = x0 * y0 + x1 * y1 + x2 * y2 := by
  simp [dotProduct, Fin.sum_univ_three]

private theorem rtf_cross3 (x0 x1 x2 y0 y1 y2 : ℝ) :
    (![x0, x1, x2] : Fin 3 → ℝ) ⨯₃ ![y0, y1, y2] =
      ![x1 * y2 - x2 * y1, x2 * y0 - x0 * y2, x0 * y1 - x1 * y0] := by
  rw [cross_apply]; rfl

private theorem rtf_hasDerivAt_vec3 {f g : ℝ → ℝ} {f' g' x : ℝ} (hf : HasDerivAt f f' x)
    (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y => (![f y, g y, 0] : Fin 3 → ℝ)) ![f', g', 0] x := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · simpa using hf
  · simpa using hg
  · simpa using hasDerivAt_const x (0 : ℝ)

/-! ### The hyperbola branch and its time parametrization -/

/-- Position on the repulsive branch, `(a (cosh ξ + e), a s sinh ξ, 0)`, centre at the origin. -/
private noncomputable def hypPos (a s e ξ : ℝ) : Fin 3 → ℝ :=
  ![a * (cosh ξ + e), a * s * sinh ξ, 0]

/-- Velocity `(a/τ) (sinh ξ, s cosh ξ, 0)/(e cosh ξ + 1)` along the branch. -/
private noncomputable def hypVel (a s e τ ξ : ℝ) : Fin 3 → ℝ :=
  ![a / τ * (sinh ξ / (e * cosh ξ + 1)), a * s / τ * (cosh ξ / (e * cosh ξ + 1)), 0]

/-- Hyperbolic Kepler equation `t = τ (e sinh ξ + ξ)`. -/
private noncomputable def hypTime (e τ ξ : ℝ) : ℝ := τ * (e * sinh ξ + ξ)

private theorem hypD_pos {e : ℝ} (he : 0 ≤ e) (x : ℝ) : 0 < e * cosh x + 1 :=
  add_pos_of_nonneg_of_pos (mul_nonneg he (Real.cosh_pos x).le) one_pos

/-- `|r(ξ)| = a (e cosh ξ + 1)` when `e² = 1 + s²`. -/
private theorem hypPos_norm {a s e : ℝ} (ha : 0 ≤ a) (he : 0 ≤ e) (hs : e ^ 2 = 1 + s ^ 2)
    (x : ℝ) : keplerNorm (hypPos a s e x) = a * (e * cosh x + 1) := by
  have hdot : hypPos a s e x ⬝ᵥ hypPos a s e x = (a * (e * cosh x + 1)) ^ 2 := by
    rw [hypPos, rtf_dot3]
    linear_combination (a ^ 2 * (1 - e ^ 2)) * Real.cosh_sq x - (a ^ 2 * sinh x ^ 2) * hs
  unfold keplerNorm
  rw [hdot, Real.sqrt_sq (mul_nonneg ha (hypD_pos he x).le)]

private theorem hasDerivAt_hypPos (a s e x : ℝ) :
    HasDerivAt (hypPos a s e) ![a * sinh x, a * s * cosh x, 0] x := by
  have h1 : HasDerivAt (fun y => a * (cosh y + e)) (a * sinh x) x :=
    ((Real.hasDerivAt_cosh x).add_const e).const_mul a
  have h2 : HasDerivAt (fun y => a * s * sinh y) (a * s * cosh x) x :=
    (Real.hasDerivAt_sinh x).const_mul (a * s)
  exact rtf_hasDerivAt_vec3 h1 h2

private theorem hasDerivAt_hypVel (a s e τ : ℝ) (he : 0 ≤ e) (x : ℝ) :
    HasDerivAt (hypVel a s e τ)
      ![a / τ * ((cosh x * (e * cosh x + 1) - sinh x * (e * sinh x)) / (e * cosh x + 1) ^ 2),
        a * s / τ * ((sinh x * (e * cosh x + 1) - cosh x * (e * sinh x)) / (e * cosh x + 1) ^ 2),
        0] x := by
  have hD : HasDerivAt (fun y => e * cosh y + 1) (e * sinh x) x :=
    ((Real.hasDerivAt_cosh x).const_mul e).add_const 1
  have hD0 : e * cosh x + 1 ≠ 0 := (hypD_pos he x).ne'
  have h1 : HasDerivAt (fun y => a / τ * (sinh y / (e * cosh y + 1)))
      (a / τ * ((cosh x * (e * cosh x + 1) - sinh x * (e * sinh x)) / (e * cosh x + 1) ^ 2)) x :=
    ((Real.hasDerivAt_sinh x).fun_div hD hD0).const_mul (a / τ)
  have h2 : HasDerivAt (fun y => a * s / τ * (cosh y / (e * cosh y + 1)))
      (a * s / τ * ((sinh x * (e * cosh x + 1) - cosh x * (e * sinh x)) / (e * cosh x + 1) ^ 2))
      x :=
    ((Real.hasDerivAt_cosh x).fun_div hD hD0).const_mul (a * s / τ)
  exact rtf_hasDerivAt_vec3 h1 h2

/-- The hyperbolic Kepler equation `t = τ (e sinh ξ + ξ)` has a global differentiable inverse
`ξ(t)` with `ξ(0) = 0` and `ξ'(t) = 1/(τ (e cosh ξ(t) + 1))`. -/
private theorem hyp_time_inverse {e τ : ℝ} (he : 0 ≤ e) (hτ : 0 < τ) :
    ∃ ξ : ℝ → ℝ, ξ 0 = 0 ∧ ∀ t, HasDerivAt ξ (τ * (e * cosh (ξ t) + 1))⁻¹ t := by
  have hTd : ∀ x, HasDerivAt (hypTime e τ) (τ * (e * cosh x + 1)) x := fun x =>
    (((Real.hasDerivAt_sinh x).const_mul e).add (hasDerivAt_id' x)).const_mul τ
  have hmono : StrictMono (hypTime e τ) := by
    intro x y hxy
    have h1 : e * sinh x ≤ e * sinh y := mul_le_mul_of_nonneg_left (Real.sinh_strictMono hxy).le he
    show τ * (e * sinh x + x) < τ * (e * sinh y + y)
    exact mul_lt_mul_of_pos_left (by linarith) hτ
  have hcont : Continuous (hypTime e τ) :=
    continuous_iff_continuousAt.2 fun x => (hTd x).continuousAt
  have hge : ∀ x, 0 ≤ x → τ * x ≤ hypTime e τ x := by
    intro x hx
    have h1 : 0 ≤ τ * (e * sinh x) :=
      mul_nonneg hτ.le (mul_nonneg he (Real.sinh_nonneg_iff.2 hx))
    show τ * x ≤ τ * (e * sinh x + x)
    rw [mul_add]
    linarith
  have hle : ∀ x, x ≤ 0 → hypTime e τ x ≤ τ * x := by
    intro x hx
    have h1 : τ * (e * sinh x) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hτ.le
        (mul_nonpos_of_nonneg_of_nonpos he (Real.sinh_nonpos_iff.2 hx))
    show τ * (e * sinh x + x) ≤ τ * x
    rw [mul_add]
    linarith
  have htop : Tendsto (hypTime e τ) atTop atTop :=
    tendsto_atTop_mono' atTop ((eventually_ge_atTop 0).mono hge) (tendsto_id.const_mul_atTop hτ)
  have hbot : Tendsto (hypTime e τ) atBot atBot :=
    tendsto_atBot_mono' atBot ((eventually_le_atBot 0).mono hle) (tendsto_id.const_mul_atBot hτ)
  have hsurj : Function.Surjective (hypTime e τ) := hcont.surjective htop hbot
  have hTξ : ∀ t, hypTime e τ ((StrictMono.orderIsoOfSurjective (hypTime e τ) hmono hsurj).symm t)
      = t := fun t => StrictMono.orderIsoOfSurjective_self_symm_apply (hypTime e τ) hmono hsurj t
  have hT0 : hypTime e τ 0 = 0 := by simp [hypTime]
  refine ⟨(StrictMono.orderIsoOfSurjective (hypTime e τ) hmono hsurj).symm, ?_, fun t => ?_⟩
  · exact hmono.injective (by rw [hTξ, hT0])
  · exact HasDerivAt.of_local_left_inverse
      (StrictMono.orderIsoOfSurjective (hypTime e τ) hmono hsurj).symm.continuous.continuousAt
      (hTd _) (mul_pos hτ (hypD_pos he _)).ne' (Eventually.of_forall hTξ)

/-- Along `ξ(t)`, the branch solves Newton's equation `m v̇ = κ r/|r|³` when `τ² κ = m a³`. -/
private theorem hyp_isKeplerMotion {m κ a s e τ : ℝ} (hm : 0 < m) (ha : 0 < a) (he : 0 ≤ e)
    (hs : e ^ 2 = 1 + s ^ 2) (hτ : 0 < τ) (hτ2 : τ ^ 2 * κ = m * a ^ 3) {ξ : ℝ → ℝ}
    (hξ : ∀ t, HasDerivAt ξ (τ * (e * cosh (ξ t) + 1))⁻¹ t) :
    IsKeplerMotion m (-κ) (fun t => hypPos a s e (ξ t)) (fun t => hypVel a s e τ (ξ t)) where
  ne_zero t := by
    show hypPos a s e (ξ t) ≠ 0
    intro h
    have hn := hypPos_norm ha.le he hs (ξ t)
    have hpos : 0 < a * (e * cosh (ξ t) + 1) := mul_pos ha (hypD_pos he (ξ t))
    rw [h] at hn
    rw [← hn] at hpos
    simp [keplerNorm] at hpos
  hasDerivAt_pos t := by
    show HasDerivAt (fun t => hypPos a s e (ξ t)) (hypVel a s e τ (ξ t)) t
    have h := (hasDerivAt_hypPos a s e (ξ t)).scomp t (hξ t)
    refine h.congr_deriv ?_
    rw [rtf_vec3_smul, hypVel]
    exact rtf_vec3_ext (by simp only [mul_inv, div_eq_mul_inv]; ring)
      (by simp only [mul_inv, div_eq_mul_inv]; ring) (by ring)
  hasDerivAt_vel t := by
    show HasDerivAt (fun t => hypVel a s e τ (ξ t))
      (-(-κ / (m * keplerNorm (hypPos a s e (ξ t)) ^ 3)) • hypPos a s e (ξ t)) t
    have hD := hypD_pos he (ξ t)
    have hX : m * (a * (e * cosh (ξ t) + 1)) ^ 3 ≠ 0 := (mul_pos hm (pow_pos (mul_pos ha hD) 3)).ne'
    have hY : τ ^ 2 * (e * cosh (ξ t) + 1) ^ 3 ≠ 0 := (mul_pos (pow_pos hτ 2) (pow_pos hD 3)).ne'
    have hscal : -(-κ / (m * (a * (e * cosh (ξ t) + 1)) ^ 3)) =
        (τ ^ 2 * (e * cosh (ξ t) + 1) ^ 3)⁻¹ := by
      rw [neg_div, neg_neg, inv_eq_one_div, div_eq_div_iff hX hY]
      linear_combination (e * cosh (ξ t) + 1) ^ 3 * hτ2
    have hcs : cosh (ξ t) * (e * cosh (ξ t) + 1) - sinh (ξ t) * (e * sinh (ξ t)) =
        cosh (ξ t) + e := by
      linear_combination e * Real.cosh_sq (ξ t)
    have hsc : sinh (ξ t) * (e * cosh (ξ t) + 1) - cosh (ξ t) * (e * sinh (ξ t)) = sinh (ξ t) := by
      ring
    rw [hypPos_norm ha.le he hs (ξ t), hscal]
    have h := (hasDerivAt_hypVel a s e τ he (ξ t)).scomp t (hξ t)
    refine h.congr_deriv ?_
    rw [hypPos, rtf_vec3_smul, rtf_vec3_smul, hcs, hsc]
    exact rtf_vec3_ext (by simp only [mul_inv, ← inv_pow, div_eq_mul_inv]; ring)
      (by simp only [mul_inv, ← inv_pow, div_eq_mul_inv]; ring) (by ring)

/-! ### The state at `t = 0` -/

private theorem hypPos_zero (a s e : ℝ) : hypPos a s e 0 = ![a * (1 + e), 0, 0] := by
  rw [hypPos, Real.cosh_zero, Real.sinh_zero, mul_zero]

private theorem hypVel_zero (a s e τ : ℝ) :
    hypVel a s e τ 0 = ![0, a * s / (τ * (e + 1)), 0] := by
  rw [hypVel, Real.cosh_zero, Real.sinh_zero, mul_one]
  exact rtf_vec3_ext (by ring) (by simp only [mul_inv, div_eq_mul_inv]; ring) rfl

private theorem hyp_energy_zero {m κ a s e τ : ℝ} (ha : 0 < a) (he : 0 ≤ e)
    (hs : e ^ 2 = 1 + s ^ 2) (hτ : 0 < τ) (hτ2 : τ ^ 2 * κ = m * a ^ 3) :
    keplerEnergy m (-κ) (hypPos a s e 0) (hypVel a s e τ 0) = κ / (2 * a) := by
  have hn : keplerNorm (hypPos a s e 0) = a * (e + 1) := by
    rw [hypPos_norm ha.le he hs, Real.cosh_zero, mul_one]
  have hU : (e + 1) * (e + 1)⁻¹ = 1 := mul_inv_cancel₀ (by linarith : (0 : ℝ) < e + 1).ne'
  have hT : τ * τ⁻¹ = 1 := mul_inv_cancel₀ hτ.ne'
  have hA : a * a⁻¹ = 1 := mul_inv_cancel₀ ha.ne'
  rw [keplerEnergy, hn, hypVel_zero, rtf_dot3]
  simp only [mul_inv, div_eq_mul_inv]
  linear_combination (-(m * a ^ 2 * τ⁻¹ ^ 2 * (e + 1)⁻¹ ^ 2) / 2) * hs
    + (m * a ^ 2 * τ⁻¹ ^ 2 * (e + 1)⁻¹ * (e - 1) / 2 + κ * a⁻¹ / 2) * hU
    + ((e + 1)⁻¹ * (e - 1) * a⁻¹ * κ * (τ * τ⁻¹ + 1) / 2) * hT
    - ((e + 1)⁻¹ * (e - 1) * a⁻¹ * τ⁻¹ ^ 2 / 2) * hτ2
    - ((e + 1)⁻¹ * (e - 1) * m * a ^ 2 * τ⁻¹ ^ 2 / 2) * hA

private theorem hyp_angularMomentum_zero (m a s e τ : ℝ) :
    keplerAngularMomentum m (hypPos a s e 0) (hypVel a s e τ 0) =
      ![0, 0, a * (1 + e) * (m * (a * s / (τ * (e + 1))))] := by
  rw [keplerAngularMomentum, hypPos_zero, hypVel_zero, rtf_vec3_smul, rtf_cross3]
  exact rtf_vec3_ext (by ring) (by ring) (by ring)

private theorem hyp_impact_zero {m κ a s e τ : ℝ} (hm : 0 < m) (ha : 0 < a) (hs0 : 0 < s)
    (he : 0 ≤ e) (hs : e ^ 2 = 1 + s ^ 2) (hτ : 0 < τ) (hτ2 : τ ^ 2 * κ = m * a ^ 3) :
    repulsiveImpactParameter m κ (hypPos a s e 0) (hypVel a s e τ 0) = a * s := by
  have hU : (e + 1) * (e + 1)⁻¹ = 1 := mul_inv_cancel₀ (by linarith : (0 : ℝ) < e + 1).ne'
  have hT : τ * τ⁻¹ = 1 := mul_inv_cancel₀ hτ.ne'
  have hA : a * a⁻¹ = 1 := mul_inv_cancel₀ ha.ne'
  have he1 : 0 < e + 1 := by linarith
  have hz : 0 < a * (1 + e) * (m * (a * s / (τ * (e + 1)))) :=
    mul_pos (mul_pos ha (by linarith)) (mul_pos hm (div_pos (mul_pos ha hs0) (mul_pos hτ he1)))
  have hLn : keplerNorm (keplerAngularMomentum m (hypPos a s e 0) (hypVel a s e τ 0)) =
      a * (1 + e) * (m * (a * s / (τ * (e + 1)))) := by
    rw [hyp_angularMomentum_zero]
    unfold keplerNorm
    rw [rtf_dot3, show ∀ z : ℝ, 0 * 0 + 0 * 0 + z * z = z * z from fun z => by ring,
      Real.sqrt_mul_self hz.le]
  have hsq : 2 * m * (κ / (2 * a)) = (m * a / τ) ^ 2 := by
    linear_combination (m * a⁻¹ * τ⁻¹ ^ 2) * hτ2 - (m * κ * a⁻¹ * (τ * τ⁻¹ + 1)) * hT
      + (m ^ 2 * a ^ 2 * τ⁻¹ ^ 2) * hA
  have hma : 0 < m * a / τ := div_pos (mul_pos hm ha) hτ
  rw [repulsiveImpactParameter, hyp_energy_zero ha he hs hτ hτ2, hLn, hsq, Real.sqrt_sq hma.le,
    div_eq_iff hma.ne']
  simp only [mul_inv, div_eq_mul_inv]
  linear_combination (a ^ 2 * m * s * τ⁻¹) * hU

/-! ### Existence of the trajectory family -/

/-- **Existence of repulsive Coulomb trajectories (CM-12.15).** For every mass `m > 0`, force
constant `κ > 0`, energy `E > 0` and impact parameter `b > 0` there is a global solution of
Newton's equation `m r̈ = κ r/|r|³` (CM-01 `IsKeplerMotion m (−κ)`) with energy `E`, nonzero
angular momentum and impact parameter `|L|/√(2mE) = b` (CM-12.13). -/
theorem repulsive_kepler_exists {m κ E b : ℝ} (hm : 0 < m) (hκ : 0 < κ) (hE : 0 < E)
    (hb : 0 < b) :
    ∃ r v : ℝ → Fin 3 → ℝ, IsKeplerMotion m (-κ) r v ∧
      keplerEnergy m (-κ) (r 0) (v 0) = E ∧ keplerAngularMomentum m (r 0) (v 0) ≠ 0 ∧
      repulsiveImpactParameter m κ (r 0) (v 0) = b := by
  obtain ⟨a, ha_def⟩ : ∃ a : ℝ, a = κ / (2 * E) := ⟨_, rfl⟩
  have ha : 0 < a := by rw [ha_def]; exact div_pos hκ (by linarith)
  obtain ⟨s, hs_def⟩ : ∃ s : ℝ, s = b / a := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs_def]; exact div_pos hb ha
  obtain ⟨e, he_def⟩ : ∃ e : ℝ, e = √(1 + s ^ 2) := ⟨_, rfl⟩
  have he : 0 ≤ e := by rw [he_def]; exact Real.sqrt_nonneg _
  have hes : e ^ 2 = 1 + s ^ 2 := by rw [he_def]; exact Real.sq_sqrt (by positivity)
  obtain ⟨τ, hτ_def⟩ : ∃ τ : ℝ, τ = √(m * a ^ 3 / κ) := ⟨_, rfl⟩
  have hτ : 0 < τ := by
    rw [hτ_def]; exact Real.sqrt_pos.2 (div_pos (mul_pos hm (pow_pos ha 3)) hκ)
  have hτ2 : τ ^ 2 * κ = m * a ^ 3 := by
    rw [hτ_def, Real.sq_sqrt (div_pos (mul_pos hm (pow_pos ha 3)) hκ).le,
      div_mul_cancel₀ _ hκ.ne']
  obtain ⟨ξ, hξ0, hξ⟩ := hyp_time_inverse he hτ
  have hEi : E * E⁻¹ = 1 := mul_inv_cancel₀ hE.ne'
  have hAi : a * a⁻¹ = 1 := mul_inv_cancel₀ ha.ne'
  have hEn : keplerEnergy m (-κ) (hypPos a s e 0) (hypVel a s e τ 0) = E := by
    rw [hyp_energy_zero ha he hes hτ hτ2, div_eq_iff (mul_pos two_pos ha).ne', ha_def]
    linear_combination -κ * hEi
  have hbn : repulsiveImpactParameter m κ (hypPos a s e 0) (hypVel a s e τ 0) = b := by
    rw [hyp_impact_zero hm ha hs0 he hes hτ hτ2, hs_def]
    linear_combination b * hAi
  refine ⟨fun t => hypPos a s e (ξ t), fun t => hypVel a s e τ (ξ t),
    hyp_isKeplerMotion hm ha he hes hτ hτ2 hξ, ?_, ?_, ?_⟩
  · show keplerEnergy m (-κ) (hypPos a s e (ξ 0)) (hypVel a s e τ (ξ 0)) = E
    rw [hξ0]
    exact hEn
  · show keplerAngularMomentum m (hypPos a s e (ξ 0)) (hypVel a s e τ (ξ 0)) ≠ 0
    rw [hξ0]
    intro hL
    have h := hbn
    rw [repulsiveImpactParameter, hL] at h
    simp [keplerNorm] at h
    linarith
  · show repulsiveImpactParameter m κ (hypPos a s e (ξ 0)) (hypVel a s e τ (ξ 0)) = b
    rw [hξ0]
    exact hbn

/-- **The map `b ↦ θ` along trajectories (CM-12.16).** For every `m, κ, E, b > 0` there is a
global repulsive Coulomb trajectory with energy `E` and impact parameter `b` whose scattering
angle (the angle between incoming and outgoing velocities, CM-12.12) is the deflection angle
`θ(b) = π − 2 arccos(1/√(1 + (2Eb/κ)²))` of CM-12.3. -/
theorem repulsive_scattering_family {m κ E b : ℝ} (hm : 0 < m) (hκ : 0 < κ) (hE : 0 < E)
    (hb : 0 < b) :
    ∃ r v : ℝ → Fin 3 → ℝ, IsKeplerMotion m (-κ) r v ∧
      keplerEnergy m (-κ) (r 0) (v 0) = E ∧ repulsiveImpactParameter m κ (r 0) (v 0) = b ∧
      repulsiveScatteringAngle m κ (r 0) (v 0) = deflectionAngle (√(1 + (2 * E * b / κ) ^ 2)) := by
  obtain ⟨r, v, hK, hEn, hL, hbn⟩ := repulsive_kepler_exists hm hκ hE hb
  have hE' : 0 < keplerEnergy m (-κ) (r 0) (v 0) := by rw [hEn]; exact hE
  obtain ⟨hθ, -⟩ := repulsive_rutherford_scattering hm hκ hK hE' hL
  rw [hEn, hbn] at hθ
  exact ⟨r, v, hK, hEn, hbn, hθ⟩

/-- **The map `θ ↦ b` from trajectories (CM-12.17).** Fix `m, κ, E > 0` and `θ ∈ (0, π)`. Some
global repulsive Coulomb trajectory of energy `E` is scattered through `θ`, with impact parameter
`(κ/2E) cot(θ/2)`; every trajectory of energy `E` with nonzero angular momentum scattered
through `θ` has impact parameter `(κ/2E) cot(θ/2)`; and the differential cross section of this
impact-parameter function at `θ` is `(κ/(4E))²/sin⁴(θ/2)` (CM-12.7). -/
theorem repulsive_impactParameter_of_angle {m κ E θ : ℝ} (hm : 0 < m) (hκ : 0 < κ)
    (hE : 0 < E) (hθ0 : 0 < θ) (hθπ : θ < π) :
    (∃ r v : ℝ → Fin 3 → ℝ, IsKeplerMotion m (-κ) r v ∧
        keplerEnergy m (-κ) (r 0) (v 0) = E ∧ repulsiveScatteringAngle m κ (r 0) (v 0) = θ ∧
        repulsiveImpactParameter m κ (r 0) (v 0) = impactParameter κ E θ) ∧
      (∀ r v : ℝ → Fin 3 → ℝ, IsKeplerMotion m (-κ) r v →
        keplerEnergy m (-κ) (r 0) (v 0) = E → keplerAngularMomentum m (r 0) (v 0) ≠ 0 →
        repulsiveScatteringAngle m κ (r 0) (v 0) = θ →
        repulsiveImpactParameter m κ (r 0) (v 0) = impactParameter κ E θ) ∧
      differentialCrossSection (impactParameter κ E) θ = (κ / (4 * E)) ^ 2 / sin (θ / 2) ^ 4 := by
  have hsin : 0 < sin (θ / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcos : 0 < cos (θ / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hbθ : 0 < impactParameter κ E θ := by
    unfold impactParameter
    rw [cot_eq_cos_div_sin]
    exact mul_pos (div_pos hκ (by linarith)) (div_pos hcos hsin)
  refine ⟨?_, ?_, rutherford_crossSection κ E θ hκ hE hθ0 hθπ⟩
  · obtain ⟨r, v, hK, hEn, hbn, hθ⟩ := repulsive_scattering_family hm hκ hE hbθ
    rw [deflectionAngle_impactParameter κ E θ hκ hE hθ0 hθπ] at hθ
    exact ⟨r, v, hK, hEn, hθ, hbn⟩
  · intro r v hK hEn hL hθ
    have hE' : 0 < keplerEnergy m (-κ) (r 0) (v 0) := by rw [hEn]; exact hE
    obtain ⟨-, -, -, -, himp, -⟩ := repulsive_rutherford_scattering hm hκ hK hE' hL
    rw [hEn, hθ] at himp
    exact himp.symm

end Coelestis.ClassicalMechanics
