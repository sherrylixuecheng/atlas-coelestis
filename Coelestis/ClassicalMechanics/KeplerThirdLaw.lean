import Coelestis.ClassicalMechanics.Kepler
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# CM-01 extension · Kepler's third law for a bound Kepler orbit (proof)

**Theory.** For a bound orbit of the Kepler problem (`k > 0`, `m > 0`, `L ≠ 0`, energy `E < 0`, so
eccentricity `e < 1`), the semi-major axis is `a = -k / (2E)` and the time `T` of one full
revolution satisfies `T² = 4π² m a³ / k`, equivalently `T = 2π √(m a³ / k)` (Kepler's third law
for a particle about a fixed centre of force; with `k = G M m` this reads `T² = 4π² a³ / (G M)`).
As a separate result the file evaluates the integral behind it:
`∫₀^{2π} dφ / (1 + e cos φ)² = 2π / (1 - e²)^{3/2}` for `0 ≤ e < 1`.

**Setting.** That of CM-01 (`Coelestis.ClassicalMechanics.Kepler`): a trajectory `r, v : ℝ → ℝ³`
with `IsKeplerMotion m k r v`, conserved angular momentum `L`, Laplace–Runge–Lenz vector `A` and
energy `E`, all evaluated at `t = 0`.

**What "one full revolution" means here (fixed reading).** A function `θ : ℝ → ℝ` is a continuous
polar angle of the particle in the orbital plane, measured from the pericentre direction `A` and
increasing in the sense of `L`. This is encoded by two hypotheses:
* `hAngle`: `r(t) · A = |r(t)| |A| cos θ(t)` for all `t` (the angle between `r(t)` and `A`, as in
  CM-01's `kepler_orbit_polar`; when `A = 0`, a circular orbit, it constrains nothing);
* `hAngularSpeed`: `θ` is differentiable with `θ'(t) = |r(t) × v(t)| / |r(t)|²`, the kinematic
  angular speed of the position vector (no dynamics is assumed in this hypothesis).
A time `T` is the duration of one full revolution starting at `t₀` when
`θ(t₀ + T) = θ(t₀) + 2π` (hypothesis `hTurn`). Positivity of `T` is proved, not assumed.

**Assumptions** (explicit hypotheses): `0 < m`, `0 < k`, `L ≠ 0`, `E < 0`, `IsKeplerMotion`,
`hAngle`, `hAngularSpeed`, `hTurn`.

**Proof sketch.** CM-01 gives the polar orbit `|r| = p / (1 + e cos θ)`, `p = |L|²/(m k)`, the
areal velocity `|r × v| = |L| / m`, `e² = 1 + 2 E |L|²/(m k²)` and `e < 1`. Hence
`θ' = (|L|/m) (1 + e cos θ)² / p²`. An explicit global primitive `G` of `1/(1 + e cos φ)²`,
built from the eccentric-anomaly function `φ - 2 arctan(β sin φ / (1 + β cos φ))` with
`β = e / (1 + √(1 - e²))` and the derivative of `sin φ / (1 + e cos φ)`, satisfies
`G(φ + 2π) = G(φ) + 2π / (1 - e²)^{3/2}`. Then `G(θ(t)) - (|L| / (m p²)) t` has derivative
zero, so `(|L| / (m p²)) T = 2π / (1 - e²)^{3/2}`; with `1 - e² = -2 E |L|²/(m k²)` this is the
third law.

**Not covered.** That `T` is the least period of the trajectory, or that `(r, v)` itself recurs
after `T` (a different reading of "period": time-periodicity of the state rather than one turn
of the polar angle); the existence of a polar angle `θ` with the two hypotheses for a given motion
(it is assumed, not constructed); Kepler's equation for the time dependence along the orbit; the
two-body problem with reduced mass; unbound (parabolic and hyperbolic) orbits.

Catalogue id: CM-63 (extension of CM-01). Written by Claude Opus 5.5 medium.
Statements in `CoelestisStatements/ClassicalMechanics/KeplerThirdLaw.lean`.
-/

namespace Coelestis.ClassicalMechanics

open Matrix

/-- Semi-major axis `a = -k / (2 E)` of a bound Kepler orbit with energy `E < 0`. -/
noncomputable def keplerSemiMajorAxis (k E : ℝ) : ℝ := -k / (2 * E)

/-! ### A global primitive of `1 / (1 + e cos φ)²` -/

/-- Primitive of `1 / (1 + e cos φ)²` for `0 ≤ e < 1`, with `s = √(1 - e²)` and
`β = e / (1 + s)`. -/
private noncomputable def keplerPrim (e s β φ : ℝ) : ℝ :=
  (φ - 2 * Real.arctan (β * Real.sin φ / (1 + β * Real.cos φ))) / s ^ 3 -
    e * Real.sin φ / (s ^ 2 * (1 + e * Real.cos φ))

private theorem one_add_mul_cos_pos {e : ℝ} (he0 : 0 ≤ e) (he1 : e < 1) (φ : ℝ) :
    0 < 1 + e * Real.cos φ := by
  nlinarith [mul_nonneg he0 (by linarith [Real.neg_one_le_cos φ] : (0 : ℝ) ≤ Real.cos φ + 1)]

private theorem exists_anomaly_params {e : ℝ} (he0 : 0 ≤ e) (he1 : e < 1) :
    ∃ s β : ℝ, s = √(1 - e ^ 2) ∧ s ^ 2 = 1 - e ^ 2 ∧ 0 < s ∧ β * (1 + s) = e ∧
      β ^ 2 * (1 + s) = 1 - s ∧ 0 ≤ β ∧ β < 1 := by
  have h1 : 0 < 1 - e ^ 2 := by nlinarith
  have hs : 0 < √(1 - e ^ 2) := Real.sqrt_pos.mpr h1
  have hs2 : √(1 - e ^ 2) ^ 2 = 1 - e ^ 2 := Real.sq_sqrt h1.le
  have hβ : e / (1 + √(1 - e ^ 2)) * (1 + √(1 - e ^ 2)) = e :=
    div_mul_cancel₀ e (by positivity)
  have hβs : (e / (1 + √(1 - e ^ 2))) ^ 2 * (1 + √(1 - e ^ 2)) = 1 - √(1 - e ^ 2) := by
    have h : (1 + √(1 - e ^ 2)) *
        ((e / (1 + √(1 - e ^ 2))) ^ 2 * (1 + √(1 - e ^ 2)) - (1 - √(1 - e ^ 2))) = 0 := by
      linear_combination (e / (1 + √(1 - e ^ 2)) * (1 + √(1 - e ^ 2)) + e) * hβ + hs2
    rcases mul_eq_zero.mp h with h | h
    · linarith
    · linarith
  refine ⟨√(1 - e ^ 2), e / (1 + √(1 - e ^ 2)), rfl, hs2, hs, hβ, hβs,
    div_nonneg he0 (by positivity), ?_⟩
  rw [div_lt_one (by positivity)]
  linarith

/-- The eccentric-anomaly function `u(φ) = φ - 2 arctan(β sin φ / (1 + β cos φ))` has
derivative `s / (1 + e cos φ)`. -/
private theorem hasDerivAt_anomaly {e s β : ℝ} (he0 : 0 ≤ e) (he1 : e < 1) (hs : 0 < s)
    (hβ : β * (1 + s) = e) (hβs : β ^ 2 * (1 + s) = 1 - s) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (φ : ℝ) :
    HasDerivAt (fun x => x - 2 * Real.arctan (β * Real.sin x / (1 + β * Real.cos x)))
      (s / (1 + e * Real.cos φ)) φ := by
  have hD1 : 0 < 1 + β * Real.cos φ := one_add_mul_cos_pos hβ0 hβ1 φ
  have hDe : 0 < 1 + e * Real.cos φ := one_add_mul_cos_pos he0 he1 φ
  have hD1ne : 1 + β * Real.cos φ ≠ 0 := hD1.ne'
  have hN : 0 < 1 + 2 * β * Real.cos φ + β ^ 2 := by
    nlinarith [mul_nonneg hβ0 (by linarith [Real.neg_one_le_cos φ] : (0 : ℝ) ≤ Real.cos φ + 1),
      sq_pos_of_pos (sub_pos.mpr hβ1)]
  have hNne : 1 + 2 * β * Real.cos φ + β ^ 2 ≠ 0 := hN.ne'
  have hq : HasDerivAt (fun x => β * Real.sin x / (1 + β * Real.cos x))
      ((β * Real.cos φ + β ^ 2) / (1 + β * Real.cos φ) ^ 2) φ := by
    have h1 : HasDerivAt (fun x => β * Real.sin x) (β * Real.cos φ) φ :=
      (Real.hasDerivAt_sin φ).const_mul β
    have h2 : HasDerivAt (fun x => 1 + β * Real.cos x) (β * -Real.sin φ) φ :=
      ((Real.hasDerivAt_cos φ).const_mul β).const_add 1
    refine (h1.fun_div h2 hD1ne).congr_deriv ?_
    rw [div_left_inj₀ (pow_ne_zero 2 hD1ne)]
    linear_combination β ^ 2 * Real.sin_sq_add_cos_sq φ
  have hsq : 1 + (β * Real.sin φ / (1 + β * Real.cos φ)) ^ 2 =
      (1 + 2 * β * Real.cos φ + β ^ 2) / (1 + β * Real.cos φ) ^ 2 := by
    rw [div_pow, one_add_div (pow_ne_zero 2 hD1ne), div_left_inj₀ (pow_ne_zero 2 hD1ne)]
    linear_combination β ^ 2 * Real.sin_sq_add_cos_sq φ
  refine ((hasDerivAt_id' φ).fun_sub (hq.arctan.const_mul 2)).congr_deriv ?_
  rw [hsq]
  have hfrac : 1 - 2 * (1 / ((1 + 2 * β * Real.cos φ + β ^ 2) / (1 + β * Real.cos φ) ^ 2) *
      ((β * Real.cos φ + β ^ 2) / (1 + β * Real.cos φ) ^ 2)) =
      (1 - β ^ 2) / (1 + 2 * β * Real.cos φ + β ^ 2) := by
    first | (field_simp; ring) | field_simp
  rw [hfrac, div_eq_div_iff hNne hDe.ne']
  linear_combination (-(1 - β ^ 2) * Real.cos φ) * hβ - (1 + β * Real.cos φ) * hβs

private theorem hasDerivAt_keplerPrim {e s β : ℝ} (he0 : 0 ≤ e) (he1 : e < 1)
    (hs2 : s ^ 2 = 1 - e ^ 2) (hs : 0 < s) (hβ : β * (1 + s) = e)
    (hβs : β ^ 2 * (1 + s) = 1 - s) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (φ : ℝ) :
    HasDerivAt (keplerPrim e s β) (1 / (1 + e * Real.cos φ) ^ 2) φ := by
  have hDe : 0 < 1 + e * Real.cos φ := one_add_mul_cos_pos he0 he1 φ
  have hDene : 1 + e * Real.cos φ ≠ 0 := hDe.ne'
  have hs0 : s ≠ 0 := hs.ne'
  have hu := (hasDerivAt_anomaly he0 he1 hs hβ hβs hβ0 hβ1 φ).div_const (s ^ 3)
  have hw : HasDerivAt (fun x => e * Real.sin x / (s ^ 2 * (1 + e * Real.cos x)))
      (s ^ 2 * e * (Real.cos φ + e) / (s ^ 2 * (1 + e * Real.cos φ)) ^ 2) φ := by
    have h1 : HasDerivAt (fun x => e * Real.sin x) (e * Real.cos φ) φ :=
      (Real.hasDerivAt_sin φ).const_mul e
    have h2 : HasDerivAt (fun x => s ^ 2 * (1 + e * Real.cos x)) (s ^ 2 * (e * -Real.sin φ)) φ :=
      (((Real.hasDerivAt_cos φ).const_mul e).const_add 1).const_mul (s ^ 2)
    have hd : s ^ 2 * (1 + e * Real.cos φ) ≠ 0 := mul_ne_zero (pow_ne_zero 2 hs0) hDene
    refine (h1.fun_div h2 hd).congr_deriv ?_
    rw [div_left_inj₀ (pow_ne_zero 2 hd)]
    linear_combination (s ^ 2 * e ^ 2) * Real.sin_sq_add_cos_sq φ
  show HasDerivAt (fun x => (x - 2 * Real.arctan (β * Real.sin x / (1 + β * Real.cos x))) / s ^ 3 -
    e * Real.sin x / (s ^ 2 * (1 + e * Real.cos x))) _ φ
  refine (hu.fun_sub hw).congr_deriv ?_
  have h : s / (1 + e * Real.cos φ) / s ^ 3 -
      s ^ 2 * e * (Real.cos φ + e) / (s ^ 2 * (1 + e * Real.cos φ)) ^ 2 =
      (1 - e ^ 2) / s ^ 2 / (1 + e * Real.cos φ) ^ 2 := by
    first | (field_simp; ring) | field_simp
  rw [h, ← hs2, div_self (pow_ne_zero 2 hs0)]

private theorem keplerPrim_add_two_pi (e s β φ : ℝ) :
    keplerPrim e s β (φ + 2 * Real.pi) = keplerPrim e s β φ + 2 * Real.pi / s ^ 3 := by
  simp only [keplerPrim, Real.sin_add_two_pi, Real.cos_add_two_pi]
  ring

/-- **The orbit integral.** For `0 ≤ e < 1`,
`∫₀^{2π} dφ / (1 + e cos φ)² = 2π / (1 - e²)^{3/2}` (written with `√(1 - e²)³`). -/
theorem integral_inv_one_add_mul_cos_sq {e : ℝ} (he0 : 0 ≤ e) (he1 : e < 1) :
    ∫ φ in (0 : ℝ)..2 * Real.pi, 1 / (1 + e * Real.cos φ) ^ 2 =
      2 * Real.pi / √(1 - e ^ 2) ^ 3 := by
  obtain ⟨s, β, rfl, hs2, hs, hβ, hβs, hβ0, hβ1⟩ := exists_anomaly_params he0 he1
  have hcont : Continuous (fun φ => 1 / (1 + e * Real.cos φ) ^ 2) :=
    continuous_const.div₀ ((continuous_const.add (continuous_const.mul Real.continuous_cos)).pow 2)
      fun φ => pow_ne_zero 2 (one_add_mul_cos_pos he0 he1 φ).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun φ _ => hasDerivAt_keplerPrim he0 he1 hs2 hs hβ hβs hβ0 hβ1 φ)
    (hcont.intervalIntegrable 0 (2 * Real.pi))]
  have h := keplerPrim_add_two_pi e (√(1 - e ^ 2)) β 0
  rw [zero_add] at h
  rw [h]
  ring

/-! ### From the orbit to the period -/

private theorem keplerNorm_nonneg_aux (x : Fin 3 → ℝ) : 0 ≤ keplerNorm x := Real.sqrt_nonneg _

private theorem keplerNorm_pos_aux {x : Fin 3 → ℝ} (h : x ≠ 0) : 0 < keplerNorm x := by
  unfold keplerNorm
  refine Real.sqrt_pos.mpr (lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)) ?_)
  intro h'
  exact h (dotProduct_self_eq_zero.mp h'.symm)

/-- Real-variable core: polar orbit `ρ = p / (1 + e cos θ)` with `p = ℓ²/(m k)`, angular speed
`θ' = (ℓ / m) / ρ²`, and one turn of `θ` in time `T`. -/
private theorem kepler_period_core {m k ℓ e E : ℝ} (hm : 0 < m) (hk : 0 < k) (hℓ : 0 < ℓ)
    (he0 : 0 ≤ e) (he1 : e < 1) (hE : E < 0)
    (hesq : e ^ 2 = 1 + 2 * E * ℓ ^ 2 / (m * k ^ 2)) (θ ρ : ℝ → ℝ)
    (hρ : ∀ t, ρ t = (ℓ ^ 2 / (m * k)) / (1 + e * Real.cos (θ t)))
    (hθ : ∀ t, HasDerivAt θ (ℓ / m / ρ t ^ 2) t) (t₀ T : ℝ)
    (hTurn : θ (t₀ + T) = θ t₀ + 2 * Real.pi) :
    0 < T ∧ T ^ 2 = 4 * Real.pi ^ 2 * m * (-k / (2 * E)) ^ 3 / k := by
  obtain ⟨s, β, -, hs2, hs, hβ, hβs, hβ0, hβ1⟩ := exists_anomaly_params he0 he1
  have hm0 : m ≠ 0 := hm.ne'
  have hk0 : k ≠ 0 := hk.ne'
  have hℓ0 : ℓ ≠ 0 := hℓ.ne'
  have hE0 : E ≠ 0 := hE.ne
  have hs0 : s ≠ 0 := hs.ne'
  obtain ⟨c, hc_def⟩ : ∃ c : ℝ, c = ℓ / m / (ℓ ^ 2 / (m * k)) ^ 2 := ⟨_, rfl⟩
  have hc : 0 < c := by rw [hc_def]; positivity
  have hh : ∀ t, HasDerivAt (fun x => keplerPrim e s β (θ x) - c * x) 0 t := by
    intro t
    have hD : 1 + e * Real.cos (θ t) ≠ 0 := (one_add_mul_cos_pos he0 he1 (θ t)).ne'
    refine (((hasDerivAt_keplerPrim he0 he1 hs2 hs hβ hβs hβ0 hβ1 (θ t)).comp t (hθ t)).fun_sub
      ((hasDerivAt_id' t).const_mul c)).congr_deriv ?_
    rw [hρ t, hc_def]
    first | (field_simp; ring) | field_simp
  have hconst : keplerPrim e s β (θ (t₀ + T)) - c * (t₀ + T) =
      keplerPrim e s β (θ t₀) - c * t₀ :=
    is_const_of_deriv_eq_zero (fun t => (hh t).differentiableAt) (fun t => (hh t).deriv)
      (t₀ + T) t₀
  rw [hTurn, keplerPrim_add_two_pi] at hconst
  have hcT : c * T = 2 * Real.pi / s ^ 3 := by linear_combination (-1 : ℝ) * hconst
  have hrhs : 0 < 2 * Real.pi / s ^ 3 := by positivity
  have hTpos : 0 < T := by
    by_contra hT
    push_neg at hT
    nlinarith
  have hs2' : s ^ 2 = -(2 * E * ℓ ^ 2 / (m * k ^ 2)) := by rw [hs2, hesq]; ring
  have hT2 : T ^ 2 * (c ^ 2 * (s ^ 2) ^ 3) = (2 * Real.pi) ^ 2 := by
    have h1 : T ^ 2 * (c ^ 2 * (s ^ 2) ^ 3) = (c * T) ^ 2 * (s ^ 3) ^ 2 := by ring
    rw [h1, hcT]
    first | (field_simp; ring) | field_simp
  have hK : c ^ 2 * (s ^ 2) ^ 3 = -8 * E ^ 3 / (m * k ^ 2) := by
    rw [hs2', hc_def]
    first | (field_simp; ring) | field_simp
  rw [hK] at hT2
  have hKne : -8 * E ^ 3 / (m * k ^ 2) ≠ 0 :=
    div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hE0)) (by positivity)
  refine ⟨hTpos, ?_⟩
  rw [eq_div_of_mul_eq hKne hT2]
  first | (field_simp; ring) | field_simp

private theorem kepler_period_aux {m k : ℝ} (hm : 0 < m) (hk : 0 < k) {r v : ℝ → Fin 3 → ℝ}
    (hK : IsKeplerMotion m k r v) (hL : keplerAngularMomentum m (r 0) (v 0) ≠ 0)
    (hBound : keplerEnergy m k (r 0) (v 0) < 0) (θ : ℝ → ℝ)
    (hAngle : ∀ t, r t ⬝ᵥ laplaceRungeLenz m k (r 0) (v 0) =
      keplerNorm (r t) * keplerNorm (laplaceRungeLenz m k (r 0) (v 0)) * Real.cos (θ t))
    (hAngularSpeed : ∀ t, HasDerivAt θ (keplerNorm (r t ⨯₃ v t) / keplerNorm (r t) ^ 2) t)
    (t₀ T : ℝ) (hTurn : θ (t₀ + T) = θ t₀ + 2 * Real.pi) :
    0 < T ∧ T ^ 2 =
      4 * Real.pi ^ 2 * m * keplerSemiMajorAxis k (keplerEnergy m k (r 0) (v 0)) ^ 3 / k := by
  have hℓ : 0 < keplerNorm (keplerAngularMomentum m (r 0) (v 0)) := keplerNorm_pos_aux hL
  have he0 : 0 ≤ keplerNorm (laplaceRungeLenz m k (r 0) (v 0)) / (m * k) :=
    div_nonneg (keplerNorm_nonneg_aux _) (mul_pos hm hk).le
  have he1 := (kepler_eccentricity_lt_one_iff hm hk hK hL).2 hBound
  have hθ : ∀ t, HasDerivAt θ
      (keplerNorm (keplerAngularMomentum m (r 0) (v 0)) / m / keplerNorm (r t) ^ 2) t := by
    intro t
    have harea := kepler_arealVelocity_const hm hK t
    have h : keplerNorm (r t ⨯₃ v t) = keplerNorm (keplerAngularMomentum m (r 0) (v 0)) / m := by
      have hm0 : m ≠ 0 := hm.ne'
      calc keplerNorm (r t ⨯₃ v t) = 2 * (keplerNorm (r t ⨯₃ v t) / 2) := by ring
        _ = 2 * (keplerNorm (keplerAngularMomentum m (r 0) (v 0)) / (2 * m)) := by rw [harea]
        _ = keplerNorm (keplerAngularMomentum m (r 0) (v 0)) / m := by
          first | (field_simp; ring) | field_simp
    exact (hAngularSpeed t).congr_deriv (by rw [h])
  exact kepler_period_core hm hk hℓ he0 he1 hBound (kepler_eccentricity_sq hm hk hK) θ
    (fun t => keplerNorm (r t)) (fun t => (kepler_orbit_polar hm hk hK hL t (θ t) (hAngle t)).2)
    hθ t₀ T hTurn

/-- **Kepler's third law.** For a bound Kepler orbit (`m, k > 0`, `L ≠ 0`, `E < 0`), let `θ` be a
continuous polar angle in the orbital plane measured from the pericentre direction `A`
(`r · A = |r| |A| cos θ`) and turning with the angular speed `θ' = |r × v| / |r|²` of the
position vector. If `θ` advances by `2π` between `t₀` and `t₀ + T`, then
`T² = 4π² m a³ / k` with semi-major axis `a = -k / (2E)`. -/
theorem kepler_third_law {m k : ℝ} (hm : 0 < m) (hk : 0 < k) {r v : ℝ → Fin 3 → ℝ}
    (hK : IsKeplerMotion m k r v) (hL : keplerAngularMomentum m (r 0) (v 0) ≠ 0)
    (hBound : keplerEnergy m k (r 0) (v 0) < 0) (θ : ℝ → ℝ)
    (hAngle : ∀ t, r t ⬝ᵥ laplaceRungeLenz m k (r 0) (v 0) =
      keplerNorm (r t) * keplerNorm (laplaceRungeLenz m k (r 0) (v 0)) * Real.cos (θ t))
    (hAngularSpeed : ∀ t, HasDerivAt θ (keplerNorm (r t ⨯₃ v t) / keplerNorm (r t) ^ 2) t)
    (t₀ T : ℝ) (hTurn : θ (t₀ + T) = θ t₀ + 2 * Real.pi) :
    T ^ 2 = 4 * Real.pi ^ 2 * m * keplerSemiMajorAxis k (keplerEnergy m k (r 0) (v 0)) ^ 3 / k :=
  (kepler_period_aux hm hk hK hL hBound θ hAngle hAngularSpeed t₀ T hTurn).2

/-- **Kepler's third law (period form).** Under the hypotheses of `kepler_third_law`, the time of
one revolution is `T = 2π √(m a³ / k)`, with `a = -k / (2E)`. -/
theorem kepler_period_eq {m k : ℝ} (hm : 0 < m) (hk : 0 < k) {r v : ℝ → Fin 3 → ℝ}
    (hK : IsKeplerMotion m k r v) (hL : keplerAngularMomentum m (r 0) (v 0) ≠ 0)
    (hBound : keplerEnergy m k (r 0) (v 0) < 0) (θ : ℝ → ℝ)
    (hAngle : ∀ t, r t ⬝ᵥ laplaceRungeLenz m k (r 0) (v 0) =
      keplerNorm (r t) * keplerNorm (laplaceRungeLenz m k (r 0) (v 0)) * Real.cos (θ t))
    (hAngularSpeed : ∀ t, HasDerivAt θ (keplerNorm (r t ⨯₃ v t) / keplerNorm (r t) ^ 2) t)
    (t₀ T : ℝ) (hTurn : θ (t₀ + T) = θ t₀ + 2 * Real.pi) :
    T = 2 * Real.pi *
      √(m * keplerSemiMajorAxis k (keplerEnergy m k (r 0) (v 0)) ^ 3 / k) := by
  obtain ⟨hTpos, hT2⟩ := kepler_period_aux hm hk hK hL hBound θ hAngle hAngularSpeed t₀ T hTurn
  have hsplit : 4 * Real.pi ^ 2 * m * keplerSemiMajorAxis k (keplerEnergy m k (r 0) (v 0)) ^ 3 / k
      = (2 * Real.pi) ^ 2 *
        (m * keplerSemiMajorAxis k (keplerEnergy m k (r 0) (v 0)) ^ 3 / k) := by ring
  rw [← Real.sqrt_sq hTpos.le, hT2, hsplit, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by positivity)]

end Coelestis.ClassicalMechanics
