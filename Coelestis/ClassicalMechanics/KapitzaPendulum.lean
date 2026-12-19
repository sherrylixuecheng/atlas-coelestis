import Coelestis.ClassicalMechanics.LagrangeDirichlet
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Kapitza pendulum in the leading high-frequency averaged model (CM-28)

A point mass `m` is attached to a massless rigid rod of length `l` in a uniform
gravitational field `g`. The pivot oscillates vertically with amplitude `a` and
angular frequency `ω`. The angle is measured from the upright configuration.
We take the leading high-frequency torque as model input: after the first
micromotion correction, the fast-phase term to average is
`-m a² ω² sin θ cos θ cos² φ`, where `φ` is the phase of the drive. This is the
product of the angle derivative of the drive torque and the leading fast angular
displacement at fixed slow angle. The model presumes drive frequency large
compared with `√(g/l)` and a small fast displacement. No averaging error bound or
stability statement for the exact periodically driven equation is asserted.

The mean of `cos² φ` over the cycle is 1/2, yielding the derivative of the
effective potential. Its difference from the upright value factors into
`(1 - cos θ)` times a continuous factor whose sign at zero gives the strict
minimum threshold. At equality, for positive mass, the gap is a nonpositive
quadratic in `1 - cos θ`, and it can vanish identically in the degenerate case.
The Lagrange–Dirichlet theorem then gives Lyapunov stability for solutions of
the averaged conservative system above threshold.
-/

set_option autoImplicit false

open Filter
open scoped Topology

namespace Coelestis.ClassicalMechanics

/-- The leading averaged potential, with angle measured from upright. -/
noncomputable def kapitzaPotential (m g l a ω θ : ℝ) : ℝ :=
  m * g * l * Real.cos θ + (m * a ^ 2 * ω ^ 2 / 4) * Real.sin θ ^ 2

/-- The effective potential generates the leading slow torque obtained by taking the
fast-phase mean of the micromotion correction and adding the gravitational torque. -/
theorem kapitza_potential_hasDerivAt (m g l a ω θ : ℝ) :
    HasDerivAt (kapitzaPotential m g l a ω)
      (-(m * g * l * Real.sin θ) +
        (m * a ^ 2 * ω ^ 2 * Real.sin θ * Real.cos θ) *
          ((∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos φ ^ 2) / (2 * Real.pi))) θ := by
  have hMean : ((∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos φ ^ 2) / (2 * Real.pi)) = 1 / 2 := by
    rw [integral_cos_sq]
    simp only [Real.sin_two_pi, Real.sin_zero, mul_zero, sub_zero, zero_add]
    field_simp [Real.pi_ne_zero]
  rw [hMean]
  convert ((Real.hasDerivAt_cos θ).const_mul (m * g * l)).add
    (((Real.hasDerivAt_sin θ).pow 2).const_mul (m * a ^ 2 * ω ^ 2 / 4)) using 1
  · rfl
  · norm_num
    ring

/-- The upright angle is a strict local minimum of the leading averaged potential
exactly when the squared peak pivot speed exceeds `2 * g * l`. -/
theorem kapitza_upright_strict_min_iff {m g l a ω : ℝ} (hm : 0 < m) :
    (∀ᶠ θ in 𝓝[≠] (0 : ℝ), kapitzaPotential m g l a ω 0 < kapitzaPotential m g l a ω θ) ↔
      2 * g * l < a ^ 2 * ω ^ 2 := by
  let d := m * a ^ 2 * ω ^ 2 / 4
  let factor := fun θ : ℝ => d * (1 + Real.cos θ) - m * g * l
  have hd : 0 ≤ d := div_nonneg (mul_nonneg (mul_nonneg hm.le (sq_nonneg a))
    (sq_nonneg ω)) (by norm_num)
  have hGap (θ : ℝ) : kapitzaPotential m g l a ω θ - kapitzaPotential m g l a ω 0 =
      (1 - Real.cos θ) * factor θ := by
    simp only [kapitzaPotential, Real.cos_zero, Real.sin_zero, zero_pow (by decide : 2 ≠ 0),
      mul_zero, add_zero, mul_one]
    rw [Real.sin_sq]
    dsimp [factor, d]
    ring
  have hFactorZero : factor 0 = (m / 2) * (a ^ 2 * ω ^ 2 - 2 * g * l) := by
    dsimp [factor, d]
    rw [Real.cos_zero]
    ring
  constructor
  · intro hMin
    by_contra! hDrive
    have hZero : factor 0 ≤ 0 := by
      rw [hFactorZero]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hDrive)
    have hGlobal (θ : ℝ) : kapitzaPotential m g l a ω θ ≤ kapitzaPotential m g l a ω 0 := by
      have hFactor : factor θ ≤ factor 0 := by
        dsimp [factor]
        rw [Real.cos_zero]
        exact sub_le_sub_right
          (mul_le_mul_of_nonneg_left (add_le_add_right (Real.cos_le_one θ) 1) hd) _
      have := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (Real.cos_le_one θ))
        (hFactor.trans hZero)
      rw [← hGap θ] at this
      exact sub_nonpos.mp this
    obtain ⟨r, hr, hBall⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hMin)
    have hrHalf : 0 < r / 2 := by positivity
    exact (not_lt_of_ge (hGlobal (r / 2))) (hBall (y := r / 2) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hrHalf]
      linarith) hrHalf.ne')
  · intro hDrive
    have hZero : 0 < factor 0 := by
      rw [hFactorZero]
      exact mul_pos (by positivity) (sub_pos.mpr hDrive)
    have hContinuous : Continuous factor := by
      unfold factor
      fun_prop
    have hPositive : ∀ᶠ θ in 𝓝 (0 : ℝ), 0 < factor θ :=
      hContinuous.continuousAt.eventually (eventually_gt_nhds hZero)
    rw [eventually_nhdsWithin_iff]
    have hNear : ∀ᶠ θ in 𝓝 (0 : ℝ), dist θ 0 < Real.pi :=
      Metric.eventually_nhds_iff.mpr ⟨Real.pi, Real.pi_pos, fun _ h => h⟩
    filter_upwards [hPositive, hNear] with θ hFactor hDist hne
    rw [Real.dist_eq, sub_zero] at hDist
    have hCos : Real.cos θ < 1 := by
      simpa using Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) (y := |θ|)
        le_rfl hDist.le (abs_pos.mpr hne)
    exact sub_pos.mp (by rw [hGap]; exact mul_pos (sub_pos.mpr hCos) hFactor)

/-- Above threshold, all global solutions of the leading averaged Newton equation
starting close to the upright equilibrium stay close in angle and momentum. The
positive moment of inertia is `m * l ^ 2`. -/
theorem kapitza_upright_stable {m g l a ω : ℝ} (hm : 0 < m) (hl : 0 < l)
    (hDrive : 2 * g * l < a ^ 2 * ω ^ 2) :
    ∀ ε > 0, ∃ δ > 0, ∀ q p : ℝ → EuclideanSpace ℝ (Fin 1),
      IsNewtonSolution (m * l ^ 2) (fun x => kapitzaPotential m g l a ω (x 0)) q p →
      ‖q 0‖ + ‖p 0‖ < δ → ∀ t, 0 ≤ t → ‖q t‖ + ‖p t‖ < ε := by
  let coord : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 1 => ℝ) 0
  have hPotential : Differentiable ℝ (kapitzaPotential m g l a ω) :=
    fun θ => (kapitza_potential_hasDerivAt m g l a ω θ).differentiableAt
  have hMin := (kapitza_upright_strict_min_iff hm).mpr hDrive
  rw [eventually_nhdsWithin_iff] at hMin
  have hCoord : Tendsto coord (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using
      (coord.continuous.continuousAt (x := (0 : EuclideanSpace ℝ (Fin 1)))).tendsto
  have hLocal : ∀ᶠ x in 𝓝[≠] (0 : EuclideanSpace ℝ (Fin 1)),
      kapitzaPotential m g l a ω 0 < kapitzaPotential m g l a ω (x 0) := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [hCoord.eventually hMin] with x hx hne
    change coord x ≠ 0 → _ at hx
    refine hx (fun hz => ?_)
    change x 0 = 0 at hz
    apply hne
    ext j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    exact hz
  have hU : Differentiable ℝ (fun x : EuclideanSpace ℝ (Fin 1) =>
      kapitzaPotential m g l a ω (x 0)) := hPotential.comp coord.differentiable
  have hStable := lagrangeDirichlet_stable (q₀ := (0 : EuclideanSpace ℝ (Fin 1)))
    (mul_pos hm (sq_pos_of_pos hl)) hU (by simpa using hLocal)
  simpa only [sub_zero] using hStable

end Coelestis.ClassicalMechanics
