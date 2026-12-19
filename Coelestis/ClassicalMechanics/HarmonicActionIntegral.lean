import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# The physical harmonic-oscillator action (CM-41)

Scale canonical position and momentum reciprocally by the square root of mω.
The Jacobian in ordered coordinates (θ, J) is one, so the physical phase-area
element agrees with the action-angle element. The normalized cycle integral of
p dq gives J and the physical Hamiltonian evaluated on the cycle is ωJ.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics

/-- Position on a positive-action oscillator orbit, in physical coordinates. -/
noncomputable def harmonicActionPosition (m ω J θ : ℝ) : ℝ :=
  Real.sqrt (2 * J) / Real.sqrt (m * ω) * Real.cos θ

/-- Momentum on the same orbit, with the angle increasing in Hamiltonian time. -/
noncomputable def harmonicActionMomentum (m ω J θ : ℝ) : ℝ :=
  -(Real.sqrt (2 * J) * Real.sqrt (m * ω) * Real.sin θ)

/-- The physical oscillator action-angle map has canonical Jacobian in the order (θ, J). -/
theorem harmonic_action_angle_jacobian (m ω J θ : ℝ)
    (hmω : 0 < m * ω) (hJ : 0 < J) :
    deriv (harmonicActionPosition m ω J) θ *
        deriv (fun j => harmonicActionMomentum m ω j θ) J -
      deriv (fun j => harmonicActionPosition m ω j θ) J *
        deriv (harmonicActionMomentum m ω J) θ = 1 := by
  let s := Real.sqrt (m * ω)
  let R := Real.sqrt (2 * J)
  have hs : s ≠ 0 := (Real.sqrt_pos.mpr hmω).ne'
  have hR0 : 0 < 2 * J := by positivity
  have hR : R ≠ 0 := (Real.sqrt_pos.mpr hR0).ne'
  have hRadius : HasDerivAt (fun j : ℝ => Real.sqrt (2 * j)) R⁻¹ J := by
    have h := ((hasDerivAt_id' J).const_mul 2).sqrt hR0.ne'
    exact h.congr_deriv (by change 2 * 1 / (2 * R) = R⁻¹; field_simp)
  have hQt : HasDerivAt (harmonicActionPosition m ω J) (R / s * -Real.sin θ) θ :=
    (Real.hasDerivAt_cos θ).const_mul (R / s)
  have hPt : HasDerivAt (harmonicActionMomentum m ω J) (-(R * s * Real.cos θ)) θ := by
    exact ((Real.hasDerivAt_sin θ).const_mul (R * s)).fun_neg
  have hQj := (hRadius.div_const s).mul_const (Real.cos θ)
  have hPj := ((hRadius.mul_const s).mul_const (Real.sin θ)).fun_neg
  rw [hQt.deriv, hPt.deriv,
    show deriv (fun j => harmonicActionPosition m ω j θ) J = _ from hQj.deriv,
    show deriv (fun j => harmonicActionMomentum m ω j θ) J = _ from hPj.deriv]
  calc
    _ = Real.sin θ ^ 2 + Real.cos θ ^ 2 := by field_simp; ring
    _ = 1 := Real.sin_sq_add_cos_sq θ

/-- Integrating physical p dq over one orbit gives 2πJ and the orbit energy is ωJ. -/
theorem harmonic_action_integral_and_energy (m ω J θ : ℝ)
    (hm : 0 < m) (hω : 0 < ω) (hJ : 0 ≤ J) :
    (∫ φ in (0 : ℝ)..(2 * Real.pi),
      harmonicActionMomentum m ω J φ * deriv (harmonicActionPosition m ω J) φ) /
        (2 * Real.pi) = J ∧
      harmonicActionMomentum m ω J θ ^ 2 / (2 * m) +
        (m * ω ^ 2 / 2) * harmonicActionPosition m ω J θ ^ 2 = ω * J := by
  let s := Real.sqrt (m * ω)
  let R := Real.sqrt (2 * J)
  have hs : s ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hm hω)).ne'
  have hsSq : s ^ 2 = m * ω := Real.sq_sqrt (mul_pos hm hω).le
  have hRSq : R ^ 2 = 2 * J := Real.sq_sqrt (by positivity)
  have hIntegrand (φ : ℝ) :
      harmonicActionMomentum m ω J φ * deriv (harmonicActionPosition m ω J) φ =
        (2 * J) * Real.sin φ ^ 2 := by
    have hDeriv : HasDerivAt (harmonicActionPosition m ω J) (R / s * -Real.sin φ) φ :=
      (Real.hasDerivAt_cos φ).const_mul (R / s)
    rw [hDeriv.deriv]
    change -(R * s * Real.sin φ) * (R / s * -Real.sin φ) = _
    calc
      _ = R ^ 2 * Real.sin φ ^ 2 := by field_simp
      _ = _ := by rw [hRSq]
  constructor
  · simp_rw [hIntegrand]
    rw [intervalIntegral.integral_const_mul, integral_sin_sq]
    simp only [Real.sin_zero, Real.sin_two_pi, zero_mul, sub_zero, zero_add]
    field_simp [Real.pi_ne_zero]
  · change (-(R * s * Real.sin θ)) ^ 2 / (2 * m) +
      (m * ω ^ 2 / 2) * (R / s * Real.cos θ) ^ 2 = ω * J
    rw [neg_sq, mul_pow (R * s), mul_pow R, mul_pow (R / s), div_pow, hRSq, hsSq]
    calc
      _ = ω * J * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by field_simp
      _ = _ := by rw [Real.sin_sq_add_cos_sq, mul_one]

end Coelestis.ClassicalMechanics
