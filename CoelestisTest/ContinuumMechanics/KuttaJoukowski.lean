import Coelestis.ContinuumMechanics.KuttaJoukowski

set_option autoImplicit false

/-!
# Tests for FL-12 · Kutta–Joukowski lift theorem

1. **The hypotheses can hold together** (the statements are not vacuous): the flow past a circular
   cylinder of radius `1` with circulation, `cylinderW 1 1 1`, is holomorphic on `|z| ≥ 1` and has the
   far field `U + Γ/(2π i z) + O(z⁻²)`; a pressure field obeying Bernoulli's law on the surface exists.
2. **Known answers** for the definitions, computed directly:
   * without circulation the front of the cylinder `z = a` is a stagnation point, `W(a) = 0`;
   * without circulation the speed at the top of the cylinder `z = i a` is twice the stream speed,
     `W(i a) = 2U`;
   * with circulation, at the top `z = i a` the radial velocity is zero: `z W = i (2Ua − Γ/(2π))`;
   * a uniform stream with no body, `W ≡ U`, has zero Blasius force.
3. **Consequence**: with `Γ = 0` the pressure force on the cylinder vanishes (d'Alembert, FL-02).
-/

open Real Complex Filter Asymptotics Bornology

namespace Coelestis.ContinuumMechanics.Test

open Coelestis.ContinuumMechanics

/-- Test 1a: the hypotheses of `circulation_eq`, `kutta_joukowski` and `kutta_joukowski_drag_lift`
hold together for the cylinder with circulation (`U = a = Γ = 1`, `R = 1`). -/
example : ∃ W : ℂ → ℂ, DifferentiableOn ℂ W {z | (1 : ℝ) ≤ ‖z‖} ∧
    (fun z => W z - ((1 : ℝ) + (1 : ℝ) / (2 * π * I * z))) =O[cobounded ℂ] fun z => (z ^ 2)⁻¹ :=
  ⟨cylinderW 1 1 1, cylinder_differentiableOn one_pos, cylinder_tail 1 1 1⟩

/-- Test 1b: the Bernoulli hypothesis of `cylinder_pressure_force` is satisfiable. -/
example (ρ U a Γ pInf : ℝ) : ∃ p : ℂ → ℝ,
    ∀ z : ℂ, ‖z‖ = a → p z = pInf + ρ / 2 * (U ^ 2 - ‖cylinderW U a Γ z‖ ^ 2) :=
  ⟨fun z => pInf + ρ / 2 * (U ^ 2 - ‖cylinderW U a Γ z‖ ^ 2), fun _ _ => rfl⟩

/-- Test 2a: front stagnation point of the cylinder without circulation. -/
example (U a : ℝ) (ha : a ≠ 0) : cylinderW U a 0 a = 0 := by
  have : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  simp [cylinderW, this]

/-- Test 2b: speed doubling at the top of the cylinder without circulation. -/
example (U a : ℝ) (ha : a ≠ 0) : cylinderW U a 0 (a * I) = 2 * U := by
  have : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  simp only [cylinderW, Complex.ofReal_zero, zero_div, add_zero]
  field_simp
  rw [I_sq]
  ring

/-- Test 2c: no flow through the surface at the top of the cylinder with circulation. -/
example (U a Γ : ℝ) (ha : a ≠ 0) :
    (a * I) * cylinderW U a Γ (a * I) = I * (2 * U * a - Γ / (2 * π)) := by
  have : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  simp only [cylinderW]
  field_simp
  ring_nf
  rw [I_sq]
  ring

/-- Test 2d: a uniform stream with no body exerts no force (computed from `∮ 1 dz = 0`). -/
example (ρ U R : ℝ) : blasiusForce ρ (fun _ => (U : ℂ)) R = 0 := by
  have h : (∮ z in C(0, R), (U : ℂ) ^ 2) = ∮ z in C(0, R), (U : ℂ) ^ 2 * (z - 0) ^ (0 : ℤ) := by
    simp
  rw [blasiusForce, h, circleIntegral.integral_const_mul,
    circleIntegral.integral_sub_zpow_of_ne (by norm_num), mul_zero, mul_zero]

/-- Test 3: d'Alembert's paradox for the cylinder: no circulation, no force. -/
example (ρ U a pInf : ℝ) (ha : 0 < a) (p : ℂ → ℝ)
    (hBern : ∀ z : ℂ, ‖z‖ = a → p z = pInf + ρ / 2 * (U ^ 2 - ‖cylinderW U a 0 z‖ ^ 2)) :
    pressureForceOnCircle p a = 0 := by
  rw [cylinder_pressure_force ha p hBern]
  simp

end Coelestis.ContinuumMechanics.Test
