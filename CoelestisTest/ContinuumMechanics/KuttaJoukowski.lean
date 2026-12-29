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
3. **Consequence**: with `Γ = 0` the pressure force on the cylinder vanishes (d'Alembert).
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

-- ==== appended: R-LEDGER-F (Claude Opus 5.5 medium, 2026-12-25) ====

/-- Test 4 (FL-12.12, non-vacuity and known answer): the circulating cylinder `|z| = a` as a body
contour `γ = circleMap 0 a` on `[0, 2π]` satisfies every hypothesis of `blasius_contour` with the
Bernoulli pressure; the theorem and FL-12.2 then give the pressure force `F_x + i F_y = −i ρ U Γ`,
the value of FL-12.4. -/
example (ρ U a Γ pInf : ℝ) (ha : 0 < a) :
    pressureForceOnContour (fun z => pInf + ρ / 2 * (U ^ 2 - ‖cylinderW U a Γ z‖ ^ 2))
      (circleMap 0 a) (fun θ => circleMap 0 a θ * I) 0 (2 * π) = -(I * (ρ * U * Γ)) := by
  have hnorm : ∀ θ : ℝ, ‖circleMap 0 a θ‖ = a := fun θ => by simp [abs_of_pos ha]
  have hWc : Continuous fun θ => cylinderW U a Γ (circleMap 0 a θ) :=
    (cylinder_differentiableOn ha).continuousOn.comp_continuous (continuous_circleMap 0 a)
      fun θ => by simp [hnorm θ]
  have hdc : Continuous fun θ => circleMap 0 a θ * I := by fun_prop
  rw [blasius_contour (s := ∅) (U := U) (pInf := pInf) (W := cylinderW U a Γ)
    (by positivity) Set.countable_empty (by simp [circleMap])
    (continuous_circleMap 0 a).continuousOn
    (fun θ _ => (hasDerivAt_circleMap 0 a θ)) (hdc.intervalIntegrable _ _)
    ((((hWc.pow 2).mul hdc)).intervalIntegrable _ _) ?_ (fun _ _ => rfl)]
  · have hint : (∫ θ in (0 : ℝ)..2 * π,
        cylinderW U a Γ (circleMap 0 a θ) ^ 2 * (circleMap 0 a θ * I)) =
        ∮ z in C(0, a), cylinderW U a Γ z ^ 2 := by
      rw [circleIntegral]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      simp only [deriv_circleMap, smul_eq_mul]
      ring
    have h : blasiusContourForce ρ (cylinderW U a Γ) (circleMap 0 a)
        (fun θ => circleMap 0 a θ * I) 0 (2 * π) = blasiusForce ρ (cylinderW U a Γ) a := by
      rw [blasiusContourForce, blasiusForce, hint]
    have hc : (starRingEnd ℂ) (I * ((ρ : ℂ) * U * Γ)) = -(I * ((ρ : ℂ) * U * Γ)) := by
      rw [map_mul, Complex.conj_I, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
        Complex.conj_ofReal, neg_mul]
    rw [h, cylinder_kutta_joukowski ha]
    exact hc
  · intro θ _
    have hw := cylinder_noPenetration (U := U) (Γ := Γ) ha (hnorm θ)
    have hre : (cylinderW U a Γ (circleMap 0 a θ) * circleMap 0 a θ).re = 0 := by
      have := congrArg Complex.re hw
      simp only [Complex.neg_re, Complex.conj_re] at this
      linarith
    have : cylinderW U a Γ (circleMap 0 a θ) * (circleMap 0 a θ * I) =
        (cylinderW U a Γ (circleMap 0 a θ) * circleMap 0 a θ) * I := by ring
    rw [this, Complex.mul_im, Complex.I_re, Complex.I_im, hre]
    ring

/-- Test 5 (FL-12.12, known answer for the definition): a uniform pressure exerts no force on a
closed contour, here the circle. -/
example (c a : ℝ) :
    pressureForceOnContour (fun _ => c) (circleMap 0 a) (fun θ => deriv (circleMap 0 a) θ)
      0 (2 * π) = 0 := by
  have h1 : (∮ z in C(0, a), (z - 0) ^ (0 : ℤ)) = 0 :=
    circleIntegral.integral_sub_zpow_of_ne (by norm_num) 0 0 a
  simp only [circleIntegral, zpow_zero, smul_eq_mul, mul_one] at h1
  simp only [pressureForceOnContour, intervalIntegral.integral_const_mul, h1, mul_zero]

end Coelestis.ContinuumMechanics.Test
