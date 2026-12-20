import Mathlib

/-!
# QF-26 · TE and TM separation from the plate Maxwell system

With one tangential Fourier momentum and vacuum units c=1, the
time-harmonic Maxwell equations reduce to two scalar second-order
longitudinal equations for E_y and H_y. The tangential-electric
perfect-conductor condition is exactly Dirichlet for E_y and Neumann
for H_y when ω ≠ 0. This links the separated plate spectrum to
Maxwell dynamics. The global mode decomposition, quantization and
relative vacuum subtraction remain separate.
-/

set_option autoImplicit false

open Complex

namespace Coelestis.QuantumFieldTheory

/-- Curl on a Fourier mode with momentum q along the first tangential axis
and arbitrary dependence on the coordinate normal to the plates. -/
noncomputable def plateFourierCurl (q : ℝ) (F : ℝ → Fin 3 → ℂ) (z : ℝ) : Fin 3 → ℂ :=
  ![-deriv (fun x => F x 1) z,
    deriv (fun x => F x 0) z - I * (q : ℂ) * F z 2,
    I * (q : ℂ) * F z 1]

private theorem plate_scalar_elimination (C B : ℂ) (u v w : ℝ → ℂ)
    (hV : ∀ z, -deriv u z = C * v z) (hW : ∀ z, B * u z = C * w z)
    (hOther : ∀ z, deriv v z - B * w z = -C * u z) (z : ℝ) :
    deriv (deriv u) z = (C^2 - B^2) * u z := by
  have hFun : (fun x => -deriv u x) = fun x => C * v x := funext hV
  have hDiff := congrFun (congrArg deriv hFun) z
  change deriv (-(deriv u)) z = deriv (fun x => C * v x) z at hDiff
  rw [deriv.neg, deriv_const_mul_field] at hDiff
  have hScaled : C * deriv v z - B * (C * w z) = C * (-C * u z) := by
    calc
      _ = C * (deriv v z - B * w z) := by ring
      _ = _ := by rw [hOther]
  rw [← hDiff, ← hW] at hScaled
  linear_combination -hScaled

/-- Maxwell's equations imply that the two transverse scalar profiles solve
decoupled Helmholtz equations with the same normal wave number. -/
theorem plate_maxwell_scalar_equations (q ω : ℝ) (E H : ℝ → Fin 3 → ℂ)
    (hFaraday : ∀ z, plateFourierCurl q E z = (I * (ω : ℂ)) • H z)
    (hAmpere : ∀ z, plateFourierCurl q H z = (-I * (ω : ℂ)) • E z) (z : ℝ) :
    deriv (deriv (fun x => E x 1)) z = ((q : ℂ)^2 - (ω : ℂ)^2) * E z 1 ∧
      deriv (deriv (fun x => H x 1)) z = ((q : ℂ)^2 - (ω : ℂ)^2) * H z 1 := by
  have hF (x : ℝ) (i : Fin 3) := congrFun (hFaraday x) i
  have hA (x : ℝ) (i : Fin 3) := congrFun (hAmpere x) i
  have hE := plate_scalar_elimination (I * (ω : ℂ)) (I * (q : ℂ))
    (fun x => E x 1) (fun x => H x 0) (fun x => H x 2)
    (fun x => by simpa [plateFourierCurl, Pi.smul_apply, smul_eq_mul] using hF x 0)
    (fun x => by simpa [plateFourierCurl, Pi.smul_apply, smul_eq_mul] using hF x 2)
    (fun x => by simpa [plateFourierCurl, Pi.smul_apply, smul_eq_mul, neg_mul] using hA x 1) z
  have hH := plate_scalar_elimination (-I * (ω : ℂ)) (I * (q : ℂ))
    (fun x => H x 1) (fun x => E x 0) (fun x => E x 2)
    (fun x => by simpa [plateFourierCurl, Pi.smul_apply, smul_eq_mul] using hA x 0)
    (fun x => by simpa [plateFourierCurl, Pi.smul_apply, smul_eq_mul] using hA x 2)
    (fun x => by simpa [plateFourierCurl, Pi.smul_apply, smul_eq_mul, neg_mul] using hF x 1) z
  constructor
  · rw [hE]
    rw [mul_pow, mul_pow, Complex.I_sq]
    ring
  · rw [hH]
    rw [mul_pow, mul_pow, neg_sq, Complex.I_sq]
    ring

/-- At either conducting wall, tangential electric components vanish
exactly when E_y has Dirichlet and H_y has Neumann data. -/
theorem plate_maxwell_conductor_boundary (q ω : ℝ) (E H : ℝ → Fin 3 → ℂ) (a : ℝ)
    (hω : ω ≠ 0) (hAmpere : plateFourierCurl q H a = (-I * (ω : ℂ)) • E a) :
    E a 0 = 0 ∧ E a 1 = 0 ↔ E a 1 = 0 ∧ deriv (fun x => H x 1) a = 0 := by
  have hComponent : -deriv (fun x => H x 1) a = (-I * (ω : ℂ)) * E a 0 := by
    simpa [plateFourierCurl, Pi.smul_apply, smul_eq_mul] using congrFun hAmpere (0 : Fin 3)
  have hFactor : -I * (ω : ℂ) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (Complex.ofReal_ne_zero.mpr hω)
  constructor
  · rintro ⟨hX, hY⟩
    exact ⟨hY, by simpa [hX] using hComponent⟩
  · rintro ⟨hY, hD⟩
    have hZ : (-I * (ω : ℂ)) * E a 0 = 0 := by simpa [hD] using hComponent.symm
    exact ⟨(mul_eq_zero.mp hZ).resolve_left hFactor, hY⟩

theorem plate_maxwell_scalar_equations_same_profile
    (q ω : ℝ) (E H : ℝ → Fin 3 → ℂ)
    (hFaraday : ∀ z, plateFourierCurl q E z = (I * (ω : ℂ)) • H z)
    (hAmpere : ∀ z, plateFourierCurl q H z = (-I * (ω : ℝ)) • E z) (z : ℝ) :
    deriv (deriv (fun x => E x 1)) z - ((q : ℂ)^2 - (ω : ℂ)^2) * E z 1 = 0 := by
  have h := (plate_maxwell_scalar_equations q ω E H hFaraday (by
    simpa using hAmpere) z).1
  linear_combination h

end Coelestis.QuantumFieldTheory
