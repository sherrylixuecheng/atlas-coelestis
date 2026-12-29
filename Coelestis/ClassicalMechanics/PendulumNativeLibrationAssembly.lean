import Physlib.ClassicalMechanics.Pendulum.SimplePendulum.PeriodFormula
import Physlib.ClassicalMechanics.Pendulum.SimplePendulum.Solution
import Coelestis.ClassicalMechanics.PendulumLibrationPeriod
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# The native simple pendulum released from rest (CM-17)

For a Physlib simple gravity pendulum with positive mass, length and gravitational acceleration,
the unique smooth angular lift released from rest at `0 < |θ₀| < π` is global. Its least positive
period in the native time coordinate is the classical `periodFormula θ₀`. The scalar libration
orbit is shifted to its turning point, reflected for negative displacement, and lifted to the
one-dimensional angular space. Native ODE uniqueness identifies the solution from its initial
state. At zero displacement the unique solution is the stationary equilibrium, with no least
positive period. The separatrix and rotating motions lie outside this statement.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics

open scoped Time ContDiff

/-- The unique native nonlinear motion released from rest below the inverted position has
least positive period `4 √(ℓ/g) K(sin² (θ₀/2))` for either sign of the nonzero displacement. -/
theorem pendulum_native_libration_exact_period
    (S : _root_.ClassicalMechanics.SimplePendulum) {θ₀ : ℝ}
    (hNonzero : θ₀ ≠ 0) (hAmplitude : |θ₀| < Real.pi) :
    ∃ θ : Time → EuclideanSpace ℝ (Fin 1),
      S.IsSolution θ ∧ θ 0 0 = θ₀ ∧ ∂ₜ θ 0 = 0 ∧
      IsLeast {P : ℝ | 0 < P ∧ ∀ t : Time, θ (t + Time.toRealCLE.symm P) = θ t}
        (S.periodFormula θ₀) ∧
      ∀ η : Time → EuclideanSpace ℝ (Fin 1),
        S.IsSolution η → η 0 0 = θ₀ → ∂ₜ η 0 = 0 → η = θ := by
  have hAbs : 0 < |θ₀| := abs_pos.mpr hNonzero
  let k := Real.sin (|θ₀| / 2)
  have hkPos : 0 < k := Real.sin_pos_of_pos_of_lt_pi (by linarith)
    (by linarith [Real.pi_pos])
  have hkLt : k < 1 := by
    have hSin := Real.sin_lt_sin_of_lt_of_le_pi_div_two
      (show -(Real.pi / 2) ≤ |θ₀| / 2 by linarith [Real.pi_pos])
      (le_refl (Real.pi / 2)) (show |θ₀| / 2 < Real.pi / 2 by linarith)
    simpa [k] using hSin
  obtain ⟨x, v, hx, hv, -, -, hTurn, hRest, hLeast⟩ :=
    pendulum_libration_exact_period S.ω_pos hkPos hkLt
  let q := Real.completeEllipticK (k ^ 2) / S.ω
  have hTurnAngle : x q = |θ₀| := by
    rw [show x q = 2 * Real.arcsin k from hTurn]
    change 2 * Real.arcsin (Real.sin (|θ₀| / 2)) = |θ₀|
    rw [Real.arcsin_sin] <;> linarith [Real.pi_pos]
  have hRestAt : v q = 0 := hRest
  let σ : ℝ := if 0 < θ₀ then 1 else -1
  have hσ : σ ≠ 0 := by by_cases h : 0 < θ₀ <;> simp [σ, h]
  have hSigned : σ * |θ₀| = θ₀ := by
    by_cases h : 0 < θ₀
    · simp [σ, h, abs_of_pos h]
    · have hNeg : θ₀ < 0 := lt_of_le_of_ne (le_of_not_gt h) hNonzero
      simp [σ, h, abs_of_neg hNeg]
  have hSin (a : ℝ) : Real.sin (σ * a) = σ * Real.sin a := by
    by_cases h : 0 < θ₀ <;> simp [σ, h, Real.sin_neg]
  have hFormula : S.periodFormula θ₀ = 4 * Real.completeEllipticK (k ^ 2) / S.ω := by
    have hEven : S.periodFormula θ₀ = S.periodFormula |θ₀| := by
      by_cases h : 0 < θ₀
      · rw [abs_of_pos h]
      · have hNeg : θ₀ < 0 := lt_of_le_of_ne (le_of_not_gt h) hNonzero
        rw [abs_of_neg hNeg, S.periodFormula_neg]
    rw [hEven, _root_.ClassicalMechanics.SimplePendulum.periodFormula]
    have hScale : Real.sqrt (S.ℓ / S.g) = S.ω⁻¹ := by
      rw [← S.inverse_ω_sq, Real.sqrt_inv, Real.sqrt_sq_eq_abs, abs_of_pos S.ω_pos]
    rw [hScale, div_eq_mul_inv]
    change 4 * S.ω⁻¹ * Real.completeEllipticK (k ^ 2) =
      4 * Real.completeEllipticK (k ^ 2) * S.ω⁻¹
    ring

  have hDiffX : Differentiable ℝ x := fun t => (hx t).differentiableAt
  have hDiffV : Differentiable ℝ v := fun t => (hv t).differentiableAt
  have hDx : deriv x = v := funext fun t => (hx t).deriv
  have hDv : deriv v = fun t => -(S.ω ^ 2 * Real.sin (x t)) :=
    funext fun t => (hv t).deriv
  have hSmoothOrders (n : ℕ) : ContDiff ℝ n x ∧ ContDiff ℝ n v := by
    induction n with
    | zero =>
      exact ⟨contDiff_zero.mpr hDiffX.continuous, contDiff_zero.mpr hDiffV.continuous⟩
    | succ n hn =>
      rw [Nat.cast_succ, contDiff_succ_iff_deriv, contDiff_succ_iff_deriv, hDx, hDv]
      refine ⟨⟨hDiffX, by simp, hn.2⟩, ⟨hDiffV, by simp, ?_⟩⟩
      exact ((contDiff_const : ContDiff ℝ n (fun _ : ℝ => S.ω ^ 2)).mul
        (Real.contDiff_sin.comp hn.1)).neg
  have hSmooth : ContDiff ℝ ∞ x := contDiff_infty.mpr fun n => (hSmoothOrders n).1

  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hUnit : e 0 = 1 := by simp [e]
  let A (t : ℝ) : EuclideanSpace ℝ (Fin 1) := (σ * x (t + q)) • e
  let V (t : ℝ) : EuclideanSpace ℝ (Fin 1) := (σ * v (t + q)) • e
  let θ (t : Time) := A (Time.toRealCLE t)
  have hAngle (t : ℝ) : A t 0 = σ * x (t + q) := by
    simp [A, PiLp.smul_apply, hUnit]
  have hA (t : ℝ) : HasDerivAt A (V t) t := by
    simpa only [A, V, Function.comp_apply, id_eq, mul_one] using
      ((((hx (t + q)).comp t ((hasDerivAt_id t).add_const q)).const_mul σ).smul_const e)
  have hV (t : ℝ) :
      HasDerivAt V ((-(S.ω ^ 2 * Real.sin (A t 0))) • e) t := by
    have hCoeff : σ * -(S.ω ^ 2 * Real.sin (x (t + q))) =
        -(S.ω ^ 2 * Real.sin (A t 0)) := by rw [hAngle, hSin]; ring
    simpa only [V, Function.comp_apply, id_eq, mul_one, hCoeff] using
      ((((hv (t + q)).comp t ((hasDerivAt_id t).add_const q)).const_mul σ).smul_const e)
  have hVelocity : ∂ₜ θ = fun t => V (Time.toRealCLE t) :=
    funext fun t => Time.deriv_comp_toRealCLE_of_hasDerivAt A t _ (hA _)
  have hAcc (t : Time) : ∂ₜ (∂ₜ θ) t =
      (-(S.ω ^ 2 * Real.sin (θ t 0))) • e := by
    rw [hVelocity]
    exact Time.deriv_comp_toRealCLE_of_hasDerivAt V t _ (hV _)
  have hSolution : S.IsSolution θ := by
    refine ⟨?_, (S.equationOfMotion_iff_scalar θ).mpr fun t => ?_⟩
    · have hShift : ContDiff ℝ ∞ (fun t : ℝ => t + q) :=
        contDiff_id.add contDiff_const
      exact (((hSmooth.comp hShift).const_smul σ).smul_const e).comp
        Time.toRealCLE.contDiff
    · rw [hAcc]
      simp [PiLp.smul_apply, hUnit]
  have hInitial : θ 0 0 = θ₀ := by
    change A (Time.toRealCLE 0) 0 = θ₀
    rw [map_zero, hAngle, zero_add, hTurnAngle, hSigned]
  have hZeroVelocity : ∂ₜ θ 0 = 0 := by
    rw [hVelocity]
    change V (Time.toRealCLE 0) = 0
    simp [V, hRestAt]

  have hPeriods (P : ℝ) :
      (∀ t : Time, θ (t + Time.toRealCLE.symm P) = θ t) ↔
        ∀ t : ℝ, x (t + P) = x t := by
    constructor
    · intro h t
      have hLift : A ((t - q) + P) = A (t - q) := by
        simpa [θ, map_add] using h (Time.toRealCLE.symm (t - q))
      have hComponent := congrArg (fun a : EuclideanSpace ℝ (Fin 1) => a 0) hLift
      change A ((t - q) + P) 0 = A (t - q) 0 at hComponent
      rw [hAngle, hAngle, show t - q + P + q = t + P by ring, sub_add_cancel] at hComponent
      exact mul_left_cancel₀ hσ hComponent
    · intro h t
      change A (Time.toRealCLE (t + Time.toRealCLE.symm P)) = A (Time.toRealCLE t)
      rw [map_add, ContinuousLinearEquiv.apply_symm_apply]
      have hShift := h (Time.toRealCLE t + q)
      unfold A
      rw [add_right_comm (Time.toRealCLE t) P q, hShift]
  refine ⟨θ, hSolution, hInitial, hZeroVelocity, ?_, ?_⟩
  · rw [hFormula]
    exact ⟨⟨hLeast.1.1, (hPeriods _).mpr hLeast.1.2⟩,
      fun P hP => hLeast.2 ⟨hP.1, (hPeriods P).mp hP.2⟩⟩
  · intro η hη hηAngle hηRest
    apply hη.eq_of_initial hSolution
    · ext i
      fin_cases i
      exact hηAngle.trans hInitial.symm
    · exact hηRest.trans hZeroVelocity.symm

/-- Zero displacement at rest gives the stationary angular lift. Its positive periods have
no least element, although the elliptic formula has the usual small-amplitude limit at zero. -/
theorem pendulum_native_rest_equilibrium
    (S : _root_.ClassicalMechanics.SimplePendulum) :
    S.IsSolution (fun _ : Time => (0 : EuclideanSpace ℝ (Fin 1))) ∧
      (∀ θ : Time → EuclideanSpace ℝ (Fin 1),
        S.IsSolution θ → θ 0 0 = 0 → ∂ₜ θ 0 = 0 →
          θ = (fun _ => 0) ∧
            ¬ ∃ P : ℝ, IsLeast
              {T : ℝ | 0 < T ∧ ∀ t : Time, θ (t + Time.toRealCLE.symm T) = θ t} P) := by
  let θeq : Time → EuclideanSpace ℝ (Fin 1) := fun _ => 0
  have hDeriv : ∂ₜ θeq = fun _ => 0 := funext fun t => Time.deriv_const _
  have hEq : S.IsSolution θeq := by
    refine ⟨contDiff_const, (S.equationOfMotion_iff_scalar θeq).mpr fun t => ?_⟩
    rw [hDeriv]
    simp [θeq, PiLp.zero_apply]
  refine ⟨hEq, fun θ hθ hAngle hRest => ?_⟩
  have hSame : θ = θeq := by
    apply hθ.eq_of_initial hEq
    · ext i
      fin_cases i
      simpa [θeq, PiLp.zero_apply] using hAngle
    · simpa [θeq] using hRest
  refine ⟨hSame, ?_⟩
  rw [hSame]
  rintro ⟨P, hP⟩
  have hHalf : P / 2 ∈ {T : ℝ | 0 < T ∧ ∀ t : Time,
      θeq (t + Time.toRealCLE.symm T) = θeq t} :=
    ⟨half_pos hP.1.1, fun _ => rfl⟩
  exact (not_le_of_gt (half_lt_self hP.1.1)) (hP.2 hHalf)

end Coelestis.ClassicalMechanics
