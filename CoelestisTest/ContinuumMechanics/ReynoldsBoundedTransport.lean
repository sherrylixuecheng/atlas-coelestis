import Coelestis.ContinuumMechanics.ReynoldsBoundedTransport

/-!
# Tests for FL-41 · Reynolds transport over a bounded material region

* Known answers: the divergence of the uniform velocity `u = c` is `0`, the divergence of the
  linear velocity `u(t, x) = x` on `ℝ³` is `3`, and for `q(t, x) = t` carried by a uniform
  velocity the Reynolds rate is `1`.
* Non-vacuity: the hypotheses of the derived-flow theorem hold for the rest state `u = 0`
  (with `K = 0`), and its conclusion is instantiated with Lebesgue measure, the unit ball and
  `q(t, x) = t`.
-/

set_option autoImplicit false

namespace CoelestisTest.ContinuumMechanics.ReynoldsBoundedTransport

open Coelestis.ContinuumMechanics MeasureTheory

local notation "R3" => (Fin 3 → ℝ)

/-- Known answer: a uniform velocity has zero divergence. -/
example (b : Module.Basis (Fin 3) ℝ R3) (c : R3) (t : ℝ) (x : R3) :
    materialFlowDivergence b (fun _ _ => c) t x = 0 := by
  simp [materialFlowDivergence]

/-- Known answer: the linear velocity `u(x) = x` on `ℝ³` has divergence `3`. -/
example (b : Module.Basis (Fin 3) ℝ R3) (t : ℝ) (x : R3) :
    materialFlowDivergence b (fun _ y => y) t x = 3 := by
  simp [materialFlowDivergence]

/-- Known answer: for `q(t, x) = t` and a uniform velocity, `∂ₜq + u·∇q + q ∇·u = 1`. -/
example (b : Module.Basis (Fin 3) ℝ R3) (c : R3) (t : ℝ) (x : R3) :
    reynoldsMaterialRate (fun p : ℝ × R3 => p.1) (fderiv ℝ fun p : ℝ × R3 => p.1)
      (fun _ _ => c) (materialFlowDivergence b fun _ _ => c) t x = 1 := by
  simp [reynoldsMaterialRate, materialFlowDivergence, fderiv_fst]

/-- Non-vacuity: the derived-flow theorem applies to the rest state and the unit ball. -/
example : ∃ X : ℝ × R3 → R3, (∀ a, X (0, a) = a) ∧
    HasDerivAt (fun t => ∫ _x in (fun a => X (t, a)) '' Metric.ball (0 : R3) 1, t)
      (∫ x in (fun a => X (0, a)) '' Metric.ball (0 : R3) 1,
        reynoldsMaterialRate (fun p : ℝ × R3 => p.1) (fderiv ℝ fun p : ℝ × R3 => p.1)
          (fun _ _ => (0 : R3)) (materialFlowDivergence (Pi.basisFun ℝ (Fin 3))
            (fun _ _ => (0 : R3))) 0 x) 0 := by
  obtain ⟨X, hzero, -, hR⟩ := reynolds_transport_bounded_of_lipschitz_velocity
    (fun _ => (0 : R3)) contDiff_const 0 (fun _ _ => by simp)
  exact ⟨X, hzero, hR volume (Pi.basisFun ℝ (Fin 3)) _ measurableSet_ball Metric.isBounded_ball
    (fun p => p.1) contDiff_fst 0⟩

end CoelestisTest.ContinuumMechanics.ReynoldsBoundedTransport
