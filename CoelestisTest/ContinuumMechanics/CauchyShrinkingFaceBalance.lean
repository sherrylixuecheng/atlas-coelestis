import Coelestis.ContinuumMechanics.CauchyShrinkingFaceBalance

set_option autoImplicit false

open Filter MeasureTheory
open scoped Topology

namespace Coelestis.ContinuumMechanics

-- The normalized reference average of a shifted linear traction keeps the displacement.
example (ε : ℝ) :
    (∫ _ : Unit, ε • cauchyAxis 0 ∂(Measure.dirac ())) = ε • cauchyAxis 0 := by
  simp [integral_const]

-- Opposite nonzero tractions satisfy every finite-scale hypothesis on a pair of faces.
example :
    let T : Bool → (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
      fun j _ => if j then cauchyAxis 0 else -cauchyAxis 0
    (∑ j, T j 0) = 0 := by
  let T : Bool → (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
    fun j _ => if j then cauchyAxis 0 else -cauchyAxis 0
  let q : Bool → Unit → (Fin 3 → ℝ) :=
    fun j _ => if j then cauchyAxis 0 else -cauchyAxis 0
  let μ := Measure.dirac ()
  have hBalance : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ε ^ 2 • (∑ j, (1 : ℝ) • (∫ y, T j (0 + ε • q j y) ∂μ)) +
        (0 : Fin 3 → ℝ) = 0 := by
    apply Filter.Eventually.of_forall
    intro ε
    simp [Fintype.sum_bool, T, μ, integral_const]
  simpa only [one_smul] using
    cauchy_local_force_from_shrinking_faces μ 0 q (fun _ => continuous_const)
      T (fun _ => continuous_const) (fun _ => 1) (fun _ => 0) 0
      (Filter.Eventually.of_forall fun _ => by simp) hBalance

end Coelestis.ContinuumMechanics
