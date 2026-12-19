import Mathlib

/-!
# PL-14 · From classical stress equilibrium to the weak test identity

For a differentiable stress with zero row divergence and a differentiable
vector test vanishing on the faces of a rectangular box, apply the
product rule and the divergence theorem to the stress contracted with the
test. This gives the weak identity used in cutoff virial arguments for
tests supported inside a suitable box. Cutoff construction and the
unbounded-domain limit are separate.
-/

set_option autoImplicit false
namespace Coelestis.Plasma

open MeasureTheory Set
open scoped BigOperators

/-- Classical row-wise equilibrium implies the integrated stress test on a box. -/
theorem mhd_classical_stress_weak_box
    (a b : Fin 3 → ℝ) (hab : a ≤ b)
    (T : Fin 3 → Fin 3 → (Fin 3 → ℝ) → ℝ)
    (v : Fin 3 → (Fin 3 → ℝ) → ℝ)
    (hT : ∀ i j, Differentiable ℝ (T i j)) (hv : ∀ i, Differentiable ℝ (v i))
    (hEq : ∀ x i, ∑ j, fderiv ℝ (T i j) x (Pi.single j 1) = 0)
    (hFace : ∀ i j (y : Fin 2 → ℝ),
      v i (Fin.insertNth j (a j) y) = 0 ∧ v i (Fin.insertNth j (b j) y) = 0)
    (hInt : IntegrableOn (fun x => ∑ i, ∑ j, T i j x *
        fderiv ℝ (v i) x (Pi.single j 1)) (Icc a b)) :
    (∫ x in Icc a b, ∑ i, ∑ j, T i j x * fderiv ℝ (v i) x (Pi.single j 1)) = 0 := by
  sorry

end Coelestis.Plasma
