import CoelestisStatements.SoftMatter.FrankInvariantReduction
import CoelestisStatements.SoftMatter.FrankSaddleSplayDivergence
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# PS-54 · Arbitrary director frames and the saddle-splay face flux (part of PS-15)

Conjugate the director gradient by an orthogonal frame sending the third
axis to the director. The intrinsic squared distortions are unchanged:
the trace is splay, the image of the director gives bend, and the
remaining part of the squared antisymmetric gradient gives twist.
The aligned classification then holds in Cartesian coordinates.
For differentiable Cartesian jets with commuting mixed partials, the
saddle-splay term integrates to the current flux over a rectangular box.
-/

set_option autoImplicit false
open Matrix MeasureTheory Set

namespace Coelestis.SoftMatter

/-- Squared bend for a unit director and its tangent gradient. -/
def frankBendSq (n : Fin 3 → ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (A *ᵥ n) ⬝ᵥ (A *ᵥ n)

/-- Squared twist, using the squared curl minus squared bend. -/
def frankTwistSq (n : Fin 3 → ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (Aᵀ * A).trace - (A * A).trace - frankBendSq n A

/-- The saddle-splay density in Cartesian components. -/
def frankSaddleDensity (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  A.trace ^ 2 - (A * A).trace

/-- Express the aligned quadratic density in frame-independent distortions. -/
theorem frank_director_frame_reduction
    (R A : Matrix (Fin 3) (Fin 3) ℝ) (n : Fin 3 → ℝ)
    (hR : R * Rᵀ = 1)
    (hn : R *ᵥ Pi.single 2 1 = n) (htan : n ᵥ* A = 0)
    (q : FrankQuadraticCoefficients)
    (quarter : ∀ s t x y e f, frankQuadratic q s t (-x) (-y) (-f) e =
      frankQuadratic q s t x y e f)
    (mirror : ∀ s t x y e f, frankQuadratic q s (-t) x (-y) e (-f) =
      frankQuadratic q s t x y e f)
    (eighth : ∀ s t x y, frankQuadratic q s t (-y) x 0 0 =
      frankQuadratic q s t x y 0 0) :
    let B := Rᵀ * A * R
    frankQuadratic q (B 0 0 + B 1 1) (B 1 0 - B 0 1) (B 0 0 - B 1 1)
        (B 0 1 + B 1 0) (B 0 2) (B 1 2) =
      (q.ss + q.xx) * A.trace ^ 2 + (q.tt + q.xx) * frankTwistSq n A +
        q.ee * frankBendSq n A - 2 * q.xx * frankSaddleDensity A := by
  sorry

/-- The saddle-splay density integrates to a sum of oriented face fluxes. -/
theorem frank_saddleSplay_box_flux
    (a b : Fin 3 → ℝ) (hab : a ≤ b)
    (n : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (A : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (Dn : (Fin 3 → ℝ) → Fin 3 → (Fin 3 → ℝ) →L[ℝ] ℝ)
    (DA : (Fin 3 → ℝ) → Fin 3 → Fin 3 → (Fin 3 → ℝ) →L[ℝ] ℝ)
    (hn : ∀ x i, HasFDerivAt (fun y => n y i) (Dn x i) x)
    (hA : ∀ x i j, HasFDerivAt (fun y => A y i j) (DA x i j) x)
    (hgrad : ∀ x i j, Dn x i (Pi.single j 1) = A x i j)
    (hmixed : ∀ x i j k, DA x i j (Pi.single k 1) = DA x i k (Pi.single j 1))
    (hint : IntegrableOn (fun x => frankSaddleDensity (A x)) (Icc a b)) :
    (∫ x in Icc a b, frankSaddleDensity (A x)) =
      ∑ j : Fin 3,
        ((∫ x in Icc (a ∘ j.succAbove) (b ∘ j.succAbove),
          frankSaddleSplayCurrent (n (j.insertNth (b j) x)) (A (j.insertNth (b j) x)) j) -
        (∫ x in Icc (a ∘ j.succAbove) (b ∘ j.succAbove),
          frankSaddleSplayCurrent (n (j.insertNth (a j) x)) (A (j.insertNth (a j) x)) j)) := by
  sorry

end Coelestis.SoftMatter
