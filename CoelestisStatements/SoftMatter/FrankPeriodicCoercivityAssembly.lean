import CoelestisStatements.SoftMatter.FrankCoercivityZeroFlux
import CoelestisStatements.SoftMatter.FrankPeriodicLineEnergyAssembly
import CoelestisStatements.SoftMatter.FrankSignedPeriodicBox

/-!
# PS-15 · Frank energy coercivity on a periodic rectangular cell

For a periodic director line represented by a differentiable unit Cartesian field,
connectedness fixes each axis translation sign. Opposite saddle-splay fluxes cancel
even when a translation reverses the representative. A positive common lower bound
on the three bulk moduli then bounds the cell energy from below by that constant times
the integral of the squared Frobenius norm of the director gradient. The left and right
energies are evaluated on the same cell, with the Frank density in an arbitrary aligned
orthogonal frame.

The chosen vector lift and its Cartesian jets are supplied. The theorem keeps the
mixed-partial symmetry and integrability hypotheses explicit.
Catalogue id PS-15. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Matrix MeasureTheory Set

namespace Coelestis.SoftMatter

/-- A common positive lower bound on the bulk moduli controls the gradient energy
of a periodic line field on a Cartesian cell in every aligned frame. -/
theorem frank_energy_line_periodic_box_coercive
    (q : FrankQuadraticCoefficients) (hInvariant : FrankAlignedOrthogonalInvariant q)
    (a b : Fin 3 → ℝ) (hab : a ≤ b)
    (n : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (A : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (Dn : (Fin 3 → ℝ) → Fin 3 → (Fin 3 → ℝ) →L[ℝ] ℝ)
    (DA : (Fin 3 → ℝ) → Fin 3 → Fin 3 → (Fin 3 → ℝ) →L[ℝ] ℝ)
    (hLine : ∀ (j : Fin 3) x,
      n (x + (b j - a j) • Pi.single j 1) = n x ∨
        n (x + (b j - a j) • Pi.single j 1) = -n x)
    (hUnit : ∀ x, n x ⬝ᵥ n x = 1)
    (hn : ∀ x i, HasFDerivAt (fun y => n y i) (Dn x i) x)
    (hA : ∀ x i j, HasFDerivAt (fun y => A y i j) (DA x i j) x)
    (hgrad : ∀ x i j, Dn x i (Pi.single j 1) = A x i j)
    (hmixed : ∀ x i j k, DA x i j (Pi.single k 1) = DA x i k (Pi.single j 1))
    (k : ℝ) (_hPositive : 0 < k)
    (hSplay : k ≤ q.ss + q.xx) (hTwist : k ≤ q.tt + q.xx) (hBend : k ≤ q.ee)
    (hGradInt : IntegrableOn (fun x => ((A x)ᵀ * A x).trace) (Icc a b))
    (hSaddleInt : IntegrableOn (fun x => frankSaddleDensity (A x)) (Icc a b))
    (hBulkInt : IntegrableOn (fun x => (q.ss + q.xx) * (A x).trace ^ 2 +
      (q.tt + q.xx) * frankTwistSq (n x) (A x) + q.ee * frankBendSq (n x) (A x)) (Icc a b))
    (R : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (hFrame : ∀ x ∈ Icc a b, R x * (R x)ᵀ = 1 ∧ R x *ᵥ Pi.single 2 1 = n x) :
    k * (∫ x in Icc a b, ((A x)ᵀ * A x).trace) ≤
      ∫ x in Icc a b, frankAlignedDensity q ((R x)ᵀ * A x * R x) := by
  sorry

end Coelestis.SoftMatter
