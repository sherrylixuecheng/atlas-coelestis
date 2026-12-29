import Coelestis.SoftMatter.FrankPeriodicCoercivityAssembly
import Coelestis.SoftMatter.FrankPeriodicLineEnergyAssembly

/-!
# PS-15 · Representative-independent coercivity of the periodic Frank energy

On a rectangular cell, suppose a global differentiable unit lift of a periodic
line field has differentiable Cartesian gradient with commuting mixed partials
and the stated integrability. Any other global differentiable lift of the same
line gives the same cell energy in `frankEnergyDensity`. The common energy bounds
the squared gradient integral of the first lift by a positive common lower bound
on the three bulk moduli. The second lift requires only a first derivative.

The line relation is pointwise equality up to sign on Cartesian space. The
statement takes both vector lifts as given.
Catalogue id PS-15. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Matrix MeasureTheory Set

namespace Coelestis.SoftMatter

/-- The periodic cell energy of a director line is independent of the differentiable
lift, and controls the gradient of the lift supplying the second-order hypotheses. -/
theorem frank_energy_line_periodic_box_coercive_same_line
    (q : FrankQuadraticCoefficients) (hInvariant : FrankAlignedOrthogonalInvariant q)
    (a b : Fin 3 → ℝ) (hab : a ≤ b)
    (n m : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (A B : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (Dn Dm : (Fin 3 → ℝ) → Fin 3 → (Fin 3 → ℝ) →L[ℝ] ℝ)
    (DA : (Fin 3 → ℝ) → Fin 3 → Fin 3 → (Fin 3 → ℝ) →L[ℝ] ℝ)
    (hLine : ∀ (j : Fin 3) x,
      n (x + (b j - a j) • Pi.single j 1) = n x ∨
        n (x + (b j - a j) • Pi.single j 1) = -n x)
    (hSameLine : ∀ x, m x = n x ∨ m x = -n x)
    (hUnit : ∀ x, n x ⬝ᵥ n x = 1)
    (hn : ∀ x i, HasFDerivAt (fun y => n y i) (Dn x i) x)
    (hm : ∀ x i, HasFDerivAt (fun y => m y i) (Dm x i) x)
    (hA : ∀ x i j, HasFDerivAt (fun y => A y i j) (DA x i j) x)
    (hgrad : ∀ x i j, Dn x i (Pi.single j 1) = A x i j)
    (hgradM : ∀ x i j, Dm x i (Pi.single j 1) = B x i j)
    (hmixed : ∀ x i j k, DA x i j (Pi.single k 1) = DA x i k (Pi.single j 1))
    (k : ℝ) (hPositive : 0 < k)
    (hSplay : k ≤ q.ss + q.xx) (hTwist : k ≤ q.tt + q.xx) (hBend : k ≤ q.ee)
    (hGradInt : IntegrableOn (fun x => ((A x)ᵀ * A x).trace) (Icc a b))
    (hSaddleInt : IntegrableOn (fun x => frankSaddleDensity (A x)) (Icc a b))
    (hBulkInt : IntegrableOn (fun x => (q.ss + q.xx) * (A x).trace ^ 2 +
      (q.tt + q.xx) * frankTwistSq (n x) (A x) + q.ee * frankBendSq (n x) (A x)) (Icc a b)) :
    ((∫ x in Icc a b, frankEnergyDensity q (m x) (B x)) =
      ∫ x in Icc a b, frankEnergyDensity q (n x) (A x)) ∧
    k * (∫ x in Icc a b, ((A x)ᵀ * A x).trace) ≤
      ∫ x in Icc a b, frankEnergyDensity q (m x) (B x) := by
  have hEnergy := frank_energy_same_line q hInvariant n m A B Dn Dm hUnit hSameLine
    hn hm hgrad hgradM (Icc a b)
  refine ⟨hEnergy, ?_⟩
  rw [hEnergy]
  exact frank_energy_line_periodic_box_coercive q hInvariant a b hab n A Dn DA hLine hUnit
    hn hA hgrad hmixed k hPositive hSplay hTwist hBend hGradInt hSaddleInt hBulkInt
    (fun x => frankDirectorFrame (n x)) (fun x _ => frankDirectorFrame_spec (n x) (hUnit x))

end Coelestis.SoftMatter
