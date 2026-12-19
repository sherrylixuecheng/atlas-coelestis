import CoelestisStatements.Plasma.MHDVirialTrace
import Mathlib

/-!
# PL-14 · Weak cutoff virial argument for finite integrated stress

Test the weak magnetostatic equilibrium with position times a cutoff.
Inside each exhaustion set the derivative of that test is the identity.
On its complement a uniform bound on the stress contraction by an
integrable envelope suffices. Dominated convergence then gives zero
integrated trace, with no specified decay rate for a surface integral.
The weak test identities and cutoff estimates are explicit inputs.
-/

open MeasureTheory Filter
open scoped Topology
set_option autoImplicit false

namespace Coelestis.Plasma

theorem mhd_no_confinement_of_cutoff_tests {X : Type*} [MeasurableSpace X]
    (m : Measure X) (μ : ℝ) (p : X → ℝ) (B : X → Fin 3 → ℝ)
    (hμ : 0 < μ) (hp : 0 ≤ᵐ[m] p)
    (D : ℕ → X → Fin 3 → Fin 3 → ℝ)
    (hinside : ∀ᵐ x ∂m, ∀ᶠ n in atTop, ∀ i j, D n x i j = if i = j then 1 else 0)
    (bound : X → ℝ) (hb : Integrable bound m)
    (hdom : ∀ n, ∀ᵐ x ∂m,
      |∑ i, ∑ j, mhdStress μ (p x) (B x) i j * D n x i j| ≤ bound x)
    (hm : ∀ n, AEStronglyMeasurable
      (fun x => ∑ i, ∑ j, mhdStress μ (p x) (B x) i j * D n x i j) m)
    (ht : Integrable (fun x => ∑ i, mhdStress μ (p x) (B x) i i) m)
    (hweak : ∀ n, (∫ x, ∑ i, ∑ j, mhdStress μ (p x) (B x) i j * D n x i j ∂m) = 0) :
    ∀ᵐ x ∂m, p x = 0 ∧ ∀ i, B x i = 0 := by
  sorry

end Coelestis.Plasma
