import CoelestisStatements.QuantumFieldTheory.ScalarBubbleInvariantDiscontinuity

/-!
# QF-32 · Four-dimensional to parameter/on-shell discontinuity bridge

This is the explicit interface needed when a separately reduced four-dimensional
loop amplitude is identified with the equal-mass Feynman-parameter boundary
value.  The reduction hypothesis is deliberately exposed as an equality of
complex sequences.  Under positive masses, a positive-energy two-body shell,
and a positive regulator tending to zero, the parameter discontinuity therefore
has the Cutkosky on-shell normalization.  This is the one-loop, normal-threshold
version of Cutkosky's cutting rule (R. E. Cutkosky, 1960,
doi:10.1103/PhysRevLett.10.132).  No contour deformation or general
four-dimensional reduction is claimed here.
-/

set_option autoImplicit false

open Complex Filter
open scoped Topology

namespace Coelestis.QuantumFieldTheory

/-- A four-dimensional discontinuity sequence inherits the parameterized
boundary limit once the reduced integrand is identified pointwise.  The shell
hypothesis records positive-energy selection and fixes the normalization.
The only input concerning the four-dimensional loop is `hReduction`.
-/
theorem scalar_bubble_four_dimensional_parameter_on_shell_bridge
    (m E k e₁ e₂ : ℝ) (A : ℕ → ℂ)
    (hm : 0 < m) (hE : 2 * m < E)
    (hShell : cutkoskyTwoBodyShell m m E k e₁ e₂)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (hLim : Tendsto ε atTop (𝓝 0))
    (hReduction : ∀ n,
      A n = scalarBubbleAnalytic m ⟨E ^ 2, ε n⟩ -
        scalarBubbleAnalytic m ⟨E ^ 2, -ε n⟩) :
    let g := deriv (fun r : ℝ => Real.sqrt (r ^ 2 + m ^ 2) +
      Real.sqrt (r ^ 2 + m ^ 2) - E) k
    Tendsto A atTop
      (𝓝 ((((4 * Real.pi) ^ 2 * twoBodyCutAngularIntegral k e₁ e₂ g : ℝ) : ℂ) * I)) := by
  dsimp only
  have hCut := scalar_bubble_external_cut_eq_shell
    m E k e₁ e₂ hm hE hShell ε hε hLim
  have hA : A = (fun n => scalarBubbleAnalytic m ⟨E ^ 2, ε n⟩ -
      scalarBubbleAnalytic m ⟨E ^ 2, -ε n⟩) := funext hReduction
  rw [hA]
  exact hCut

end Coelestis.QuantumFieldTheory
