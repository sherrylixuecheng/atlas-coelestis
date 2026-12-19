import Mathlib

/-!
# CD-14 · Bloch eigenvector charts and their transition factor

For a gapped two-band Pauli Hamiltonian, the two explicit
eigenvectors of eigenvalue r are nonzero on the complements
of the south and north poles, respectively. On their overlap
the transition phase is determined by the planar Bloch
coordinates. This gives the chart identity needed to relate
Berry flux to valley winding. The winding theorem across the
Brillouin torus and the occupied-band convention remain separate.
-/

set_option autoImplicit false
open Complex Matrix
open scoped Matrix

namespace Coelestis.CondensedMatter

noncomputable def haldanePauliMatrix (x y z : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(z : ℂ), (x : ℂ) - y * I; (x : ℂ) + y * I, -(z : ℂ)]

noncomputable def haldaneNorthChart (x y z r : ℝ) : Fin 2 → ℂ :=
  ![(r : ℂ) + z, (x : ℂ) + y * I]

noncomputable def haldaneSouthChart (x y z r : ℝ) : Fin 2 → ℂ :=
  ![(x : ℂ) - y * I, (r : ℂ) - z]

theorem haldane_chart_eigenvectors (x y z r : ℝ)
    (hr : r ^ 2 = x ^ 2 + y ^ 2 + z ^ 2) :
    haldanePauliMatrix x y z *ᵥ haldaneNorthChart x y z r =
      (r : ℂ) • haldaneNorthChart x y z r ∧
    haldanePauliMatrix x y z *ᵥ haldaneSouthChart x y z r =
      (r : ℂ) • haldaneSouthChart x y z r := by
  have hr' : (r : ℂ) ^ 2 = (x : ℂ) ^ 2 + (y : ℂ) ^ 2 + (z : ℂ) ^ 2 := by exact_mod_cast hr
  constructor <;> funext i <;> fin_cases i <;>
    simp [haldanePauliMatrix, haldaneNorthChart, haldaneSouthChart,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
    first | (ring; done) | linear_combination -hr' - (y : ℂ) ^ 2 * Complex.I_sq

theorem haldane_chart_transition (x y z r : ℝ)
    (hr : r ^ 2 = x ^ 2 + y ^ 2 + z ^ 2) :
    ((x : ℂ) - y * I) • haldaneNorthChart x y z r =
      ((r : ℂ) + z) • haldaneSouthChart x y z r := by
  have hr' : (r : ℂ) ^ 2 = (x : ℂ) ^ 2 + (y : ℂ) ^ 2 + (z : ℂ) ^ 2 := by exact_mod_cast hr
  funext i
  fin_cases i <;> simp [haldaneNorthChart, haldaneSouthChart]
  · ring
  · linear_combination -hr' - (y : ℂ) ^ 2 * Complex.I_sq

theorem haldane_chart_nonzero (x y z r : ℝ) :
    (r + z ≠ 0 → haldaneNorthChart x y z r ≠ 0) ∧
    (r - z ≠ 0 → haldaneSouthChart x y z r ≠ 0) := by
  constructor
  · intro hr h
    have h' := congrFun h (0 : Fin 2)
    exact hr (by exact_mod_cast (show ((r : ℂ) + z) = 0 from h'))
  · intro hr h
    have h' := congrFun h (1 : Fin 2)
    exact hr (by exact_mod_cast (show ((r : ℂ) - z) = 0 from h'))

end Coelestis.CondensedMatter