-- This import provides StarkL2 and the Hilbert basis with the same witnesses as the solution.
import Coelestis.SolidElectronic.StarkLadderPropagator

/-!
# BS-18 · Exact spectrum of the closed Wannier–Stark ladder

In the proved Bessel basis, the natural domain consists of the ladder
coefficients for which multiplication by the energy sequence remains in
`ℓ²`. The graph is closed because its defining coordinate equations are
closed. Off the ladder the distance from the integer-spaced energies is
positive, so reciprocal coordinate multiplication gives the unique solution
and a uniform bound. At a ladder energy the corresponding coordinate cannot
be in the range of the shifted operator. The closed realization acts by
the prescribed pointwise tight-binding Hamiltonian in site coordinates.
-/

set_option autoImplicit false
open scoped ENNReal InnerProductSpace
open Complex

namespace Coelestis.SolidElectronic

/-- Natural domain of energy multiplication in ladder coordinates. -/
def StarkLadderDomain (E₀ Δ : ℝ) :=
  {c : StarkL2 // Memℓp (fun n : ℤ => (starkEnergy E₀ Δ n : ℂ) * c n) 2}

/-- The shifted diagonal operator on its natural domain. -/
noncomputable def starkLadderShift (E₀ Δ : ℝ) (ζ : ℂ) (c : StarkLadderDomain E₀ Δ) : StarkL2 :=
  (⟨_, c.property⟩ : StarkL2) - ζ • c.val

/-- The resolvent condition for the closed realization in ladder coordinates. -/
def StarkLadderResolvent (E₀ Δ : ℝ) (ζ : ℂ) : Prop :=
  ∃ C : ℝ, 0 < C ∧
    (∀ y : StarkL2, ∃! c : StarkLadderDomain E₀ Δ, starkLadderShift E₀ Δ ζ c = y) ∧
    ∀ c : StarkLadderDomain E₀ Δ, ‖c.val‖ ≤ C * ‖starkLadderShift E₀ Δ ζ c‖

/-- The graph is closed for any spectral shift. -/
theorem stark_ladder_graph_closed (E₀ Δ : ℝ) (ζ : ℂ) :
    IsClosed {p : StarkL2 × StarkL2 | ∃ c : StarkLadderDomain E₀ Δ,
      c.val = p.1 ∧ starkLadderShift E₀ Δ ζ c = p.2} := by
  sorry

/-- The shifted diagonal operator has an everywhere-defined bounded inverse
exactly when the energy is outside the Wannier–Stark ladder. -/
theorem stark_ladder_resolvent_iff (E₀ Δ : ℝ) (hΔ : Δ ≠ 0) (ζ : ℂ) :
    StarkLadderResolvent E₀ Δ ζ ↔ ∀ n : ℤ, (starkEnergy E₀ Δ n : ℂ) ≠ ζ := by
  sorry

/-- The graph action on its natural domain agrees with the tight-binding
formula after transfer to the site Hilbert space. -/
theorem stark_ladder_shift_site (E₀ t Δ : ℝ) (hΔ : Δ ≠ 0) (ζ : ℂ)
    (c : StarkLadderDomain E₀ Δ) (m : ℤ) :
    let U := (starkHilbertBasis t Δ hΔ).repr
    U.symm (starkLadderShift E₀ Δ ζ c) m =
      starkHamiltonian E₀ t Δ (U.symm c.val) m - ζ * U.symm c.val m := by
  sorry

/-- The spectrum of the closed ladder realization consists precisely
of the energies `E₀ + n Δ`. -/
theorem stark_ladder_spectrum_iff (E₀ Δ : ℝ) (hΔ : Δ ≠ 0) (ζ : ℂ) :
    ¬ StarkLadderResolvent E₀ Δ ζ ↔ ∃ n : ℤ, (starkEnergy E₀ Δ n : ℂ) = ζ := by
  sorry

end Coelestis.SolidElectronic
