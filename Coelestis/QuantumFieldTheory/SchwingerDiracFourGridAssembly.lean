import Coelestis.QuantumFieldTheory.SchwingerDiracFourIncoming
import Coelestis.QuantumFieldTheory.SchwingerProductLimit
import Coelestis.QuantumFieldTheory.SchwingerTransverseGrid

/-!
# Four-component Dirac occupations in the Schwinger box-grid limit (QF-25)

Use a constant longitudinal field with sweep rate `b > 0` in a periodic
longitudinal box of length `L > 0`. At each canonical momentum `2πk/L` and
transverse momentum, take the outgoing positive-energy weight of a normalized
incoming four-component Dirac trajectory. The one-particle scattering theorem
fixes every bin occupation. The independent-mode persistence model then uses
these bin occupations, counts two equivalent spin channels, and evaluates the
transverse mesh and longitudinal observation-time limit for `m > 0`.

Independent-mode multiplication and the two-channel count specify the model.
The finite-time evolution of a many-body vacuum and the identification with a
renormalized effective action are outside its scope.

Catalogue parent: QF-25. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory
open scoped Topology

namespace Coelestis.QuantumFieldTheory

/-- The probability at each box momentum is the outgoing limit of a
normalized incoming four-component mode at that same momentum. -/
def IsSchwingerDiracFourGridOccupation (b m L : ℝ)
    (occupation : ℕ → ℝ → ℝ → ℝ) : Prop :=
  ∀ (k : ℕ) (px py : ℝ),
    let q := 2 * Real.pi * (k : ℝ) / L
    ∃ ψ : ℝ → Fin 4 → ℂ, IsSchwingerDiracFourMode b q m px py ψ ∧
      schwingerDiracFourNormSq (ψ 0) = 1 ∧
      Tendsto (fun t => schwingerDiracFourPositiveWeight m px py (q + b * t) (ψ t))
        atBot (𝓝 0) ∧
      Tendsto (fun t => schwingerDiracFourPositiveWeight m px py (q + b * t) (ψ t))
        atTop (𝓝 (occupation k px py))

/-- The incoming scattering solutions furnish box occupations at all
longitudinal and transverse momentum labels. -/
theorem schwinger_dirac_four_grid_occupation_exists (b m L : ℝ) (hb : 0 < b) :
    ∃ occupation : ℕ → ℝ → ℝ → ℝ, IsSchwingerDiracFourGridOccupation b m L occupation := by
  refine ⟨fun _ px py => schwingerModeOccupation b m px py, ?_⟩
  intro k px py
  exact schwinger_dirac_four_exists_incoming b (2 * Real.pi * (k : ℝ) / L) m px py hb

/-- Independent-mode persistence formed from the outgoing weight at each
box momentum has the Schwinger vacuum-decay series as its normalized limit. -/
theorem schwinger_dirac_four_grid_vacuum_decay (b m L : ℝ)
    (hb : 0 < b) (hm : 0 < m) (hL : 0 < L) (occupation : ℕ → ℝ → ℝ → ℝ)
    (hScattering : IsSchwingerDiracFourGridOccupation b m L occupation) :
    Tendsto (fun n : ℕ => (2 / (L * (2 * Real.pi) ^ 2)) *
      (∫ p : ℝ × ℝ,
        -Real.log (spinorVacuumProduct (schwingerLongitudinalBins b L ((n : ℝ) + 1))
          (fun _ => 1) (fun k => occupation k (schwingerGridPoint n p.1)
            (schwingerGridPoint n p.2))) / ((n : ℝ) + 1))) atTop
      (𝓝 (b ^ 2 / (4 * Real.pi ^ 3) * ∑' n : ℕ,
        Real.exp (-(n + 1 : ℝ) * Real.pi * m ^ 2 / b) / (n + 1 : ℝ) ^ 2)) := by
  have hOccupation (k : ℕ) (px py : ℝ) :
      occupation k px py = schwingerModeOccupation b m px py := by
    obtain ⟨ψ, hMode, hNorm, hIncoming, hOutgoing⟩ := hScattering k px py
    have hExact := schwinger_dirac_four_scattering_occupation b
      (2 * Real.pi * (k : ℝ) / L) m px py hb ψ hMode hNorm hIncoming
    exact tendsto_nhds_unique hOutgoing hExact
  simpa only [spinorVacuumProduct, hOccupation, pow_one, Finset.prod_const] using
    schwinger_grid_vacuum_decay b m L hb hm hL

end Coelestis.QuantumFieldTheory
