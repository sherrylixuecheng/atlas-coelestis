import CoelestisStatements.QuantumFieldTheory.SchwingerLongitudinalBins
import CoelestisStatements.QuantumFieldTheory.SchwingerVacuumDecay

/-!
# QF-25 · Continuum limit of transverse cells and longitudinal persistence

Sample the transverse occupation at the lower-left corner of each square
cell of side 1/(n+1). Its logarithmic no-pair weight is dominated by an
integrable Gaussian independent of mesh. Integrate the resulting cell-step
function and combine its continuum limit with the longitudinal mode count.
For the prescribed spinor occupation this gives the full series from the
discretized no-pair factors. Dirac mode scattering remains outside the result.
-/

set_option autoImplicit false
open MeasureTheory Filter
open scoped Topology
namespace Coelestis.QuantumFieldTheory

/-- Grid sampling at the lower endpoint, including negative momenta. -/
noncomputable def schwingerGridPoint (n : ℕ) (x : ℝ) : ℝ :=
  (⌊((n : ℝ) + 1) * x⌋ : ℤ) / ((n : ℝ) + 1)


/-- The mesh integral of logarithmic cell weights converges to the transverse
continuum integral for the constant-field occupation. -/
theorem schwinger_transverse_grid_limit (b m : ℝ) (hb : 0 < b) (hm : 0 < m) :
    Tendsto (fun n : ℕ => ∫ p : ℝ × ℝ, -Real.log (1 -
      schwingerModeOccupation b m (schwingerGridPoint n p.1) (schwingerGridPoint n p.2)))
      atTop (𝓝 (∫ p : ℝ × ℝ, -Real.log (1 - schwingerModeOccupation b m p.1 p.2))) := by
  sorry

/-- The normalized log of the discretized mode persistence factors converges
to the Schwinger series as the transverse mesh shrinks and the longitudinal
observation time grows. -/
theorem schwinger_grid_vacuum_decay (b m L : ℝ)
    (hb : 0 < b) (hm : 0 < m) (hL : 0 < L) :
    Tendsto (fun n : ℕ => (2 / (L * (2 * Real.pi) ^ 2)) *
      (∫ p : ℝ × ℝ,
        -Real.log ((1 - schwingerModeOccupation b m (schwingerGridPoint n p.1)
          (schwingerGridPoint n p.2)) ^
          (schwingerLongitudinalBins b L ((n : ℝ) + 1)).card) / ((n : ℝ) + 1)))
      atTop (𝓝 (b ^ 2 / (4 * Real.pi ^ 3) * ∑' n : ℕ,
        Real.exp (-(n + 1 : ℝ) * Real.pi * m ^ 2 / b) / (n + 1 : ℝ) ^ 2)) := by
  sorry

end Coelestis.QuantumFieldTheory
