import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic

/-!
# CP-19 · Berlin–Kac infrared criterion

Unit lattice spacing and nearest-neighbour gap 2 ∑ (1 − cos kᵢ).
On the Brillouin cube the gap is comparable to the squared Euclidean norm.
This gap is twice the CP-44 symbol in its reduced units.
Polar integration therefore reduces the massless resolvent to r^(d−3) near zero.
The value assigned at the origin by total inversion is immaterial in positive dimension.
This does not derive the thermodynamic free energy or the saddle equation.
Neither the thermodynamic limit nor a phase transition is proved.
-/

open MeasureTheory Metric Set Real
set_option autoImplicit false

namespace Coelestis.CriticalPhenomena

variable {d : ℕ}

def berlinKacZone (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {k | ∀ i, |k i| ≤ π}

noncomputable def berlinKacGap (k : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i, 2 * (1 - Real.cos (k i))

/-- The massless lattice Green function is integrable precisely above dimension two. -/
theorem berlinKac_infrared_iff [NeZero d] :
    IntegrableOn (fun k : EuclideanSpace ℝ (Fin d) => (berlinKacGap k)⁻¹)
      (berlinKacZone d) ↔ 2 < d := by
  sorry

end Coelestis.CriticalPhenomena
