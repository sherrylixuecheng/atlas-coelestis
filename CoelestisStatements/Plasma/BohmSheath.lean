import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# Cold-ion Bohm entrance criterion (PL-20)

Let x be the potential energy drop divided by the ion mass times the square
of its entrance speed. Cold-ion energy and number flux give the normalized
ion density (sqrt(1+2x))⁻¹. Boltzmann electrons have normalized density
exp(−a x), with a = M u²/T and T the positive electron temperature in energy
units. A positive-ion sheath requires nonnegative net charge on the sheath
side of the quasineutral edge. Its one-sided slope must then be nonnegative,
giving the Bohm threshold. The theorem is a necessary condition for this model.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open scoped NNReal

/-- Normalized charge density, using normalized drop x and ratio a = M u²/T. -/
noncomputable def bohmCharge (a x : ℝ) : ℝ :=
  (Real.sqrt (1 + 2 * x))⁻¹ - Real.exp (-a * x)

/-- Normalized cold-ion density from energy and particle-flux conservation.
The positive velocity ratio s uses the incoming branch of the ion flow. -/
theorem bohm_ion_density_of_flux_energy {x ni s : ℝ} (hs : 0 < s)
    (hEnergy : s ^ 2 = 1 + 2 * x) (hFlux : ni * s = 1) :
    ni = (Real.sqrt (1 + 2 * x))⁻¹ := by
  sorry

/-- The charge vanishes at the edge and its derivative there is a − 1. -/
theorem bohm_charge_edge (a : ℝ) :
    bohmCharge a 0 = 0 ∧ HasDerivAt (bohmCharge a) (a - 1) 0 := by
  sorry

/-- A quasineutral entrance with a right-sided local minimum of the net
charge has entrance speed at least the ion sound speed sqrt(T/M). -/
theorem bohm_entrance_speed {M T u : ℝ} (hM : 0 < M) (hT : 0 < T) (hu : 0 < u)
    (hSheath : IsLocalMinOn (bohmCharge (M * u ^ 2 / T)) (Set.Ici 0) 0) :
    Real.sqrt (T / M) ≤ u := by
  sorry

end Coelestis.Plasma
