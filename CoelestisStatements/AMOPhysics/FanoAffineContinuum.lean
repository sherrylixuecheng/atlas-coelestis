import CoelestisStatements.AMOPhysics.FanoFlatContinuum

/-!
# AM-51 · Boundary self-energy for an affine continuum density (part of AM-28)

The coupling density is affine on a finite band. Dividing its numerator
by the channel denominator reduces the upper-half-plane self-energy to
one flat-band term and a constant correction. Its exact interior boundary
value has the local density times the flat-band logarithmic shift, a
finite correction proportional to the band length, and the on-shell
half-width π times the local density. General spectral densities and the
observed continuum optical intensity remain open.
-/

set_option autoImplicit false
open Complex Filter MeasureTheory Set
open scoped Topology

namespace Coelestis.AMOPhysics

/-- Continuum self-energy for the band density u ↦ m u + k. -/
noncomputable def fanoAffineSelfEnergy (a b m k : ℝ) (z : ℂ) : ℂ :=
  ∫ u in a..b, ((m * u + k : ℝ) : ℂ) / (z - (u : ℂ))

/-- Exact self-energy for an affine coupling density in the upper half plane. -/
theorem fano_affine_self_energy_eval (a b m k : ℝ) (z : ℂ) (hz : 0 < z.im) :
    fanoAffineSelfEnergy a b m k z =
      ((m : ℂ) * z + k) * fanoFlatSelfEnergy a b 1 z - ((m * (b - a) : ℝ) : ℂ) := by
  sorry

/-- Exact principal shift and half-width of the affine band density. -/
theorem fano_affine_self_energy_boundary (a b m k x : ℝ) (ha : a < x) (hb : x < b) :
    Tendsto (fun ε : ℝ => fanoAffineSelfEnergy a b m k ((x : ℂ) + (ε : ℂ) * I)) (𝓝[>] 0)
      (𝓝 ((fanoFlatShift a b (m * x + k) x : ℂ) -
        ((m * (b - a) : ℝ) : ℂ) - ((Real.pi * (m * x + k) : ℝ) : ℂ) * I)) := by
  sorry

end Coelestis.AMOPhysics
