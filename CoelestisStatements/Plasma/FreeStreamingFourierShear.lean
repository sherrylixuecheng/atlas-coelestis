import LandauDamping.Physical.CoeffShear
import LandauDamping.Physical.Shear

/-!
# Fourier shear and density trace for free transport (PL-16)

The initial datum is complex-valued, jointly continuous, position-periodic with period `2π`
in each coordinate, and integrable on the product of the fundamental box and velocity space.
Free transport pulls the datum back by `x ↦ x - t v`. Translation on each periodic position fibre
preserves the integral of its norm. The resulting product integrability lets the vendored analysis
identity shift the velocity frequency by `t k`. At zero velocity frequency the transform is the
position coefficient of the velocity integral.

We use the vendored `physCoeff` and `boxCoeff` conventions. Both use the negative exponential
and the spatial factor `(2π)^(-d/2)` against Lebesgue measure on the box. The velocity transform is
against Lebesgue measure with no prefactor. The statement concerns force-free transport and
provides the identity needed to transfer any initial coefficient bound to the density mode.

Catalogue id: PL-16. Draft author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open CylinderFourier FieldTrace Geometry MeasureTheory PeriodicBox
open LandauDamping.Limit

namespace Coelestis.Plasma

noncomputable section

variable {d : ℕ}

/-- The free-transport characteristic formula on the periodic cover. -/
def freeStreamingState (g : X d → EuclideanSpace ℝ (Fin d) → ℂ) (t : ℝ)
    (x : X d) (v : EuclideanSpace ℝ (Fin d)) : ℂ :=
  g (x - t • euclideanToX v) v

/-- The spatial density of the free-transport state. -/
def freeStreamingDensity (g : X d → EuclideanSpace ℝ (Fin d) → ℂ) (t : ℝ)
    (x : X d) : ℂ :=
  ∫ v : EuclideanSpace ℝ (Fin d), freeStreamingState g t x v

/-- The Fourier transform of the transported initial datum is its shifted transform.
Only the initial datum needs an integrability hypothesis. -/
theorem freeStreaming_physCoeff {g : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hper : ∀ v, PeriodicX2pi (fun x => g x v))
    (hcont : Continuous (fun p : X d × EuclideanSpace ℝ (Fin d) => g p.1 p.2))
    (hg : Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) => g p.1 p.2)
      (physProdMeasure d))
    (t : ℝ) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    physCoeff (freeStreamingState g t) k η =
      physCoeff g k (η + t • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d))) := by
  sorry

/-- The density mode is the initial Fourier transform on the ballistic frequency line.
The initial datum need only be continuous, periodic and jointly integrable. -/
theorem freeStreaming_densityCoeff {g : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hper : ∀ v, PeriodicX2pi (fun x => g x v))
    (hcont : Continuous (fun p : X d × EuclideanSpace ℝ (Fin d) => g p.1 p.2))
    (hg : Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) => g p.1 p.2)
      (physProdMeasure d))
    (t : ℝ) (k : LatticeVec d) :
    boxCoeff (freeStreamingDensity g t) k =
      physCoeff g k (t • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d))) := by
  sorry

end

end Coelestis.Plasma
