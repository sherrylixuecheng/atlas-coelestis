import CoelestisStatements.SolidElectronic.WannierHilbertLocalization
import CoelestisStatements.SolidElectronic.WannierPhysicalBlochFourier
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# BS-15 · Angular and torus normalizations of Bloch coefficients

Continuous coordinatewise (2π)-periodic angular functions descend to
the unit torus by rescaling. One-dimensional substitution and Bochner
Fubini identify the two and three angular integrations with a single
normalized torus Fourier coefficient evaluated at the negative lattice
index. The convention matches the positive inverse Bloch phase.

Reference: Brouder et al., *Exponential Localization of Wannier Functions in
Insulators*, Phys. Rev. Lett. 98 (2007), 046402, Eq. (1),
doi:10.1103/PhysRevLett.98.046402.
Catalogue parent BS-15. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.SolidElectronic

open MeasureTheory

-- Match the normalized measure in Mathlib's torus Fourier basis.
noncomputable local instance angularBlochMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance angularBlochProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

open Complex Set MeasureTheory UnitAddTorus
open scoped Classical Topology

/-- A continuous angular function with each reciprocal coordinate period
(2π) defines a continuous function on the normalized Brillouin torus. -/
theorem wannier_angular_continuous_torus_descend {d E : Type*} [Fintype d] [DecidableEq d]
    [TopologicalSpace E]
    (u : (d → ℝ) → E) (hu : Continuous u)
    (hPer : ∀ j, Function.Periodic u (Pi.single j (2 * Real.pi))) :
    ∃ v : C(UnitAddTorus d, E), ∀ x : d → ℝ,
      v (fun j => ((x j / (2 * Real.pi) : ℝ) : UnitAddCircle)) = u x := by
  sorry

/-- One angular coefficient is the corresponding normalized unit-circle
Bochner integral. Index `m` carries the positive inverse phase. -/
theorem wannier_angular_strip_coeff_eq_unit_circle {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    (u : ℂ → E) (v : UnitAddCircle → E) (m : ℤ)
    (hReal : ∀ x : ℝ, u x = v ((x / (2 * Real.pi) : ℝ) : UnitAddCircle)) :
    wannierHilbertStripCoeff u m = ∫ t : UnitAddCircle, AddCircle.fourier m t • v t := by
  sorry

/-- Two angular integrations give the normalized torus coefficient at the
negative lattice index. -/
theorem wannier_angular_two_coeff_eq_torus {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (u : ℂ → ℂ → E) (v : C(UnitAddTorus (Fin 2), E)) (m n : ℤ)
    (hReal : ∀ x y : ℝ, u x y =
      v ![((x / (2 * Real.pi) : ℝ) : UnitAddCircle), ((y / (2 * Real.pi) : ℝ) : UnitAddCircle)]) :
    wannierHilbertTwoDimensionalCoeff u m n = mFourierCoeff v (-![m,n]) := by
  sorry

/-- Three angular integrations give the normalized torus coefficient at
the negative lattice index, with the same phase convention. -/
theorem wannier_angular_three_coeff_eq_torus {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (u : ℂ → ℂ → ℂ → E) (v : C(UnitAddTorus (Fin 3), E)) (m n l : ℤ)
    (hReal : ∀ x y z : ℝ, u x y z =
      v ![((x / (2 * Real.pi) : ℝ) : UnitAddCircle),
        ((y / (2 * Real.pi) : ℝ) : UnitAddCircle), ((z / (2 * Real.pi) : ℝ) : UnitAddCircle)]) :
    wannierHilbertThreeDimensionalCoeff u m n l = mFourierCoeff v (-![m,n,l]) := by
  sorry

/-- The normalized Fourier integral is unchanged when a continuous torus
section is viewed as an (L²) equivalence class. -/
theorem wannier_torus_fourier_toLp {d E : Type*} [Fintype d]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (v : C(UnitAddTorus d, E)) (R : d → ℤ) :
    mFourierCoeff (ContinuousMap.toLp 2 volume ℂ v) (-R) = mFourierCoeff v (-R) := by
  sorry

end Coelestis.SolidElectronic
