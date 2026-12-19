import CoelestisStatements.ChemicalEngineering.GraetzSturmOrthogonality

/-!
# CE-10 · Existence and uniqueness for the forced radial Graetz equation

For a continuous source f, integrate the weighted equation
−(r R′)′ = r(1−r²)f from a regular axis, then integrate the radial
gradient from the wall, where R vanishes. The apparent division by
r is removable because the accumulated source has derivative zero
at the axis. This constructs the Green inverse before spectral
analysis. Its compact self-adjoint realization and completeness of
the Graetz modes are separate.
-/

set_option autoImplicit false

namespace Coelestis.ChemicalEngineering

open Set MeasureTheory
open scoped Topology

/-- Weighted source accumulated from the axis. -/
noncomputable def graetzRadialAccumulation (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..r, graetzRadialWeight s * f s

/-- The Green inverse of the radial differential expression with zero wall data. -/
noncomputable def graetzRadialGreen (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ s in r..(1 : ℝ), graetzRadialAccumulation f s / s

/-- The normalized accumulated source extends continuously through the axis. -/
theorem graetz_radial_source_quotient_continuous (f : ℝ → ℝ) (hf : Continuous f) :
    Continuous (fun s => graetzRadialAccumulation f s / s) := by
  sorry

/-- The constructed profile solves the source equation and both boundary conditions. -/
theorem graetz_radial_green_solves (f : ℝ → ℝ) (hf : Continuous f) :
    graetzRadialGreen f 1 = 0 ∧ deriv (graetzRadialGreen f) 0 = 0 ∧
      ∀ r, HasDerivAt (fun s => s * deriv (graetzRadialGreen f) s)
        (-(graetzRadialWeight r * f r)) r := by
  sorry

/-- Any classical profile with the regular-axis flux and zero wall data
equals the Green inverse throughout the physical tube. -/
theorem graetz_radial_green_unique (f : ℝ → ℝ) (hf : Continuous f)
    (R J : ℝ → ℝ) (hR : ContinuousOn R (Icc 0 1)) (hWall : R 1 = 0) (hAxis : J 0 = 0)
    (hJ : ∀ r ∈ Icc (0 : ℝ) 1, HasDerivAt J (-(graetzRadialWeight r * f r)) r)
    (hFlux : ∀ r ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ R r ∧ J r = r * deriv R r) :
    ∀ r ∈ Icc (0 : ℝ) 1, R r = graetzRadialGreen f r := by
  sorry

end Coelestis.ChemicalEngineering
