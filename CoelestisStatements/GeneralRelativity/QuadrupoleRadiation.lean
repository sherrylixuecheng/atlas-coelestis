import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-!
# GR-09 · Einstein quadrupole radiation formula

In the linearized, slow-motion, isolated-source wave zone, let `A` be the third
retarded-time derivative of the symmetric trace-free mass moment in the
convention `Qᵢⱼ = ∫ ρ(x) (xᵢ xⱼ − δᵢⱼ |x|²/3) d³x`.
The leading strain derivative and radial flux normalization are inputs:
`ḣᵀᵀ = (2G/(c⁴r)) Aᵀᵀ` and `F = c³ tr((ḣᵀᵀ)²)/(32πG)`.
These inputs use the modern normalization of the quadrupole formula.

Angular integration is represented by a linear functional normalized by
`4π`, with the usual isotropic second and fourth moments on unit directions.
The calculation first contracts the TT projection using `P² = P`, then uses
the angular moments to obtain the factor `2/5`. Multiplication by the area
`4πr²` gives the luminosity coefficient `G/(5c⁵)`.
The angular calculation is at one retarded time; any subsequent wave-cycle
average acts on both sides. The field equation, the wave-zone approximations,
and construction of spherical surface measure are outside this statement.
-/

namespace Coelestis.GeneralRelativity

open Matrix
open scoped BigOperators

/-- Spatial propagation directions with Euclidean length one. -/
abbrev QuadrupoleDirection := {n : Fin 3 → ℝ // ∑ i, n i ^ 2 = 1}

/-- The orthogonal projection onto the plane perpendicular to the line of sight. -/
noncomputable def quadrupoleTransverse (n : QuadrupoleDirection) : Matrix (Fin 3) (Fin 3) ℝ :=
  1 - vecMulVec n.1 n.1

/-- The transverse-traceless part of a symmetric spatial tensor. -/
noncomputable def quadrupoleTT (n : QuadrupoleDirection) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  let P := quadrupoleTransverse n
  P * A * P - (trace (P * A) / 2) • P

/-- A coordinate function on unit directions. -/
def quadrupoleCoord (i : Fin 3) (n : QuadrupoleDirection) : ℝ := n.1 i

/-- Kronecker delta for the spatial coordinate indices. -/
noncomputable def quadrupoleDelta (i j : Fin 3) : ℝ := (1 : Matrix (Fin 3) (Fin 3) ℝ) i j

/-- The normalized solid-angle moments required by the TT average. -/
structure QuadrupoleAngularMoments (mean : (QuadrupoleDirection → ℝ) →ₗ[ℝ] ℝ) : Prop where
  constant : mean 1 = 1
  second (i j : Fin 3) :
    mean (quadrupoleCoord i * quadrupoleCoord j) = quadrupoleDelta i j / 3
  fourth (i j k l : Fin 3) :
    mean (quadrupoleCoord i * quadrupoleCoord j * quadrupoleCoord k * quadrupoleCoord l) =
      (quadrupoleDelta i j * quadrupoleDelta k l + quadrupoleDelta i k * quadrupoleDelta j l +
        quadrupoleDelta i l * quadrupoleDelta j k) / 15

/-- The radial flux density before a wave-cycle average, from the leading TT strain derivative. -/
noncomputable def quadrupoleFlux (G c r : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ)
    (n : QuadrupoleDirection) : ℝ :=
  let strainRate := (2 * G / (c ^ 4 * r)) • quadrupoleTT n A
  c ^ 3 / (32 * Real.pi * G) * trace (strainRate * strainRate)

/-- Normalized angular average of the squared TT amplitude of a symmetric trace-free tensor. -/
theorem quadrupoleTT_mean_sq (mean : (QuadrupoleDirection → ℝ) →ₗ[ℝ] ℝ)
    (hm : QuadrupoleAngularMoments mean) (A : Matrix (Fin 3) (Fin 3) ℝ)
    (hSymm : Aᵀ = A) (hTrace : trace A = 0) :
    mean (fun n => trace (quadrupoleTT n A * quadrupoleTT n A)) =
      (2 / 5 : ℝ) * trace (A * A) := by
  sorry

/-- Leading quadrupole luminosity through a wave-zone sphere in the trace-free moment convention. -/
theorem einsteinQuadrupolePower (G c r : ℝ) (hG : 0 < G) (hc : 0 < c) (hr : 0 < r)
    (mean : (QuadrupoleDirection → ℝ) →ₗ[ℝ] ℝ) (hm : QuadrupoleAngularMoments mean)
    (A : Matrix (Fin 3) (Fin 3) ℝ) (hSymm : Aᵀ = A) (hTrace : trace A = 0) :
    4 * Real.pi * r ^ 2 * mean (quadrupoleFlux G c r A) =
      G / (5 * c ^ 5) * trace (A * A) := by
  sorry

end Coelestis.GeneralRelativity
