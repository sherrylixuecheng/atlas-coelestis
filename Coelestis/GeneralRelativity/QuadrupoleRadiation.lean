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

private theorem trace_tt_sq (n : QuadrupoleDirection) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    trace (quadrupoleTT n A * quadrupoleTT n A) = trace (A * quadrupoleTT n A) := by
  let N := vecMulVec n.1 n.1
  let P := quadrupoleTransverse n
  have hn : n.1 ⬝ᵥ n.1 = 1 := by simpa only [dotProduct, pow_two] using n.2
  have hN : N * N = N := by
    simp [N, vecMulVec_mul_vecMulVec, hn]
  have hP : P * P = P := by
    change (1 - N) * (1 - N) = 1 - N
    simp only [sub_mul, mul_sub, one_mul, mul_one, hN, sub_self, sub_zero]
  have hPT : trace P = 2 := by
    change trace (1 - N) = 2
    norm_num [N, trace_vecMulVec, hn]
  let B := P * A * P
  let a := trace (P * A) / 2
  have hBP : B * P = B := by simp only [B, mul_assoc, hP]
  have hPB : P * B = B := by
    simp only [B, ← mul_assoc, hP]
  have hBT : trace B = trace (P * A) := by
    dsimp only [B]
    rw [trace_mul_cycle, hP]
  have hBB : trace (B * B) = trace (A * B) := by
    rw [show B * B = P * (A * B) by
      calc
        B * B = P * A * (P * B) := by simp only [B, mul_assoc]
        _ = P * (A * B) := by rw [hPB, mul_assoc]]
    rw [trace_mul_comm, mul_assoc, hBP]
  change trace ((B - a • P) * (B - a • P)) = trace (A * (B - a • P))
  simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, hBP, hPB, hP,
    trace_sub, trace_smul, smul_eq_mul, hBT, hBB, trace_mul_comm A P, hPT, a]
  ring

private theorem trace_tt_expansion (n : QuadrupoleDirection) (A : Matrix (Fin 3) (Fin 3) ℝ)
    (hTrace : trace A = 0) :
    trace (A * quadrupoleTT n A) =
      trace (A * A) - 2 * (∑ i, ∑ j, (A * A) i j * (n.1 i * n.1 j)) +
        (1 / 2 : ℝ) * (∑ i, ∑ j, ∑ k, ∑ l,
          (A i j * A k l) * (n.1 i * n.1 j * n.1 k * n.1 l)) := by
  have h22 : A 2 2 = -A 0 0 - A 1 1 := by
    simp only [trace, diag_apply, Fin.sum_univ_three] at hTrace
    linarith
  simp only [quadrupoleTT, quadrupoleTransverse, mul_sub, sub_mul, one_mul, mul_one,
    trace_sub, trace_smul, Matrix.mul_smul, smul_eq_mul, hTrace]
  simp only [trace, diag_apply, Matrix.mul_apply, Fin.sum_univ_three, vecMulVec_apply, h22]
  ring

/-- Normalized angular average of the squared TT amplitude of a symmetric trace-free tensor. -/
theorem quadrupoleTT_mean_sq (mean : (QuadrupoleDirection → ℝ) →ₗ[ℝ] ℝ)
    (hm : QuadrupoleAngularMoments mean) (A : Matrix (Fin 3) (Fin 3) ℝ)
    (hSymm : Aᵀ = A) (hTrace : trace A = 0) :
    mean (fun n => trace (quadrupoleTT n A * quadrupoleTT n A)) =
      (2 / 5 : ℝ) * trace (A * A) := by
  have hf :
      (fun n => trace (quadrupoleTT n A * quadrupoleTT n A)) =
        trace (A * A) • (1 : QuadrupoleDirection → ℝ) -
          (2 : ℝ) • (∑ i, ∑ j, (A * A) i j • (quadrupoleCoord i * quadrupoleCoord j)) +
          (1 / 2 : ℝ) • (∑ i, ∑ j, ∑ k, ∑ l, (A i j * A k l) •
            (quadrupoleCoord i * quadrupoleCoord j * quadrupoleCoord k * quadrupoleCoord l)) := by
    funext n
    rw [trace_tt_sq, trace_tt_expansion n A hTrace]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, Finset.sum_apply,
      Pi.mul_apply, smul_eq_mul, mul_one, quadrupoleCoord]
  rw [hf]
  simp only [map_add, map_sub, map_smul, map_sum, smul_eq_mul, hm.constant, hm.second, hm.fourth]
  have hs (i j : Fin 3) : A i j = A j i := by
    exact congrFun (congrFun hSymm j) i
  have h10 := hs 1 0
  have h20 := hs 2 0
  have h21 := hs 2 1
  have h22 : A 2 2 = -A 0 0 - A 1 1 := by
    simp only [trace, diag_apply, Fin.sum_univ_three] at hTrace
    linarith
  norm_num [quadrupoleDelta, Matrix.one_apply, trace, Matrix.mul_apply, Fin.sum_univ_three,
    h10, h20, h21, h22]
  ring

/-- Leading quadrupole luminosity through a wave-zone sphere in the trace-free moment convention. -/
theorem einsteinQuadrupolePower (G c r : ℝ) (hG : 0 < G) (hc : 0 < c) (hr : 0 < r)
    (mean : (QuadrupoleDirection → ℝ) →ₗ[ℝ] ℝ) (hm : QuadrupoleAngularMoments mean)
    (A : Matrix (Fin 3) (Fin 3) ℝ) (hSymm : Aᵀ = A) (hTrace : trace A = 0) :
    4 * Real.pi * r ^ 2 * mean (quadrupoleFlux G c r A) =
      G / (5 * c ^ 5) * trace (A * A) := by
  have hf : quadrupoleFlux G c r A =
      (c ^ 3 / (32 * Real.pi * G) * (2 * G / (c ^ 4 * r)) ^ 2) •
        (fun n => trace (quadrupoleTT n A * quadrupoleTT n A)) := by
    funext n
    simp only [quadrupoleFlux, Matrix.smul_mul, Matrix.mul_smul, trace_smul,
      smul_eq_mul, Pi.smul_apply]
    ring
  rw [hf, map_smul, smul_eq_mul, quadrupoleTT_mean_sq mean hm A hSymm hTrace]
  field_simp [ne_of_gt hG, ne_of_gt hc, ne_of_gt hr, Real.pi_ne_zero]
  ring

end Coelestis.GeneralRelativity
