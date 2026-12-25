import Coelestis.AdvancedQuantum.LandauPlanarBasis

/-! QA-19 · Tests for the planar Landau basis and Hamiltonian. With `m = e = B = 1` the hypotheses
hold, the planar basis has unit vectors, distinct planar modes are orthogonal, the Hamiltonian is
essentially self-adjoint and acts on `Ψ_{1,0}` with eigenvalue `3ħ/2`; the slope and the wave-packet
integral have the expected closed forms; the planar equation holds at the lowest level. -/

set_option autoImplicit false
open MeasureTheory Set Complex SchwartzMap
open scoped InnerProductSpace
namespace Coelestis.AdvancedQuantum
open QuantumMechanics.OneDimension Constants

/-- A concrete oscillator: unit mass, charge and field. -/
private noncomputable abbrev unitOscillator : HarmonicOscillator :=
  cyclotronOscillator 1 1 1 one_pos one_pos one_pos

-- Non-vacuity: with unit parameters the planar basis exists and its vectors have norm one.
example : ‖landauPlanarBasis 1 1 1 one_pos one_pos one_pos unitOscillator (0, 0)‖ = 1 :=
  (landauPlanarBasis 1 1 1 one_pos one_pos one_pos unitOscillator).orthonormal.1 (0, 0)

-- Distinct planar modes (different Landau levels) are orthogonal in `L²(ℝ_x × ℝ_y)`.
example (c : ℝ) :
    ⟪(planarMode_memLp unitOscillator unitOscillator c 0 0).toLp _,
      (planarMode_memLp unitOscillator unitOscillator c 1 0).toLp _⟫_ℂ = 0 := by
  have h := orthonormal_iff_ite.mp (planarMode_orthonormal unitOscillator unitOscillator c)
    (0, 0) (1, 0)
  simpa using h

-- Known answer: at unit charge and field the guiding-centre slope is `2πħ`.
example : planarSlope 1 1 = 2 * Real.pi * (ℏ : ℝ) := by
  simp [planarSlope]

-- Known answer: with zero weight the wave-packet integral vanishes.
example (c : ℝ) (u : 𝓢(ℝ, ℂ)) (p : ℕ) (x y : ℝ) : kInt c u 0 p x y = 0 := by
  simp [kInt]

-- The Landau Hamiltonian at unit parameters is essentially self-adjoint.
example :
    (landauPlanarHamiltonian 1 1 1 one_pos one_pos one_pos unitOscillator).IsEssentiallySelfAdjoint :=
  (landauPlanarHamiltonian_spectral 1 1 1 one_pos one_pos one_pos unitOscillator).1

-- Known answer: on `Ψ_{1,0}` the Hamiltonian multiplies by `ħω_c (1 + 1/2) = 3ħ/2`.
example :
    landauPlanarHamiltonian 1 1 1 one_pos one_pos one_pos unitOscillator
        ⟨landauPlanarBasis 1 1 1 one_pos one_pos one_pos unitOscillator (1, 0),
          Submodule.subset_span ⟨(1, 0), rfl⟩⟩ =
      ((3 / 2 * (ℏ : ℝ) : ℝ) : ℂ) •
        landauPlanarBasis 1 1 1 one_pos one_pos one_pos unitOscillator (1, 0) := by
  refine (diagonalOperator_apply_basis
    (landauPlanarBasis 1 1 1 one_pos one_pos one_pos unitOscillator)
    (fun i => landauLevel 1 1 1 i.1) (1, 0)).trans ?_
  congr 2
  simp [landauLevel, cyclotronFrequency]
  ring

-- Lowest-level planar equation at unit parameters.
example (x y : ℝ) :
    magneticHamiltonian 0 1 1 1
        (fun x' y' =>
          landauPlanarMode 1 1 1 one_pos one_pos one_pos unitOscillator 0 0 (x', y')) x y =
      landauLevel 1 1 1 0 *
        landauPlanarMode 1 1 1 one_pos one_pos one_pos unitOscillator 0 0 (x, y) :=
  landauPlanarMode_equation 1 1 1 one_pos one_pos one_pos unitOscillator 0 0 x y

end Coelestis.AdvancedQuantum
