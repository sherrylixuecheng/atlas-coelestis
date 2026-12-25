import Coelestis.AdvancedQuantum.LandauPlanarCompleteness

/-! QA-19 · Tests for the planar Landau basis. With `m = e = B = 1` the hypotheses hold, the Hilbert
basis exists and its first vector has norm one; two distinct sheared modes are orthogonal; the
shear and the zero-slope modes have the expected closed forms; the fibre equation holds at the
lowest level. -/

set_option autoImplicit false
open MeasureTheory Set Complex
open scoped InnerProductSpace
namespace Coelestis.AdvancedQuantum
open QuantumMechanics.OneDimension

/-- A concrete oscillator: unit mass, charge and field. -/
private noncomputable abbrev landauUnitOscillator : HarmonicOscillator :=
  cyclotronOscillator 1 1 1 one_pos one_pos one_pos

-- Non-vacuity: with unit parameters the Hilbert basis exists and its vectors have norm one.
example : ∃ b : HilbertBasis (ℕ × ℕ) ℂ (Lp ℂ 2 (volume : Measure (ℝ × ℝ))), ‖b (0, 0)‖ = 1 := by
  obtain ⟨b, -⟩ := landau_mixed_hilbertBasis 1 1 1 one_pos one_pos one_pos landauUnitOscillator
  exact ⟨b, b.orthonormal.1 (0, 0)⟩

-- Distinct Landau levels are orthogonal.
example (c : ℝ) :
    ⟪(shearedHermite_memLp landauUnitOscillator landauUnitOscillator c 0 0).toLp _,
      (shearedHermite_memLp landauUnitOscillator landauUnitOscillator c 1 0).toLp _⟫_ℂ = 0 := by
  have h := orthonormal_iff_ite.mp (shearedHermite_orthonormal landauUnitOscillator landauUnitOscillator c)
    (0, 0) (1, 0)
  simpa using h

-- Known answer: the shear moves `(1, 1)` to `(1 + 2, 1)`.
example : landauShear 2 (1, 1) = (3, 1) := by
  change ((1 : ℝ) + 2 * 1, (1 : ℝ)) = (3, 1)
  norm_num

-- Known answer: with zero slope the sheared mode is the plain Hermite product.
example (Q Q' : HarmonicOscillator) (n j : ℕ) (x k : ℝ) :
    shearedHermite Q Q' 0 n j (x, k) = Q.eigenfunction n x * Q'.eigenfunction j k := by
  simp [shearedHermite]

-- Lowest-level fibre equation at unit parameters.
example (k x y : ℝ) :
    magneticHamiltonian 0 1 1 1
        (fun x' y' => exp (I * k * y') *
          landauMixedMode 1 1 1 one_pos one_pos one_pos landauUnitOscillator 0 0 (x', k)) x y =
      landauLevel 1 1 1 0 *
        (exp (I * k * y) * landauMixedMode 1 1 1 one_pos one_pos one_pos landauUnitOscillator 0 0 (x, k)) :=
  landauMixedMode_fibre_equation 1 1 1 one_pos one_pos one_pos landauUnitOscillator 0 0 k x y

end Coelestis.AdvancedQuantum
