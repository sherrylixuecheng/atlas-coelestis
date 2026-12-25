import Coelestis.AdvancedQuantum.LandauSchwartzCore

/-! QA-19 · Tests for the Schwartz-space Landau Hamiltonian and magnetic translations. With
`m = e = B = 1` the hypotheses hold together: the Schwartz-space operator is essentially
self-adjoint, its closure is the closure of the diagonal operator, and `Ψ_{1,0}` lies in its
domain with eigenvalue `3ħ/2`. Known answers: the chirp at zero slope is `1`, the wave packet at
zero slope factorises as `u(x) 𝓕⁻w(y)`, and a Landau-gauge magnetic translation along `y` is a
plain translation. The magnetic-translation algebra itself is tested with QA-46. -/

set_option autoImplicit false
open MeasureTheory Complex SchwartzMap
open scoped FourierTransform
namespace Coelestis.AdvancedQuantum
open QuantumMechanics.OneDimension Constants

/-- A concrete oscillator: unit mass, charge and field. -/
private noncomputable abbrev unitOscillator : HarmonicOscillator :=
  cyclotronOscillator 1 1 1 one_pos one_pos one_pos

-- Non-vacuity: at unit parameters the differential operator on Schwartz space is essentially
-- self-adjoint.
example : (landauSchwartzHamiltonian 1 1 1).IsEssentiallySelfAdjoint :=
  landauSchwartzHamiltonian_isEssentiallySelfAdjoint 1 1 1 one_pos one_pos one_pos

-- Its closure is the closure of the operator diagonal in the planar Landau basis.
example : (landauSchwartzHamiltonian 1 1 1).closure =
    (landauPlanarHamiltonian 1 1 1 one_pos one_pos one_pos unitOscillator).closure :=
  landauSchwartzHamiltonian_closure_eq 1 1 1 one_pos one_pos one_pos unitOscillator

-- Known answer: `Ψ_{1,0}` is a Schwartz-domain eigenvector with eigenvalue `ħω_c(1 + 1/2) = 3ħ/2`.
example : ∃ hDom : landauPlanarBasis 1 1 1 one_pos one_pos one_pos unitOscillator (1, 0) ∈
      (landauSchwartzHamiltonian 1 1 1).domain,
    landauSchwartzHamiltonian 1 1 1 ⟨_, hDom⟩ =
      ((3 / 2 * (ℏ : ℝ) : ℝ) : ℂ) •
        landauPlanarBasis 1 1 1 one_pos one_pos one_pos unitOscillator (1, 0) := by
  obtain ⟨hDom, h⟩ :=
    landauSchwartzHamiltonian_basis 1 1 1 one_pos one_pos one_pos unitOscillator (1, 0)
  refine ⟨hDom, h.trans ?_⟩
  congr 2
  simp [landauLevel, cyclotronFrequency]
  ring

-- Known answer: the chirp at zero slope is identically `1`.
example (p : ℝ × ℝ) : chirp 0 p = 1 := by
  simp [chirp]

-- Known answer: at zero slope the wave packet factorises as `u(x) · 𝓕⁻w(y)`.
example (u w : 𝓢(ℝ, ℂ)) (x y : ℝ) :
    wavePacketSchwartz 0 u w (x, y) = u x * 𝓕⁻ (w : ℝ → ℂ) y := by
  rw [wavePacketSchwartz_apply, kInt, Real.fourierInv_eq', ← integral_const_mul]
  congr 1
  funext k
  simp only [zero_mul, sub_zero, pow_zero, mul_one, Real.inner_apply, smul_eq_mul]
  push_cast
  ring_nf

-- Known answer: in the Landau gauge a QA-46 magnetic translation along `y` is a plain translation.
example (e B b : ℝ) (ψ : ℝ → ℝ → ℂ) (x y : ℝ) :
    magneticTranslation 0 e B 0 b ψ x y = ψ x (y - b) := by
  simp [magneticTranslation, magneticPhase]

-- Every magnetic translate of the lowest planar mode solves the equation at the lowest level.
example (a b x y : ℝ) :
    magneticHamiltonian 0 1 1 1 (magneticTranslation 0 1 1 a b
        (fun x' y' => landauPlanarMode 1 1 1 one_pos one_pos one_pos unitOscillator 0 0 (x', y')))
        x y =
      landauLevel 1 1 1 0 * magneticTranslation 0 1 1 a b
        (fun x' y' => landauPlanarMode 1 1 1 one_pos one_pos one_pos unitOscillator 0 0 (x', y'))
        x y :=
  magneticTranslation_landauPlanarMode 1 1 1 one_pos one_pos one_pos unitOscillator 0 0 a b x y

end Coelestis.AdvancedQuantum
