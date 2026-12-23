import Coelestis.Electromagnetism.JonesStokes

/-!
# Tests for EL-24 · Jones and Stokes polarization calculus and Malus's law

1. **The hypotheses can hold together** (the statements are not vacuous): unpolarized light
   `J = (1/2)·1` is positive semidefinite (hence Hermitian), and so is the pure state `E E†` for
   `E = (1, 0)`; the unpolarized `J` satisfies the Stokes inequality strictly, so by
   `stokes_sq_eq_iff` it is *not* of the form `E E†` (the equality case is not automatic).
2. **Known answers**:
   - horizontally polarized light `E = (1, 0)` has Stokes vector `(1, 1, 0, 0)`;
   - circularly polarized light `E = (1, i)` has Stokes vector `(2, 0, 0, 2)`;
   - Malus's law: unit-intensity light polarized along `x` behind a polarizer at 60° has intensity
     `cos² 60° = 1/4`, and behind a crossed polarizer (90°) intensity 0.
-/

namespace Coelestis.Electromagnetism.Test

open Coelestis.Electromagnetism Matrix Complex
open scoped ComplexOrder

/-- Test 1a: unpolarized light of unit intensity is a physical coherency matrix. -/
private theorem unpolarized_posSemidef :
    (((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosSemidef :=
  PosSemidef.one.smul (Complex.zero_le_real.mpr (by norm_num))

/-- Test 1b: a pure state is a physical coherency matrix. -/
example : (jonesCoherency ![1, 0]).PosSemidef := posSemidef_vecMulVec_self_star _

/-- Test 1c: unpolarized light is not completely polarized (strict Stokes inequality). -/
example : ¬ ∃ E : Fin 2 → ℂ,
    ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) = jonesCoherency E := by
  rw [← stokes_sq_eq_iff unpolarized_posSemidef]
  norm_num [stokesS0, stokesS1, stokesS2, stokesS3]

/-- Test 2a: horizontal polarization has Stokes vector `(1, 1, 0, 0)`. -/
example : stokesS0 (jonesCoherency ![1, 0]) = 1 ∧ stokesS1 (jonesCoherency ![1, 0]) = 1 ∧
    stokesS2 (jonesCoherency ![1, 0]) = 0 ∧ stokesS3 (jonesCoherency ![1, 0]) = 0 := by
  simp [stokesS0, stokesS1, stokesS2, stokesS3, jonesCoherency, vecMulVec_apply]

/-- Test 2b: circular polarization `(1, i)` has Stokes vector `(2, 0, 0, 2)`. -/
example : stokesS0 (jonesCoherency ![1, Complex.I]) = 2 ∧
    stokesS1 (jonesCoherency ![1, Complex.I]) = 0 ∧
    stokesS2 (jonesCoherency ![1, Complex.I]) = 0 ∧
    stokesS3 (jonesCoherency ![1, Complex.I]) = 2 := by
  norm_num [stokesS0, stokesS1, stokesS2, stokesS3, jonesCoherency, vecMulVec_apply]

/-- Test 2c: Malus's law at 60°: transmitted intensity `1/4`. -/
example : stokesS0 (jonesCoherency (linearPolarizer (Real.pi / 3) *ᵥ linearJones 1 0)) = 1 / 4 := by
  rw [malus_law, stokesS0_jonesCoherency]
  norm_num [linearJones, Real.cos_pi_div_three]

/-- Test 2d: crossed polarizers transmit nothing. -/
example : stokesS0 (jonesCoherency (linearPolarizer (Real.pi / 2) *ᵥ linearJones 1 0)) = 0 := by
  rw [malus_law]
  simp

end Coelestis.Electromagnetism.Test
