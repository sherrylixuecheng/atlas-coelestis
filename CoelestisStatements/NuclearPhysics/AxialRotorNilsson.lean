import Mathlib.Analysis.Matrix.Spectrum

/-!
# Axial nuclear rotor and Nilsson Hamiltonian (NP-17)

The rigid axial rotor has one transverse moment of inertia and a fixed intrinsic
configuration. The truncated band basis supplies the usual dimensionless Casimir and
body-axis angular-momentum eigenvalues. Substituting them into the transverse kinetic
energy gives the rotational band formula. For a `K = 0` intrinsic state even under
the perpendicular half-turn, the rotational half-turn phase must be positive.

For the single-particle model, work in a finite oscillator shell. Supply the matrices
of the axially deformed oscillator, spin-orbit term and shell-centered orbital
angular momentum squared. Their Hermiticity and axial and parity symmetries are
explicit model inputs. Commuting with the diagonal symmetry operators forces matrix
entries between distinct symmetry sectors to vanish. Each Hermitian block has a
unitary diagonalization at every deformation. Inter-shell mixing, the construction
of oscillator matrix elements, Coriolis coupling and decoupling are outside this model.
-/

open Matrix

namespace Coelestis.NuclearPhysics

/-- Absolute energy in the axial band. The term `intrinsicEnergy` is the intrinsic
reference in the Hamiltonian. The `I = K` level still has transverse rotor energy. -/
noncomputable def axialRotorEnergy (intrinsicEnergy hbar inertia spin projection : ℝ) : ℝ :=
  intrinsicEnergy + (hbar ^ 2 / (2 * inertia)) * (spin * (spin + 1) - projection ^ 2)

/-- The rotor energy on a simultaneous Casimir and body-axis eigenstate. The retained
spins in a band are chosen from `I = K, K + 1, ...` with any additional symmetry cuts. -/
theorem axial_rotor_band_energy {V : Type*} [AddCommGroup V] [Module ℝ V]
    (casimir bodyAxis : Module.End ℝ V) (state : V)
    (intrinsicEnergy hbar inertia spin projection : ℝ)
    (hCasimir : casimir state = (spin * (spin + 1)) • state)
    (hAxis : bodyAxis state = projection • state) :
    intrinsicEnergy • state + (hbar ^ 2 / (2 * inertia)) •
        (casimir state - bodyAxis (bodyAxis state)) =
      axialRotorEnergy intrinsicEnergy hbar inertia spin projection • state := by
  sorry

/-- The spacing in a band is independent of the intrinsic reference and projection.
Use `step = 1` for an unrestricted band and `step = 2` for an even-spin band. -/
theorem axial_rotor_band_spacing (intrinsicEnergy hbar inertia spin projection step : ℝ) :
    axialRotorEnergy intrinsicEnergy hbar inertia (spin + step) projection -
      axialRotorEnergy intrinsicEnergy hbar inertia spin projection =
        (hbar ^ 2 / (2 * inertia)) * (step * (2 * spin + step + 1)) := by
  sorry

/-- A nonzero `K = 0` rotational state with perpendicular half-turn phase
`(-1)^I` is invariant exactly for even integer spin. -/
theorem axial_rotor_even_spin_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    (spin : ℕ) {state : V} (hState : state ≠ 0) :
    ((-1 : ℝ) ^ spin) • state = state ↔ Even spin := by
  sorry

section Nilsson

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The projected Nilsson Hamiltonian. `orbitalSquare` is the matrix of
`ℓ² - ⟨ℓ²⟩_N` in the chosen shell. The real signed coefficients absorb the
reference oscillator energy scale. -/
def axialNilssonHamiltonian (oscillator spinOrbit orbitalSquare : Matrix n n ℂ)
    (spinOrbitStrength orbitalStrength : ℝ) : Matrix n n ℂ :=
  oscillator + (spinOrbitStrength : ℂ) • spinOrbit + (orbitalStrength : ℂ) • orbitalSquare

/-- In a basis diagonalizing twice the axial projection and spatial inversion,
distinct projection or parity labels imply a zero Nilsson coupling. The hypotheses
apply to the three projected operator terms separately. -/
theorem nilsson_axial_parity_selection
    (oscillator spinOrbit orbitalSquare : Matrix n n ℂ)
    (spinOrbitStrength orbitalStrength : ℝ) (twoOmega : n → ℤ) (parity : n → Bool)
    (hSymmetry : ∀ labels ∈ [fun i => (twoOmega i : ℂ), fun i => if parity i then 1 else -1],
      Commute oscillator (diagonal labels) ∧ Commute spinOrbit (diagonal labels) ∧
        Commute orbitalSquare (diagonal labels))
    {i j : n} (hDifferent : twoOmega i ≠ twoOmega j ∨ parity i ≠ parity j) :
    axialNilssonHamiltonian oscillator spinOrbit orbitalSquare
      spinOrbitStrength orbitalStrength i j = 0 := by
  sorry

/-- Each fixed axial projection and parity block of the finite-shell Nilsson
Hamiltonian has a real spectrum with a unitary eigenbasis. For a family of oscillator
matrices this applies at each value of the deformation. -/
theorem nilsson_sector_diagonalization
    (oscillator spinOrbit orbitalSquare : Matrix n n ℂ)
    (spinOrbitStrength orbitalStrength : ℝ)
    (hOsc : oscillator.IsHermitian) (hSpin : spinOrbit.IsHermitian)
    (hOrb : orbitalSquare.IsHermitian)
    (twoOmega : n → ℤ) (parity : n → Bool) (omega : ℤ) (sectorParity : Bool) :
    let sector := {i : n // twoOmega i = omega ∧ parity i = sectorParity}
    let H := (axialNilssonHamiltonian oscillator spinOrbit orbitalSquare
      spinOrbitStrength orbitalStrength).submatrix
        (Subtype.val : sector → n) (Subtype.val : sector → n)
    ∃ (U : unitary (Matrix sector sector ℂ)) (energies : sector → ℝ),
      H = Unitary.conjStarAlgAut ℂ _ U (diagonal (fun i => (energies i : ℂ))) := by
  sorry

end Nilsson

end Coelestis.NuclearPhysics
