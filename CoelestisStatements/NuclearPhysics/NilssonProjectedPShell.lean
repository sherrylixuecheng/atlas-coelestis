import CoelestisStatements.NuclearPhysics.AxialRotorNilsson
import QM.AngularMomentum.Orbital
import Physlib.Relativity.PauliMatrices.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# NP-17 · The projected Nilsson Hamiltonian in the spherical N = 1 shell

Use dimensionless spherical oscillator units. In the polynomial Fock representation the creation
operator multiplies by `X i`, and the annihilation operator is `∂ᵢ`. The three monomials of total
occupation one are the orthonormal Cartesian p states (their factorial norms are one). Selecting
those coefficients compresses the operators to that shell. The native polynomial angular
momentum and Pauli spin matrices give the actual spin–orbit operator on the six product states.
The projected axial quadrupole `2 z² − x² − y²` has diagonal `(-1,-1,2)`; the orbital square is
`2 I`, so the centered orbital term vanishes for every coupling strength.

The signed deformation and spin–orbit couplings are arbitrary real parameters. Circular p
orbitals and spin labels give the axial blocks and the full characteristic polynomial. Setting
the deformation to zero recovers the four `j = 3/2` and two `j = 1/2` levels in the spherical limit,
with coincidence when the spin–orbit strength vanishes. This is the compression to the spherical
p shell, without oscillator shells of higher occupation or a change to anisotropic eigenfunctions.

Catalogue id: NP-17. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.NuclearPhysics

open Complex Matrix MvPolynomial
open scoped BigOperators Kronecker

/-- Compress a polynomial operator between the three occupation-one monomials. -/
noncomputable def nilssonPCompression (F : QM.AngularMomentum.Poly3 → QM.AngularMomentum.Poly3) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  fun i j => (F (MvPolynomial.X j)).coeff (Finsupp.single i 1)

/-- The coordinate in oscillator length units is `(a + a†)/√2`; its square is represented
here without first introducing a square-root denominator. -/
noncomputable def nilssonBargmannCoordinateSquared (a : Fin 3) (p : QM.AngularMomentum.Poly3) :
    QM.AngularMomentum.Poly3 :=
  let q := MvPolynomial.X a * p + MvPolynomial.pderiv a p
  (1 / 2 : ℂ) • (MvPolynomial.X a * q + MvPolynomial.pderiv a q)

/-- The dimensionless quadrupole on the full polynomial oscillator domain. -/
noncomputable def nilssonBargmannQuadrupole (p : QM.AngularMomentum.Poly3) :
    QM.AngularMomentum.Poly3 :=
  (2 : ℂ) • nilssonBargmannCoordinateSquared 2 p - nilssonBargmannCoordinateSquared 0 p -
    nilssonBargmannCoordinateSquared 1 p

/-- Compress `N + 3/2` and the axial quadrupole together. -/
noncomputable def nilssonPDeformedOscillator (deformation : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  nilssonPCompression fun p => (∑ a : Fin 3, MvPolynomial.X a * MvPolynomial.pderiv a p) +
    (3 / 2 : ℂ) • p + (deformation : ℂ) • nilssonBargmannQuadrupole p

/-- The three compressed orbital angular momenta obtained from the native polynomial action. -/
noncomputable def nilssonPOrbital (a : Fin 3) : Matrix (Fin 3) (Fin 3) ℂ :=
  nilssonPCompression fun p => (![QM.AngularMomentum.Lx, QM.AngularMomentum.Ly,
    QM.AngularMomentum.Lz] a) p

/-- The spin operator is one half the corresponding Pauli matrix. -/
noncomputable def nilssonPSpin (a : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • PauliMatrix.pauliMatrix (Sum.inr a)

/-- Six Cartesian occupation-one states for a single spin-1/2 nucleon. -/
abbrev NilssonPCartesianIndex := Fin 3 × Fin 2

/-- Projected product-basis Hamiltonian, including `L² − N(N+3)/2` at `N=1`. -/
noncomputable def nilssonPProjected (deformation spinStrength orbitalStrength : ℝ) :
    Matrix NilssonPCartesianIndex NilssonPCartesianIndex ℂ :=
  axialNilssonHamiltonian ((nilssonPDeformedOscillator deformation) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))
    (∑ a : Fin 3, nilssonPOrbital a ⊗ₖ nilssonPSpin a)
    (((∑ a : Fin 3, nilssonPOrbital a * nilssonPOrbital a) - (2 : ℂ) • 1) ⊗ₖ
      (1 : Matrix (Fin 2) (Fin 2) ℂ)) spinStrength orbitalStrength

/-- Twice the axial projection operator in the original Cartesian basis. -/
noncomputable def nilssonPAxialProjection : Matrix NilssonPCartesianIndex NilssonPCartesianIndex ℂ :=
  (2 : ℂ) • (nilssonPOrbital 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) +
    (1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ nilssonPSpin 2)

/-- Index the two extreme projections, then the two ordered states at each of the two inner
projections. Within each inner block the circular in-plane state precedes the axial orbital. -/
abbrev NilssonPAxialIndex := Fin 2 ⊕ (Fin 2 ⊕ Fin 2)

/-- Circular orbitals are numbered `p₊, p₋, p_z`; spin is numbered up, down. -/
def nilssonPAxialColumn : NilssonPAxialIndex → Fin 3 × Fin 2
  | Sum.inl j => if j = 0 then (0, 0) else (1, 1)
  | Sum.inr (Sum.inl j) => if j = 0 then (0, 1) else (2, 0)
  | Sum.inr (Sum.inr j) => if j = 0 then (1, 0) else (2, 1)

/-- The common normalization of `p₊` and `p₋`. -/
noncomputable def nilssonPCircularNorm : ℝ := (Real.sqrt 2)⁻¹

/-- The columns of the Cartesian-to-axial change of basis. -/
noncomputable def nilssonPAxialBasis : Matrix NilssonPCartesianIndex NilssonPAxialIndex ℂ :=
  fun i j =>
    let u : ℂ := (nilssonPCircularNorm : ℂ)
    let circular : Matrix (Fin 3) (Fin 3) ℂ := !![-u, u, 0; -Complex.I * u, -Complex.I * u, 0; 0, 0, 1]
    circular i.1 (nilssonPAxialColumn j).1 * (if i.2 = (nilssonPAxialColumn j).2 then 1 else 0)

/-- The pair of extreme axial states has a common energy. -/
noncomputable def nilssonPExtremeEnergy (deformation spinStrength : ℝ) : ℝ := 5 / 2 - deformation + spinStrength / 2

/-- A single `|Ω| = 1/2` block in the circular basis. -/
noncomputable def nilssonPInnerBlock (deformation spinStrength : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((5 / 2 - deformation - spinStrength / 2 : ℝ) : ℂ),
    ((spinStrength * nilssonPCircularNorm : ℝ) : ℂ);
    ((spinStrength * nilssonPCircularNorm : ℝ) : ℂ), ((5 / 2 + 2 * deformation : ℝ) : ℂ)]

/-- Selecting the occupation-one coefficients gives the quadrupole and oscillator projections. -/
theorem nilsson_pQuadrupole_projection (deformation : ℝ) :
    nilssonPCompression nilssonBargmannQuadrupole = diagonal ![(-1 : ℂ), -1, 2] ∧
    nilssonPDeformedOscillator deformation = diagonal (fun i : Fin 3 =>
      ((5 / 2 + deformation * (![-1, -1, 2] : Fin 3 → ℝ) i : ℝ) : ℂ)) := by
  sorry

/-- The three polynomial orbital generators within the p shell have Casimir `ℓ(ℓ+1)=2`. -/
theorem nilsson_pOrbital_projection :
    nilssonPOrbital 0 = !![0, 0, 0; 0, 0, -Complex.I; 0, Complex.I, 0] ∧
    nilssonPOrbital 1 = !![0, 0, Complex.I; 0, 0, 0; -Complex.I, 0, 0] ∧
    nilssonPOrbital 2 = !![0, -Complex.I, 0; Complex.I, 0, 0; 0, 0, 0] ∧
    (∑ a : Fin 3, nilssonPOrbital a * nilssonPOrbital a) =
      (2 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  sorry

/-- The exact six-state change of basis is unitary in both directions. It identifies the
extreme axial pair and the two identical two-state blocks, with the stated projections. -/
theorem nilsson_pAxial_blocks (deformation spinStrength orbitalStrength : ℝ) :
    let U := nilssonPAxialBasis
    let D := diagonal (fun _ : Fin 2 => (nilssonPExtremeEnergy deformation spinStrength : ℂ))
    let B := nilssonPInnerBlock deformation spinStrength
    Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
    Uᴴ * nilssonPProjected deformation spinStrength orbitalStrength * U =
      fromBlocks D 0 0 (fromBlocks B 0 0 B) ∧
    Uᴴ * nilssonPAxialProjection * U = diagonal (fun j : NilssonPAxialIndex =>
      match j with
      | Sum.inl i => if i = 0 then 3 else -3
      | Sum.inr (Sum.inl _) => 1
      | Sum.inr (Sum.inr _) => -1) := by
  sorry

/-- The exact characteristic polynomial in the projected p shell, with the two inner-block roots
written using their mean and discriminant. It retains multiplicities even at coincident levels. -/
theorem nilsson_pAxial_charpoly (deformation spinStrength orbitalStrength : ℝ) :
    let a := 5 / 2 - deformation - spinStrength / 2
    let b := 5 / 2 + 2 * deformation
    let t := spinStrength * nilssonPCircularNorm
    let mid := (a + b) / 2
    let gap := Real.sqrt (((a - b) / 2) ^ 2 + t ^ 2)
    (nilssonPProjected deformation spinStrength orbitalStrength).charpoly =
      (Polynomial.X - Polynomial.C (nilssonPExtremeEnergy deformation spinStrength : ℂ)) ^ 2 *
      (Polynomial.X - Polynomial.C ((mid + gap : ℝ) : ℂ)) ^ 2 *
      (Polynomial.X - Polynomial.C ((mid - gap : ℝ) : ℂ)) ^ 2 := by
  sorry

/-- At zero deformation the spherical `j = 3/2` and `j = 1/2` energies occur four and two times,
respectively, with the contributions of coincident factors added when the coupling is zero. -/
theorem nilsson_pSpherical_charpoly (spinStrength orbitalStrength : ℝ) :
    (nilssonPProjected 0 spinStrength orbitalStrength).charpoly =
      (Polynomial.X - Polynomial.C ((5 / 2 + spinStrength / 2 : ℝ) : ℂ)) ^ 4 *
      (Polynomial.X - Polynomial.C ((5 / 2 - spinStrength : ℝ) : ℂ)) ^ 2 := by
  sorry

end Coelestis.NuclearPhysics
