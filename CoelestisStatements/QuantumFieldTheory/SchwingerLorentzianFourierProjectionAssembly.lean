import CoelestisStatements.QuantumFieldTheory.SchwingerLorentzianBoundaryAssembly
import CoelestisStatements.QuantumFieldTheory.SchwingerDiracFourScattering
import Mathlib.Analysis.Fourier.AddCircleMulti

/-!
# Fourier projection of the temporal-gauge Dirac differential operator

Use dimensionless torus coordinates with side lengths `ell i`.
The temporal gauge has zero scalar potential, and the third kinetic
momentum is shifted by `b * t`. The differential expression is
multiplied by the constant inverse coefficient of the time derivative.

A finite Fourier polynomial is an actual periodic spacetime field.
Differentiating its pullback to the coordinate cover gives the chiral
four-spinor Hamiltonian at each retained frequency. The finite
spectral projection uses the orthonormal torus characters.

Catalogue parent QF-25. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Complex Filter Matrix MeasureTheory
open scoped BigOperators ComplexConjugate Topology

namespace Coelestis.QuantumFieldTheory

open Fermion Fermion.Dirac

abbrev SchwingerTorusFrequency := Fin 3 → ℤ

/-- Physical momentum in a rectangular periodic box, with normalized
Haar measure on the dimensionless torus. -/
noncomputable def schwingerTorusMomentum (ell : Fin 3 → ℝ)
    (n : SchwingerTorusFrequency) (i : Fin 3) : ℝ :=
  2 * Real.pi * (n i : ℝ) / ell i

/-- Each velocity matrix is the chiral representation of
`γ⁰ γⁱ`. -/
noncomputable def schwingerDiracVelocityMatrix (i : Fin 3) : Matrix (Fin 4) (Fin 4) ℂ :=
  LinearMap.toMatrix chiralBasis chiralBasis (gamma (Sum.inl 0) * gamma (Sum.inr i))

/-- The temporal-gauge spacetime differential expression evaluated on
the coordinate cover of the torus. It takes the time derivative,
the three spatial derivatives, and the mass and gauge multipliers
of the underlying field. -/
noncomputable def schwingerDiracTorusResidual (ell : Fin 3 → ℝ) (b m : ℝ)
    (ψ : ℝ → (Fin 3 → ℝ) → Fin 4 → ℂ)
    (t : ℝ) (x : Fin 3 → ℝ) : Fin 4 → ℂ :=
  (fun j => deriv (fun s => ψ s x j) t) +
    I • ((schwingerDiracFourHamiltonian m 0 0 (b * t) *ᵥ ψ t x) +
      ∑ i : Fin 3, schwingerDiracVelocityMatrix i *ᵥ
        ((-I / (ell i : ℂ)) • (fun j => deriv (fun y => ψ t (Function.update x i y) j) (x i))))

/-- Actual Fourier synthesis on the spatial torus. Time is continuous
and the summation is over the retained spatial frequencies. -/
noncomputable def schwingerDiracTorusSynthesis (S : Finset SchwingerTorusFrequency)
    (a : SchwingerTorusFrequency → ℝ → Fin 4 → ℂ)
    (t : ℝ) (x : UnitAddTorus (Fin 3)) : Fin 4 → ℂ :=
  ∑ n ∈ S, UnitAddTorus.mFourier n x • a n t

/-- The coefficients used in the switched assembly are precisely the
momenta of a box of transverse side `2π(n+1)` and longitudinal
side `L`. -/
theorem schwinger_switched_mesh_torus_momenta (L : ℝ) (n : ℕ) (j : ℤ × ℤ) (k : ℤ) :
    let ell : Fin 3 → ℝ := ![2 * Real.pi * ((n : ℝ) + 1), 2 * Real.pi * ((n : ℝ) + 1), L]
    let ν : SchwingerTorusFrequency := ![j.1, j.2, k]
    (schwingerTorusMomentum ell ν 0, schwingerTorusMomentum ell ν 1) =
      schwingerTransverseCellPoint n j ∧
    schwingerTorusMomentum ell ν 2 = (2 * Real.pi / L) * (k : ℝ) := by
  sorry

private noncomputable def schwingerTorusWaveSlope (n : SchwingerTorusFrequency) (i : Fin 3) : ℂ :=
  2 * (Real.pi : ℂ) * I * (n i : ℂ)

/-- Differentiating a torus character along the lifted coordinate
gives its integer momentum multiplier. -/
theorem schwinger_torus_character_derivative (n : SchwingerTorusFrequency)
    (x : Fin 3 → ℝ) (j : Fin 3) :
    HasDerivAt (fun y : ℝ => UnitAddTorus.mFourier n
      (fun i => (Function.update x j y i : UnitAddCircle)))
      ((2 * (Real.pi : ℂ) * I * (n j : ℂ)) * UnitAddTorus.mFourier n
        (fun i => (x i : UnitAddCircle))) (x j) := by
  sorry

/-- On a finite Fourier polynomial the actual spacetime differential
expression preserves the spatial cutoff and acts on each coefficient
by the concrete chiral Dirac Hamiltonian. -/
theorem schwinger_dirac_torus_residual_fourier
    (ell : Fin 3 → ℝ) (hEll : ∀ i, 0 < ell i) (b m : ℝ)
    (S : Finset SchwingerTorusFrequency) (a : SchwingerTorusFrequency → ℝ → Fin 4 → ℂ)
    (ha : ∀ n ∈ S, ∀ t j, DifferentiableAt ℝ (fun s => a n s j) t)
    (t : ℝ) (x : Fin 3 → ℝ) :
    schwingerDiracTorusResidual ell b m
      (fun s y => schwingerDiracTorusSynthesis S a s (fun i => (y i : UnitAddCircle))) t x =
    schwingerDiracTorusSynthesis S (fun n s =>
      (fun j => deriv (fun q => a n q j) s) + I •
        (schwingerDiracFourHamiltonian m (schwingerTorusMomentum ell n 0)
          (schwingerTorusMomentum ell n 1) (schwingerTorusMomentum ell n 2 + b * s) *ᵥ a n s))
      t (fun i => (x i : UnitAddCircle)) := by
  sorry

/-- Fourier projection of a finite periodic spacetime polynomial
recovers the retained amplitudes and vanishes off the cutoff. -/
theorem schwinger_dirac_torus_synthesis_coefficient
    (S : Finset SchwingerTorusFrequency) (a : SchwingerTorusFrequency → ℝ → Fin 4 → ℂ)
    (t : ℝ) (j : Fin 4) (n : SchwingerTorusFrequency) :
    UnitAddTorus.mFourierCoeff (fun x => schwingerDiracTorusSynthesis S a t x j) n =
      if n ∈ S then a n t j else 0 := by
  sorry

/-- Consecutive coordinates of the orthonormal spin basis contain
the two equivalent Dirac channels. -/
def schwingerDiracJoinSpin (x y : Fin 2 → ℂ) : Fin 4 → ℂ :=
  ![x 0, x 1, y 0, y 1]

/-- The chiral differential equation with a source is intertwined
by the same constant spin unitary as the Hamiltonian. -/
theorem schwinger_dirac_four_forced_spin_synthesis
    (b k m px py : ℝ) (U : Matrix (Fin 4) (Fin 4) ℂ)
    (hRight : U * Uᴴ = 1)
    (hConj : ∀ p : ℝ, Uᴴ * schwingerDiracFourHamiltonian m px py p * U =
      schwingerDiracSpinDirectSum p (Real.sqrt (m ^ 2 + px ^ 2 + py ^ 2)))
    (f g F G : C(ℝ, ℂ)) (x y X Y : ℝ → ℂ)
    (hx : IsSchwingerForcedDiracMode b k (Real.sqrt (m ^ 2 + px ^ 2 + py ^ 2)) f g x y)
    (hX : IsSchwingerForcedDiracMode b k (Real.sqrt (m ^ 2 + px ^ 2 + py ^ 2)) F G X Y)
    (t : ℝ) (j : Fin 4) :
    let ψ := fun s => U *ᵥ schwingerDiracJoinSpin ![x s, y s] ![X s, Y s]
    let source := U *ᵥ schwingerDiracJoinSpin ![f t, g t] ![F t, G t]
    HasDerivAt (fun s => ψ s j)
      (-I * (schwingerDiracFourHamiltonian m px py (k + b * t) *ᵥ ψ t) j + source j) t := by
  sorry

/-- The physical boundary rows of the four-spinor are the two
incoming positive and outgoing negative spectral coordinates,
evaluated after the unitary spin-frame transform. This result lifts
the actual mixed Green differential inverse into the chiral frame. -/
theorem schwinger_dirac_four_mixed_green
    (b k m px py T : ℝ) (hT : 0 ≤ T) (hb : 0 ≤ b)
    (hM : 0 < Real.sqrt (m ^ 2 + px ^ 2 + py ^ 2))
    (u v : ℝ → ℂ)
    (hMode : IsSchwingerDiracMode b k (Real.sqrt (m ^ 2 + px ^ 2 + py ^ 2)) u v)
    (hNorm : ∀ t, Complex.normSq (u t) + Complex.normSq (v t) = 1)
    (hPrep : schwingerPositiveEnergyWeight k (Real.sqrt (m ^ 2 + px ^ 2 + py ^ 2))
      (u 0) (v 0) = 0)
    (U : Matrix (Fin 4) (Fin 4) ℂ) (hRight : U * Uᴴ = 1) (hLeft : Uᴴ * U = 1)
    (hConj : ∀ p : ℝ, Uᴴ * schwingerDiracFourHamiltonian m px py p * U =
      schwingerDiracSpinDirectSum p (Real.sqrt (m ^ 2 + px ^ 2 + py ^ 2)))
    (f g F G : C(ℝ, ℂ)) :
    let M := Real.sqrt (m ^ 2 + px ^ 2 + py ^ 2)
    let p := k + b * T
    let x := schwingerDiracCauchyGreen u v
      (schwingerDiracBoundaryPullback p M T u v ((f, g), (0, 0)))
    let X := schwingerDiracCauchyGreen u v
      (schwingerDiracBoundaryPullback p M T u v ((F, G), (0, 0)))
    let ψ (t : ℝ) := U *ᵥ schwingerDiracJoinSpin ![(x t).1, (x t).2] ![(X t).1, (X t).2]
    (∀ t j, HasDerivAt (fun s => ψ s j)
      (-I * (schwingerDiracFourHamiltonian m px py (k + b * t) *ᵥ ψ t) j +
        (U *ᵥ schwingerDiracJoinSpin ![f t, g t] ![F t, G t]) j) t) ∧
    let w (t : ℝ) := Uᴴ *ᵥ ψ t
    (schwingerDiracFrameCoordinates (u 0) (v 0) (w 0 0) (w 0 1)).2 = 0 ∧
    (schwingerDiracFrameCoordinates (u 0) (v 0) (w 0 2) (w 0 3)).2 = 0 ∧
    schwingerNegativeBandAmplitude p M (w T 0) (w T 1) = 0 ∧
    schwingerNegativeBandAmplitude p M (w T 2) (w T 3) = 0 := by
  sorry

/-- Select one pair of coordinates after rotating back to the
two-channel spin frame. -/
def schwingerDiracPickSpin (s : Fin 2) (v : Fin 4 → ℂ) : Fin 2 → ℂ :=
  if s = 0 then ![v 0, v 1] else ![v 2, v 3]

/-- Inject one of the two spin channels into the four-spin frame. -/
def schwingerDiracInjectSpin (s : Fin 2) (v : Fin 2 → ℂ) : Fin 4 → ℂ :=
  if s = 0 then schwingerDiracJoinSpin v 0 else schwingerDiracJoinSpin 0 v

/-- A Fourier character times the actual Cauchy response to one
negative-band spin input. The incoming amplitude is chosen as a
normalized prepared Dirac mode in that channel. -/
noncomputable def schwingerDiracProjectedCauchyResponse (n : SchwingerTorusFrequency)
    (c : Fin 2) (U : Matrix (Fin 4) (Fin 4) ℂ) (u v : ℝ → ℂ)
    (t : ℝ) (x : UnitAddTorus (Fin 3)) : Fin 4 → ℂ :=
  UnitAddTorus.mFourier n x • (U *ᵥ schwingerDiracInjectSpin c ![u t, v t])

/-- Each column used in the projected boundary determinant solves
the homogeneous spacetime Dirac equation on the torus. -/
theorem schwinger_dirac_projected_cauchy_response_solves
    (ell : Fin 3 → ℝ) (hEll : ∀ i, 0 < ell i) (b m : ℝ)
    (n : SchwingerTorusFrequency) (c : Fin 2)
    (U : Matrix (Fin 4) (Fin 4) ℂ) (hRight : U * Uᴴ = 1)
    (hConj : ∀ p : ℝ,
      Uᴴ * schwingerDiracFourHamiltonian m (schwingerTorusMomentum ell n 0)
        (schwingerTorusMomentum ell n 1) p * U =
        schwingerDiracSpinDirectSum p
          (Real.sqrt (m ^ 2 + schwingerTorusMomentum ell n 0 ^ 2 +
            schwingerTorusMomentum ell n 1 ^ 2)))
    (u v : ℝ → ℂ)
    (hMode : IsSchwingerDiracMode b (schwingerTorusMomentum ell n 2)
      (Real.sqrt (m ^ 2 + schwingerTorusMomentum ell n 0 ^ 2 +
        schwingerTorusMomentum ell n 1 ^ 2)) u v)
    (t : ℝ) (x : Fin 3 → ℝ) :
    schwingerDiracTorusResidual ell b m
      (fun s y => schwingerDiracProjectedCauchyResponse n c U u v s
        (fun i => (y i : UnitAddCircle))) t x = 0 := by
  sorry

/-- The negative outgoing boundary row is evaluated on the physical
Fourier projection of the Cauchy responses, in the chiral frame.
Its determinant is the finite-rank boundary determinant of the
projected mixed problem. -/
noncomputable def schwingerDiracProjectedBoundaryMatrix
    (S : Finset SchwingerTorusFrequency) (T : ℝ)
    (p M : ↥(S : Set SchwingerTorusFrequency) → ℝ)
    (U : ↥(S : Set SchwingerTorusFrequency) → Matrix (Fin 4) (Fin 4) ℂ)
    (u v : ↥(S : Set SchwingerTorusFrequency) → ℝ → ℂ) :
    Matrix (↥(S : Set SchwingerTorusFrequency) × Fin 2)
      (↥(S : Set SchwingerTorusFrequency) × Fin 2) ℂ :=
  fun i j =>
    let ψ := schwingerDiracProjectedCauchyResponse j.1.val j.2 (U j.1) (u j.1) (v j.1)
    let a (s : Fin 4) := UnitAddTorus.mFourierCoeff (fun x => ψ T x s) i.1.val
    let x := schwingerDiracPickSpin i.2 ((U i.1)ᴴ *ᵥ a)
    schwingerNegativeBandAmplitude (p i.1) (M i.1) (x 0) (x 1)

/-- Fourier orthogonality and the unitary spin frame diagonalize the
negative outgoing row map of the projected Cauchy evolution. -/
theorem schwinger_dirac_projected_boundary_matrix_diagonal
    (S : Finset SchwingerTorusFrequency) (T : ℝ)
    (p M : ↥(S : Set SchwingerTorusFrequency) → ℝ)
    (U : ↥(S : Set SchwingerTorusFrequency) → Matrix (Fin 4) (Fin 4) ℂ)
    (hU : ∀ i, (U i)ᴴ * U i = 1)
    (u v : ↥(S : Set SchwingerTorusFrequency) → ℝ → ℂ) :
    schwingerDiracProjectedBoundaryMatrix S T p M U u v =
      Matrix.diagonal (fun i : ↥(S : Set SchwingerTorusFrequency) × Fin 2 =>
        schwingerNegativeBandAmplitude (p i.1) (M i.1) (u i.1 T) (v i.1 T)) := by
  sorry

/-- Vacuum-relative determinant of the finite projected boundary map.
The reference is invertible when all its one-channel coefficients
are nonzero. The entire mode product is derived from the matrix
determinant after Fourier projection. -/
theorem schwinger_dirac_projected_boundary_relative_factorization
    (S : Finset SchwingerTorusFrequency) (T : ℝ)
    (p pVac M : ↥(S : Set SchwingerTorusFrequency) → ℝ)
    (U : ↥(S : Set SchwingerTorusFrequency) → Matrix (Fin 4) (Fin 4) ℂ)
    (hU : ∀ i, (U i)ᴴ * U i = 1)
    (u v uVac vVac : ↥(S : Set SchwingerTorusFrequency) → ℝ → ℂ)
    (hVac : ∀ i, schwingerNegativeBandAmplitude (pVac i) (M i) (uVac i T) (vVac i T) ≠ 0) :
    (schwingerDiracProjectedBoundaryMatrix S T pVac M U uVac vVac).det ≠ 0 ∧
    (schwingerDiracProjectedBoundaryMatrix S T p M U u v).det /
      (schwingerDiracProjectedBoundaryMatrix S T pVac M U uVac vVac).det =
        ∏ i : ↥(S : Set SchwingerTorusFrequency) × Fin 2,
          schwingerDiracBoundaryRatioDet (p i.1) (pVac i.1) (M i.1) T
            (u i.1) (v i.1) (uVac i.1) (vVac i.1) := by
  sorry

/-- For a rectangular Fourier projection, choose the actual two-spin
blocks of the chiral Dirac operator. The normalized determinant of
the projected boundary problem then factors into the per-channel
bulk regularized determinants with the vacuum boundary correction.
Each time operator is a genuine Hilbert–Schmidt Green perturbation. -/
theorem schwinger_dirac_projected_bulk_factorization
    (ell : Fin 3 → ℝ) (b m T : ℝ) (hb : 0 < b) (hm : 0 < m) (hT : 0 < T)
    (S : Finset SchwingerTorusFrequency) :
    let K := schwingerTorusMomentum ell
    let p := fun i : ↥(S : Set SchwingerTorusFrequency) => K i.val 2
    let pOut := fun i : ↥(S : Set SchwingerTorusFrequency) => p i + b * T
    let M := fun i : ↥(S : Set SchwingerTorusFrequency) =>
      Real.sqrt (m ^ 2 + K i.val 0 ^ 2 + K i.val 1 ^ 2)
    ∃ (U : ↥(S : Set SchwingerTorusFrequency) → Matrix (Fin 4) (Fin 4) ℂ)
      (u v : ↥(S : Set SchwingerTorusFrequency) → ℝ → ℝ → ℂ)
      (N : ↥(S : Set SchwingerTorusFrequency) → ℕ)
      (A : ↥(S : Set SchwingerTorusFrequency) → ℕ → SchwingerDiracTimeOperator T)
      (hSquare : ∀ i j, (A i j * A i j).IsTraceClass),
      (∀ i, (U i)ᴴ * U i = 1 ∧ U i * (U i)ᴴ = 1 ∧ ∀ q : ℝ,
        (U i)ᴴ * schwingerDiracFourHamiltonian m (K i.val 0) (K i.val 1) q * U i =
          schwingerDiracSpinDirectSum q (M i)) ∧
      (∀ i z, IsSchwingerDiracMode z (p i) (M i) (u i z) (v i z) ∧
        (∀ t, Complex.normSq (u i z t) + Complex.normSq (v i z t) = 1) ∧
        u i z 0 = u i 0 0 ∧ v i z 0 = v i 0 0 ∧
        schwingerPositiveEnergyWeight (p i) (M i) (u i z 0) (v i z 0) = 0) ∧
      (∀ i, let w := fun j : ℕ => (j : ℝ) * b / (N i)
        0 < N i ∧ ∀ j < N i, (A i j).IsHilbertSchmidt ∧
          IsSchwingerFixedRowBulkBase (pOut i) (M i) T (u i (w j)) (v i (w j)) (A i j) ∧
          0 < w (j + 1) - w j ∧ w (j + 1) - w j < 1 / (1 + ‖A i j‖)) ∧
      let Out := schwingerDiracProjectedBoundaryMatrix S T pOut M U (fun i => u i b) (fun i => v i b)
      let Vac := schwingerDiracProjectedBoundaryMatrix S T p M U (fun i => u i 0) (fun i => v i 0)
      Vac.det ≠ 0 ∧ Out.det / Vac.det =
        ∏ i : ↥(S : Set SchwingerTorusFrequency) × Fin 2,
          let w := fun j : ℕ => (j : ℝ) * b / (N i.1)
          schwingerFixedRowBulkProduct (pOut i.1) (M i.1) T
            (u i.1) (v i.1) (N i.1) w (A i.1) (hSquare i.1) *
          schwingerDiracBoundaryRatioDet (pOut i.1) (p i.1) (M i.1) T
            (u i.1 0) (v i.1 0) (u i.1 0) (v i.1 0) := by
  sorry

/-- Explicit coordinate equivalence between switched mesh indices
and the characters of the three-dimensional torus. -/
def schwingerDiracMeshFrequency : ((ℤ × ℤ) × ℤ) ≃ SchwingerTorusFrequency where
  toFun i := ![i.1.1, i.1.2, i.2]
  invFun ν := ((ν 0, ν 1), ν 2)
  left_inv i := by rcases i with ⟨⟨a, b⟩, c⟩; rfl
  right_inv ν := by funext i; fin_cases i <;> rfl

/-- The vacuum-relative determinant of the physical mesh realized
as a projection of the periodic spacetime Dirac operator. -/
noncomputable def schwingerProjectedSwitchedDet (b m L T : ℝ) (n : ℕ)
    (bins : Finset ((ℤ × ℤ) × ℤ))
    (U : (ℤ × ℤ) → ℤ → Matrix (Fin 4) (Fin 4) ℂ)
    (u v uVac vVac : (ℤ × ℤ) → ℤ → ℝ → ℂ) : ℂ :=
  let S := bins.map schwingerDiracMeshFrequency.toEmbedding
  let e := Finset.equivMap schwingerDiracMeshFrequency.toEmbedding bins
  let i := fun ν : ↥(S : Set SchwingerTorusFrequency) => (e.symm ν).val
  let M := fun ν =>
    let x := schwingerTransverseCellPoint n (i ν).1
    Real.sqrt (m ^ 2 + x.1 ^ 2 + x.2 ^ 2)
  let p := fun ν => (2 * Real.pi / L) * ((i ν).2 : ℝ)
  let W := fun ν => U (i ν).1 (i ν).2
  (schwingerDiracProjectedBoundaryMatrix S T (fun ν => p ν + b * T) M W
      (fun ν => u (i ν).1 (i ν).2) (fun ν => v (i ν).1 (i ν).2)).det /
    (schwingerDiracProjectedBoundaryMatrix S T p M W
      (fun ν => uVac (i ν).1 (i ν).2) (fun ν => vVac (i ν).1 (i ν).2)).det

/-- Reindexing the physical mesh by the actual torus characters
does not change the finite determinant. -/
theorem schwinger_projected_switched_det_eq
    (b m L T : ℝ) (n : ℕ) (bins : Finset ((ℤ × ℤ) × ℤ))
    (U : (ℤ × ℤ) → ℤ → Matrix (Fin 4) (Fin 4) ℂ)
    (hU : ∀ j k, (U j k)ᴴ * U j k = 1)
    (u v uVac vVac : (ℤ × ℤ) → ℤ → ℝ → ℂ) :
    let M := fun j =>
      let x := schwingerTransverseCellPoint n j
      Real.sqrt (m ^ 2 + x.1 ^ 2 + x.2 ^ 2)
    let p := fun k : ℤ => (2 * Real.pi / L) * (k : ℝ)
    let α := fun i : (ℤ × ℤ) × ℤ =>
      schwingerDiracBoundaryRatioDet (p i.2 + b * T) (p i.2) (M i.1) T
        (u i.1 i.2) (v i.1 i.2) (uVac i.1 i.2) (vVac i.1 i.2)
    (∀ j k, schwingerNegativeBandAmplitude (p k) (M j) (uVac j k T) (vVac j k T) ≠ 0) →
    schwingerProjectedSwitchedDet b m L T n bins U u v uVac vVac =
      (schwingerTwoSpinOverlap bins α).det := by
  sorry

/-- For the switched mode and volume exhaustions, the imaginary
density calculated directly from the ratio of the periodic
Fourier-projected Dirac mixed-boundary matrices converges to the
renormalized clockwise proper-time imaginary limit. -/
theorem schwinger_switched_joint_projected_full_clockwise_limit (b m : ℝ)
    (hb : 0 < b) (hm : 0 < m)
    (L T r : ℕ → ℝ) (hL : ∀ n, 0 < L n) (hr : ∀ n, 0 < r n)
    (hWidth : ∀ n, 2 * r n ≤ T n)
    (hGrowL : Tendsto L Filter.atTop Filter.atTop) (hGrowT : Tendsto T Filter.atTop Filter.atTop)
    (hMargin : Tendsto r Filter.atTop Filter.atTop)
    (hRelative : Tendsto (fun n => r n / T n) Filter.atTop (nhds 0))
    (hThin : Tendsto (fun n => (b * r n) ^ 2 / T n) Filter.atTop (nhds 0))
    (hVolume : Tendsto (fun n => L n * T n) Filter.atTop Filter.atTop)
    (Npos Nneg : ℕ → ℕ) (cells : ℕ → Finset (ℤ × ℤ)) :
    let J := fun n (x : ℝ × ℝ) => (⌊((n : ℝ) + 1) * x.1⌋, ⌊((n : ℝ) + 1) * x.2⌋)
    let M := fun n j => Real.sqrt (m ^ 2 + (schwingerTransverseCellPoint n j).1 ^ 2 +
      (schwingerTransverseCellPoint n j).2 ^ 2)
    let p := fun n (k : ℤ) => (2 * Real.pi / L n) * (k : ℝ)
    let bins := fun n => (cells n).product
      (schwingerSwitchedLongitudinalBins b (L n) (T n) (r n) (Npos n) (Nneg n))
    (∀ K : ℝ, ∀ᶠ n in Filter.atTop, ∀ x : ℝ × ℝ, ‖x‖ ≤ K → J n x ∈ cells n) →
    ∃ (U : ℕ → (ℤ × ℤ) → ℤ → Matrix (Fin 4) (Fin 4) ℂ)
      (u v uVac vVac : ℕ → (ℤ × ℤ) → ℤ → ℝ → ℂ),
      (∀ n j k, (U n j k)ᴴ * U n j k = 1 ∧ U n j k * (U n j k)ᴴ = 1 ∧ ∀ q : ℝ,
        (U n j k)ᴴ * schwingerDiracFourHamiltonian m
          (schwingerTransverseCellPoint n j).1 (schwingerTransverseCellPoint n j).2 q * U n j k =
          schwingerDiracSpinDirectSum q (M n j)) ∧
      (∀ n j k, IsSchwingerDiracMode b (p n k) (M n j) (u n j k) (v n j k) ∧
        (∀ t, Complex.normSq (u n j k t) + Complex.normSq (v n j k t) = 1) ∧
        schwingerPositiveEnergyWeight (p n k) (M n j) (u n j k 0) (v n j k 0) = 0 ∧
        IsSchwingerDiracMode 0 (p n k) (M n j) (uVac n j k) (vVac n j k) ∧
        (∀ t, Complex.normSq (uVac n j k t) + Complex.normSq (vVac n j k t) = 1) ∧
        schwingerPositiveEnergyWeight (p n k) (M n j) (uVac n j k 0) (vVac n j k 0) = 0) ∧
      Tendsto (fun n =>
        -Real.log (Complex.normSq (schwingerProjectedSwitchedDet b m (L n) (T n) n
          (bins n) (U n) (u n) (v n) (uVac n) (vVac n))) /
          (L n * T n * (2 * Real.pi) ^ 2 * ((n : ℝ) + 1) ^ 2))
        Filter.atTop (nhds (Filter.limUnder (nhdsWithin (0 : ℝ) (Set.Ioi 0))
          (fun ε => 2 * (schwingerClockwiseInfiniteIntegral b m 0 ε).im))) := by
  sorry

end Coelestis.QuantumFieldTheory
