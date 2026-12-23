import Coelestis.SolidElectronic.WannierFunctions

/-!
# Tests for BS-05 · Wannier functions

1. **The hypotheses can hold together**: on any finite lattice `G` with one orbital per cell,
   the plane waves `ψ_k(R) = N^{-1/2} e^{ik·R}` are an orthonormal Bloch family
   (`planeWave_orthonormal`, `planeWave_isBloch`); a concrete instance on the two-cell ring
   `ZMod 2` is `nonvacuous_zmod2`.
2. **Known answer (empty-lattice band)**: the Wannier functions of the plane-wave band are the
   site orbitals, `w_R = e_R` (`wannier_planeWave`), the textbook statement that the Wannier
   function of a band made from one atomic orbital per cell, with no overlap, is that orbital.
3. **Known answer (constant gauge)**: a k-independent phase `e^{iα}` acts on the Wannier
   functions as the scalar `e^{iα}`: `gaugeMatrix G (fun _ => α) = e^{iα} · 1`.
-/

namespace Coelestis.SolidElectronic.WannierTest

open Coelestis.SolidElectronic QM.Finite Matrix
open scoped InnerProductSpace ComplexConjugate

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Non-vacuity: an orthonormal Bloch family on the two-cell periodic lattice `ZMod 2`. -/
private theorem nonvacuous_zmod2 :
    ∃ ψ : AddChar (ZMod 2) ℂ → EuclideanSpace ℂ (ZMod 2 × Unit),
      Orthonormal ℂ ψ ∧ IsBlochFamily ψ :=
  ⟨planeWave, planeWave_orthonormal, planeWave_isBloch⟩

/-- The origin orbital is recovered on the two-cell periodic lattice. -/
example : wannier (planeWave (G := ZMod 2)) 0 = EuclideanSpace.single (0, ()) 1 :=
  wannier_planeWave 0

/-- The constant zero gauge preserves both site orbitals. -/
example : gaugeMatrix (ZMod 2) (fun _ => 0) = 1 := by
  simp [gaugeMatrix_const]

end Coelestis.SolidElectronic.WannierTest
