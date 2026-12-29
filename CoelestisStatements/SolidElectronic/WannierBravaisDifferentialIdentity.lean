import CoelestisStatements.SolidElectronic.WannierL2BlochSpectralData
import CoelestisStatements.SolidElectronic.WannierPhysicalBlochFourier
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# BS-15 · Bravais-coordinate differential expression

The reciprocal basis is (2π A^{-T}) for a direct basis (A).
Pullback of the Cartesian covariant Laplacian gives the same differential
expression along the inverse images of the Cartesian coordinate vectors.
On a Fourier plane wave these derivatives give the Bravais kinetic symbol.

Reference: Brouder et al., *Exponential Localization of Wannier Functions in
Insulators*, Phys. Rev. Lett. 98 (2007), 046402, Eqs. (1)–(3),
doi:10.1103/PhysRevLett.98.046402.
Catalogue parent BS-15. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.SolidElectronic

open MeasureTheory

-- Match the normalized measure in Mathlib's torus Fourier basis.
noncomputable local instance bravaisDifferentialMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance bravaisDifferentialProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

open Complex Matrix MeasureTheory UnitAddTorus
open scoped InnerProduct
open scoped Classical

/-- (B) is the reciprocal basis of (A) with (2π) angular normalization. -/
def WannierBravaisDualPair {d : ℕ}
    (A B : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) : Prop :=
  ∀ q x : Fin d → ℝ, (∑ j, (B q) j * (A x) j) =
    (2 * Real.pi) * ∑ j, q j * x j

/-- The polynomial differential expression of ((-i\nabla+k)^2\)
using the specified Cartesian directions or their pullbacks. -/
noncomputable def wannierBravaisKineticDifferential {d : ℕ}
    (e : Fin d → (Fin d → ℝ)) (k : Fin d → ℂ) (f : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) : ℂ :=
  ∑ j, (-fderiv ℝ (fun y => fderiv ℝ f y (e j)) x (e j) -
    (2 * I * k j) * fderiv ℝ f x (e j) + (k j)^2 * f x)

/-- The normalized Fourier plane wave, written as a function of physical
lattice coordinates in the direct unit cell. -/
noncomputable def wannierBravaisPlaneWave {d : ℕ} (n : Fin d → ℤ) (x : Fin d → ℝ) : ℂ :=
  Complex.exp (∑ j, (2 * (Real.pi : ℂ)) * (n j : ℂ) * I * (x j : ℂ))

/-- Every invertible direct basis has the corresponding reciprocal basis,
with no orthogonality premise. -/
theorem wannier_bravais_exists_dual_basis {d : ℕ}
    (A : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) :
    ∃ B : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ), WannierBravaisDualPair A B := by
  sorry

/-- Reciprocal momentum paired with a pulled-back Cartesian direction gives
the corresponding coordinate of (Bn). -/
theorem wannier_bravais_dual_direction {d : ℕ}
    (A B : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) (hAB : WannierBravaisDualPair A B)
    (n : Fin d → ℤ) (j : Fin d) :
    wannierBravaisReciprocal B n j = (2 * Real.pi) *
      ∑ i, (n i : ℝ) * A.symm (Pi.single j 1) i := by
  sorry

/-- Physical Bloch momentum (B(k/2π)) paired with the physical
position (Ax) gives the normalized angular phase (k\cdot x). -/
theorem wannier_bravais_angular_position_pairing {d : ℕ}
    (A B : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) (hAB : WannierBravaisDualPair A B)
    (k x : Fin d → ℝ) :
    (∑ j, B (fun i => k i / (2 * Real.pi)) j * A x j) = ∑ j, k j * x j := by
  sorry

/-- The Fourier plane wave is the unit-torus monomial on normalized
position coordinates. -/
theorem wannier_bravais_plane_wave_eq_torus {d : ℕ} (n : Fin d → ℤ) (x : Fin d → ℝ) :
    wannierBravaisPlaneWave n x =
      UnitAddTorus.mFourier n (fun j => (x j : UnitAddCircle)) := by
  sorry

/-- The Cartesian covariant Laplacian pulls back to the inverse-basis
directions, at every real position and complex Bloch momentum. -/
theorem wannier_bravais_kinetic_pullback {d : ℕ}
    (A : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) (k : Fin d → ℂ)
    (f : (Fin d → ℝ) → ℂ) (hf : ContDiff ℝ 2 f) (x : Fin d → ℝ) :
    wannierBravaisKineticDifferential (fun j => A.symm (Pi.single j 1)) k (f ∘ A) x =
      wannierBravaisKineticDifferential (fun j => Pi.single j 1) k f (A x) := by
  sorry

/-- A scalar potential pulls back by composition with the direct basis,
while the kinetic term pulls back by the differential identity. -/
theorem wannier_bravais_schrodinger_pullback {d : ℕ}
    (A : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) (k : Fin d → ℂ)
    (V f : (Fin d → ℝ) → ℂ) (hf : ContDiff ℝ 2 f) (x : Fin d → ℝ) :
    wannierBravaisKineticDifferential (fun j => A.symm (Pi.single j 1)) k (f ∘ A) x +
      (V ∘ A) x * (f ∘ A) x =
    wannierBravaisKineticDifferential (fun j => Pi.single j 1) k f (A x) +
      V (A x) * f (A x) := by
  sorry

/-- The normalized smooth plane waves are exact eigenfunctions of the
pulled-back free differential expression, with the prescribed Fourier
symbol for arbitrary complex Bloch momentum. -/
theorem wannier_bravais_kinetic_plane_wave {d : ℕ}
    (A B : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) (hAB : WannierBravaisDualPair A B)
    (k : Fin d → ℂ) (n : Fin d → ℤ) (x : Fin d → ℝ) :
    wannierBravaisKineticDifferential (fun j => A.symm (Pi.single j 1)) k
      (wannierBravaisPlaneWave n) x =
      wannierBravaisSymbol B k n * wannierBravaisPlaneWave n x := by
  sorry

/-- The realized (L²) Hamiltonian on one smooth Fourier mode agrees
with the differential kinetic energy and multiplication by the given
(L²) potential. This identifies the action on the Fourier polynomial
core by linearity. -/
theorem wannier_bravais_l2_graph_plane_wave {d : ℕ} (hd : d ≤ 3)
    (B : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) (V : WannierL2BlochCell d)
    (z : Fin d → ℂ) (n : Fin d → ℤ) :
    let C := (d : ℝ) * ‖B.toContinuousLinearMap‖^2
    let hC : 0 ≤ C := by positivity
    let u : WannierL2BlochDomain d := lp.single 2 n (wannierKineticWeight n : ℂ)
    (wannierL2BlochInclusion hd u =ᵐ[volume] fun t => mFourier n t) ∧
    (wannierL2BlochHamiltonian hd (wannierBravaisReciprocal B) C hC
      (wannier_bravais_reciprocal_upper B) V z u =ᵐ[volume]
        fun t => (wannierBravaisSymbol B z n + V t) * mFourier n t) := by
  sorry

end Coelestis.SolidElectronic
