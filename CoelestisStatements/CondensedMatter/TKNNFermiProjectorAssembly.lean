import CoelestisStatements.CondensedMatter.TKNNCompositeHallAssembly
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus

/-!
# CD-12 · Composite TKNN quantization for a Fermi cutoff

For a finite-dimensional Hermitian Bloch Hamiltonian, the occupied projector is
the functional calculus of the indicator of `(-∞, μ)`. The spectral theorem
supplies a unitary energy basis at each momentum. Occupied and empty indices
lie on opposite sides of the Fermi energy, so the interband denominators are
nonzero even with degeneracies inside either sector. The projector commutes
with the Hamiltonian, and the pointwise Kubo identity gives its signed
curvature. A supplied C² orthonormal frame and periodic edge values then give
the integer conductance on the Brillouin square. Frame existence and smoothness
of the spectral projector from Hamiltonian hypotheses alone are separate issues.
-/

set_option autoImplicit false
open MeasureTheory Coelestis.SolidElectronic
open scoped Matrix

namespace Coelestis.CondensedMatter

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The spectral projector onto energies strictly below `μ`. Every function
on the finite real spectrum is continuous in its subspace topology. -/
noncomputable def tknnFermiProjector (μ : ℝ) (H : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  cfc (fun x : ℝ => if x < μ then 1 else 0) H

/-- Occupied labels in Mathlib's pointwise Hermitian eigenbasis. -/
noncomputable def tknnFermiOccupation (μ : ℝ) {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    Finset ι :=
  Finset.univ.filter fun i => hH.eigenvalues i < μ

/-- The interband Kubo sum with occupation prescribed by the Fermi cutoff.
The Hamiltonian derivatives are taken in the fixed orbital coordinates. -/
noncomputable def tknnFermiHallIntegrand
    (μ : ℝ) (A : ℝ × ℝ → Matrix ι ι ℂ) (k : ℝ × ℝ) (hHerm : (A k).IsHermitian) : ℂ :=
  tknnMatrixHallIntegrand A k hHerm.eigenvectorUnitary hHerm.eigenvalues
    (tknnFermiOccupation μ hHerm)

/-- Kubo Hall conductance for a Fermi cutoff on the positively oriented
Brillouin square. The integrated density takes the real part. -/
noncomputable def tknnFermiHallConductance (e hbar μ : ℝ) (A : ℝ × ℝ → Matrix ι ι ℂ)
    (hHerm : ∀ k, (A k).IsHermitian) : ℝ :=
  e ^ 2 / hbar * (1 / (2 * Real.pi) ^ 2) *
    ∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
      (tknnFermiHallIntegrand μ A (x, y) (hHerm (x, y))).re

/-- For a differentiable Fermi projector, the real interband Hall density is
minus the imaginary projector commutator trace. No smooth energy basis or
nondegeneracy inside either spectral sector is required. -/
theorem tknnFermiHallIntegrand_eq_neg_projectorTraceCurvature
    (μ : ℝ) (A : ℝ × ℝ → Matrix ι ι ℂ) (k : ℝ × ℝ)
    (hHerm : ∀ q, (A q).IsHermitian)
    (hFermiGap : μ ∉ spectrum ℝ (A k))
    (hA : ∀ i j, DifferentiableAt ℝ (fun q => A q i j) k)
    (hP : ∀ i j, DifferentiableAt ℝ (fun q => tknnFermiProjector μ (A q) i j) k) :
    (tknnFermiHallIntegrand μ A k (hHerm k)).re =
      -wannierProjectorTraceCurvature (fun q => tknnFermiProjector μ (A q)) (1, 0) (0, 1) k := by
  sorry

/-- For a supplied smooth orthonormal frame of a periodic Fermi projector,
the signed Chern integral is an integer and the Brillouin-zone interband Hall
conductance equals that integer times `e²/(2πℏ)`. The gap excludes the Fermi
energy from the spectrum, with no internal band isolation assumption. -/
theorem tknn_fermiHallConductance_integer_of_periodic_projector
    {r : Type*} [Fintype r] [DecidableEq r] (e hbar μ : ℝ)
    (A : ℝ × ℝ → Matrix ι ι ℂ) (U : ℝ × ℝ → Matrix ι r ℂ)
    (hHerm : ∀ k, (A k).IsHermitian)
    (hFermiGap : ∀ k, μ ∉ spectrum ℝ (A k))
    (hA : ∀ i j, Differentiable ℝ (fun k => A k i j))
    (hSmooth : ∀ i j, ContDiff ℝ 2 (fun k => U k i j))
    (hIso : ∀ k, (U k)ᴴ * U k = 1)
    (hFrame : ∀ k, U k * (U k)ᴴ = tknnFermiProjector μ (A k))
    (hPeriodicX : ∀ y, tknnFermiProjector μ (A (2 * Real.pi, y)) =
      tknnFermiProjector μ (A (0, y)))
    (hPeriodicY : ∀ x, tknnFermiProjector μ (A (x, 2 * Real.pi)) =
      tknnFermiProjector μ (A (x, 0))) :
    ∃ C : ℤ, tknnProjectorChernIntegral (fun q => tknnFermiProjector μ (A q)) = C ∧
      tknnFermiHallConductance e hbar μ A hHerm = e ^ 2 / (2 * Real.pi * hbar) * C := by
  sorry

end Coelestis.CondensedMatter
