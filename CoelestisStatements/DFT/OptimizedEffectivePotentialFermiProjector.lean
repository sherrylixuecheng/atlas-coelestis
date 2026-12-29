import CoelestisStatements.DFT.OptimizedEffectivePotentialProjectorAssembly
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus

/-!
# DF-20 · The real finite-lattice Fermi projector

For a real symmetric finite-lattice Kohn–Sham Hamiltonian (H₀ + \operatorname{diag}v),
the spectral indicator below a fixed Fermi energy defines the occupied projector.
A spectral gap at the reference potential lets a single Riesz contour represent
this projector locally, which gives differentiability with respect to the local
potential. The real projector agrees with the density matrix of any reference
occupied eigenbasis selected by the cut.

For the explicit exchange-only Hartree–Fock energy on that projector, a local
minimum implies the OEP equation. Individual eigenvalues within the occupied
space may repeat. Existence of the local minimum and the continuum OEP equation
remain outside this version.
-/

set_option autoImplicit false

open Matrix
open scoped Matrix Topology

namespace Coelestis.DFT

variable {S O A : Type*} [Fintype S] [Fintype O] [Fintype A]

/-- The spectral projector onto energies strictly below the Fermi cut,
defined by the real Hermitian matrix functional calculus. -/
noncomputable def oepFermiProjector [DecidableEq S] (μ : ℝ) (H : Matrix S S ℝ) :
    Matrix S S ℝ :=
  cfc (fun e : ℝ => if e < μ then (1 : ℝ) else 0) H

/-- A gap at the reference potential makes every entry of the explicit occupied
projector twice continuously differentiable there. -/
theorem oep_fermiProjector_contDiffAt [DecidableEq S] (H₀ : Matrix S S ℝ)
    (hSym : ∀ x y, H₀ x y = H₀ y x) (v : S → ℝ) (μ : ℝ)
    (hGap : μ ∉ spectrum ℝ (H₀ + Matrix.diagonal v)) :
    ∀ x y, ContDiffAt ℝ 2 (fun u : S → ℝ => oepFermiProjector μ (H₀ + Matrix.diagonal u) x y) v := by
  sorry

/-- A local minimum of the explicit exchange-only Fermi-projector energy gives
the finite-lattice OEP equation, including degeneracies within either cluster. -/
theorem oep_equation_of_fermiProjector [DecidableEq S] [DecidableEq O]
    (H₀ U : Matrix S S ℝ) (hSym : ∀ x y, H₀ x y = H₀ y x)
    (hUSym : ∀ x y, U x y = U y x) (v : S → ℝ) (μ : ℝ)
    (φ : O → S → ℝ) (ψ : A → S → ℝ) (εocc : O → ℝ) (εvirt : A → ℝ)
    (hOcc : ∀ i x, (∑ y, H₀ x y * φ i y) + v x * φ i x = εocc i * φ i x)
    (hVirt : ∀ a x, (∑ y, H₀ x y * ψ a y) + v x * ψ a x = εvirt a * ψ a x)
    (hOrtho : ∀ i j, ∑ x, φ i x * φ j x = if i = j then 1 else 0)
    (hComplete : ∀ x y, (∑ i, φ i x * φ i y) + (∑ a, ψ a x * ψ a y) =
      if x = y then 1 else 0)
    (hOccCut : ∀ i, εocc i < μ) (hVirtCut : ∀ a, μ < εvirt a)
    (hMin : IsLocalMin
      (fun u => oepProjectorEnergy H₀ U (oepFermiProjector μ (H₀ + Matrix.diagonal u))) v) :
    ∀ x, ∑ y, oepKernel (fun i a z => φ i z * ψ a z) εocc εvirt x y * v y =
      oepExchangeSource (fun i a z => φ i z * ψ a z) εocc εvirt (oepHxElement U φ ψ) x := by
  sorry

end Coelestis.DFT
