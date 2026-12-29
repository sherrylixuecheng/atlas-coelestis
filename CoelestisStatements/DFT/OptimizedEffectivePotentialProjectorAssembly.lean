import CoelestisStatements.DFT.OptimizedEffectivePotentialFock
import Mathlib.Data.Matrix.Mul

/-!
# DF-20 · Finite-lattice OEP from the occupied projector

In one real spin channel, the exact-exchange Hartree–Fock energy on a finite lattice
depends only on the occupied density matrix. Differentiating a supplied commuting
orthogonal projector under a local potential perturbation makes its derivative
off-diagonal between the occupied and virtual spaces. Differentiating commutation
then determines those off-diagonal elements by the occupied–virtual energy gaps.
The explicit density-matrix energy derivative and stationarity give the lattice
OEP equation.

The reference eigenvectors may be degenerate within either space. They are used
only at the reference potential. The projector is assumed to exist and to be
differentiable along the local-potential lines. Construction of those branches
from a gap, existence of a minimizing potential, and the continuum equation are
outside this version.
-/

set_option autoImplicit false

open Matrix
open scoped BigOperators Matrix Topology

namespace Coelestis.DFT

variable {S O A : Type*} [Fintype S] [Fintype O] [Fintype A]

/-- The one-body, Hartree and exchange energies of a real density matrix. -/
noncomputable def oepProjectorEnergy (H₀ U P : Matrix S S ℝ) : ℝ :=
  (∑ x, ∑ y, H₀ x y * P x y) +
    (1 / 2 : ℝ) * ∑ x, ∑ y, U x y * (P x x * P y y - P x y ^ 2)

/-- Linearized symmetry, idempotence and commutation of the occupied projector. -/
theorem oep_projector_derivative {H W D : Matrix S S ℝ} (P : ℝ → Matrix S S ℝ)
    (hProjector : ∀ᶠ t in 𝓝 (0 : ℝ), (P t)ᵀ = P t ∧ P t * P t = P t ∧
      (H + t • W) * P t = P t * (H + t • W))
    (hD : ∀ x y, HasDerivAt (fun t => P t x y) (D x y) 0) :
    Dᵀ = D ∧ D * P 0 + P 0 * D = D ∧ W * P 0 + H * D = D * H + P 0 * W := by
  sorry

/-- A local minimizer of the projector Hartree–Fock energy satisfies the real
finite-lattice OEP equation even with degeneracies within the occupied space. -/
theorem oep_equation_of_occupied_projector [DecidableEq S] [DecidableEq O]
    (H₀ U : Matrix S S ℝ) (hSym : ∀ x y, H₀ x y = H₀ y x)
    (hUSym : ∀ x y, U x y = U y x) (v : S → ℝ)
    (φ : O → S → ℝ) (ψ : A → S → ℝ) (εocc : O → ℝ) (εvirt : A → ℝ)
    (hOcc : ∀ i x, (∑ y, H₀ x y * φ i y) + v x * φ i x = εocc i * φ i x)
    (hVirt : ∀ a x, (∑ y, H₀ x y * ψ a y) + v x * ψ a x = εvirt a * ψ a x)
    (hOrtho : ∀ i j, ∑ x, φ i x * φ j x = if i = j then 1 else 0)
    (hComplete : ∀ x y, (∑ i, φ i x * φ i y) + (∑ a, ψ a x * ψ a y) =
      if x = y then 1 else 0)
    (hGap : ∀ i a, εocc i < εvirt a)
    (P : (S → ℝ) → Matrix S S ℝ) (D : (S → ℝ) → Matrix S S ℝ)
    (hBase : P v = Matrix.of (oepDensityMatrix φ))
    (hProjector : ∀ w, ∀ᶠ t in 𝓝 (0 : ℝ),
      (P (v + t • w))ᵀ = P (v + t • w) ∧
      P (v + t • w) * P (v + t • w) = P (v + t • w) ∧
      ((H₀ + diagonal v) + t • diagonal w) * P (v + t • w) =
        P (v + t • w) * ((H₀ + diagonal v) + t • diagonal w))
    (hD : ∀ w x y, HasDerivAt (fun t : ℝ => P (v + t • w) x y) (D w x y) 0)
    (hMin : IsLocalMin (fun v' => oepProjectorEnergy H₀ U (P v')) v) :
    ∀ x, ∑ y, oepKernel (fun i a z => φ i z * ψ a z) εocc εvirt x y * v y =
      oepExchangeSource (fun i a z => φ i z * ψ a z) εocc εvirt (oepHxElement U φ ψ) x := by
  sorry

end Coelestis.DFT
