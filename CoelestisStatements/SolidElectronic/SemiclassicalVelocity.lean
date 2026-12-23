import QM.Finite.HellmannFeynman
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# BS-29 · Semiclassical band velocity `v = ħ⁻¹ ∇ₖ E`

The group velocity of a Bloch band is the expectation of the velocity operator `ħ⁻¹ ∂h/∂k`.
This file proves the finite-basis version. The Bloch Hamiltonian `h(k)` acts on a finite
orbital space. The wavevector `k : ι → ℝ` has finitely many Cartesian components. Partial
derivatives `∂/∂kᵢ` are derivatives along the coordinate line `t ↦ k + t • eᵢ` at `t = 0`.

Two versions are given.

* **Differentiable branch** (`H : (ι → ℝ) → Matrix n n ℂ`). Assume the matrix entries and the
  eigenvector components are differentiable along each coordinate line. At `k` the Hamiltonian
  is Hermitian and the eigenvector is normalized. Near `k` the eigenvalue equation
  `H q *ᵥ ψ q = E q • ψ q` holds. Then
  `∂E/∂kᵢ = Re ⟨ψ(k), ∂ᵢH ψ(k)⟩`, and `ħ⁻¹ ∂E/∂kᵢ` is the expectation of `ħ⁻¹ ∂ᵢH`.
* **Isolated band** (`H : (ι → ℝ) → V →L[ℂ] V`, reusing QM-04.1, lean_dft
  `QM.Finite.hellmann_feynman_of_gap`). Assume a `C²` self-adjoint family, a continuous
  eigenvalue branch, and a uniform gap to the rest of the spectrum. Eigenvector differentiability
  is then a conclusion of QM-04.1, not a hypothesis. The same formula holds for every unit
  eigenvector at `k`, with `∂ᵢH = fderiv ℝ H k eᵢ`.

A tight-binding example is the nearest-neighbour chain `E(k) = -2t cos(ka)`. Its velocity is
`ħ⁻¹ 2ta sin(ka)`.

Not covered: band crossings (degenerate points where no differentiable simple branch exists),
anomalous (Berry-curvature) velocity under fields, wavepacket dynamics and the acceleration
theorem `ħ k̇ = -eF` (see BS-17 for the tight-binding Bloch oscillation), continuum Bloch
Hamiltonians, and the identification of `ħ⁻¹ ∂h/∂k` with `i[H, r]/ħ`.

Catalogue id: BS-29 (proposed).
-/

set_option autoImplicit false

namespace Coelestis.SolidElectronic

open Filter
open scoped Topology Matrix

variable {n : Type*} [Fintype n]

/-- The velocity operator `ħ⁻¹ ∂h/∂kᵢ` in a finite orbital basis, given the matrix of the
partial derivative `∂h/∂kᵢ`. -/
noncomputable def velocityOperator (hbar : ℝ) (dH : Matrix n n ℂ) : Matrix n n ℂ :=
  ((hbar⁻¹ : ℝ) : ℂ) • dH

/-- **BS-29.1 · Hellmann–Feynman derivative along a one-parameter Hermitian matrix family.**
Entrywise differentiable `H t` and `ψ t` at `x`, `H x` Hermitian, `ψ x` normalized, and the
eigenvalue equation near `x` give `E'(x) = Re ⟨ψ x, H'(x) ψ x⟩`. -/
theorem hasDerivAt_eigenvalue_of_matrix_branch {H : ℝ → Matrix n n ℂ} {dH : Matrix n n ℂ}
    {ψ : ℝ → n → ℂ} {dψ : n → ℂ} {E : ℝ → ℝ} {x : ℝ}
    (hDiffH : ∀ a b, HasDerivAt (fun t => H t a b) (dH a b) x)
    (hDiffψ : ∀ a, HasDerivAt (fun t => ψ t a) (dψ a) x)
    (hHerm : (H x).IsHermitian)
    (hNorm : star (ψ x) ⬝ᵥ ψ x = 1)
    (hEigen : ∀ᶠ t in 𝓝 x, H t *ᵥ ψ t = (E t : ℂ) • ψ t) :
    HasDerivAt E (star (ψ x) ⬝ᵥ (dH *ᵥ ψ x)).re x := by
  sorry

/-- **BS-29.2 · Band gradient by Hellmann–Feynman (differentiable branch).** For a Bloch
Hamiltonian `H(k)` on a finite orbital space and a normalized eigenvector branch, the partial
derivative of the band energy along `kᵢ` is `Re ⟨ψ(k), ∂ᵢH ψ(k)⟩`. -/
theorem hasDerivAt_band_partial {ι : Type*} [DecidableEq ι]
    {H : (ι → ℝ) → Matrix n n ℂ} {dH : ι → Matrix n n ℂ} {ψ : (ι → ℝ) → n → ℂ}
    {dψ : ι → n → ℂ} {E : (ι → ℝ) → ℝ} {k : ι → ℝ}
    (hDiffH : ∀ i a b,
      HasDerivAt (fun t : ℝ => H (k + t • Pi.single i (1 : ℝ)) a b) (dH i a b) 0)
    (hDiffψ : ∀ i a, HasDerivAt (fun t : ℝ => ψ (k + t • Pi.single i (1 : ℝ)) a) (dψ i a) 0)
    (hHerm : (H k).IsHermitian)
    (hNorm : star (ψ k) ⬝ᵥ ψ k = 1)
    (hEigen : ∀ᶠ q in 𝓝 k, H q *ᵥ ψ q = (E q : ℂ) • ψ q) (i : ι) :
    HasDerivAt (fun t : ℝ => E (k + t • Pi.single i (1 : ℝ)))
      (star (ψ k) ⬝ᵥ (dH i *ᵥ ψ k)).re 0 := by
  sorry

/-- **BS-29.3 · Semiclassical band velocity (differentiable branch).** The velocity component
`ħ⁻¹ ∂E/∂kᵢ` is the expectation of the velocity operator `ħ⁻¹ ∂ᵢH` in the band state. -/
theorem hasDerivAt_bandVelocity {ι : Type*} [DecidableEq ι]
    {H : (ι → ℝ) → Matrix n n ℂ} {dH : ι → Matrix n n ℂ} {ψ : (ι → ℝ) → n → ℂ}
    {dψ : ι → n → ℂ} {E : (ι → ℝ) → ℝ} {k : ι → ℝ} (hbar : ℝ)
    (hDiffH : ∀ i a b,
      HasDerivAt (fun t : ℝ => H (k + t • Pi.single i (1 : ℝ)) a b) (dH i a b) 0)
    (hDiffψ : ∀ i a, HasDerivAt (fun t : ℝ => ψ (k + t • Pi.single i (1 : ℝ)) a) (dψ i a) 0)
    (hHerm : (H k).IsHermitian)
    (hNorm : star (ψ k) ⬝ᵥ ψ k = 1)
    (hEigen : ∀ᶠ q in 𝓝 k, H q *ᵥ ψ q = (E q : ℂ) • ψ q) (i : ι) :
    HasDerivAt (fun t : ℝ => hbar⁻¹ * E (k + t • Pi.single i (1 : ℝ)))
      (star (ψ k) ⬝ᵥ (velocityOperator hbar (dH i) *ᵥ ψ k)).re 0 := by
  sorry

section IsolatedBand

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [FiniteDimensional ℂ V]

/-- **BS-29.4 · Band gradient at an isolated band (QM-04.1).** For a `C²` self-adjoint family
`H(k)` on a finite-dimensional complex Hilbert space with a continuous, uniformly gapped
eigenvalue branch `Ev`, the partial derivative along `kᵢ` is `Re ⟨u, ∂ᵢH u⟩` for every unit
eigenvector `u` at `k`. No eigenvector branch is assumed. -/
theorem hasDerivAt_band_partial_of_gap {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : (ι → ℝ) → V →L[ℂ] V} {Ev : (ι → ℝ) → ℝ} {g : ℝ} {k : ι → ℝ} {u : V}
    (hSmooth : ContDiff ℝ 2 H) (hSelfAdj : ∀ q, IsSelfAdjoint (H q)) (hCont : Continuous Ev)
    (hGapPos : 0 < g)
    (hGap : ∀ q (e : ℝ) (w : V), w ≠ 0 → H q w = (e : ℂ) • w → e = Ev q ∨ g ≤ |e - Ev q|)
    (hUnit : ‖u‖ = 1) (hEigvec : H k u = (Ev k : ℂ) • u) (i : ι) :
    HasDerivAt (fun t : ℝ => Ev (k + t • Pi.single i (1 : ℝ)))
      (inner ℂ u (fderiv ℝ H k (Pi.single i (1 : ℝ)) u)).re 0 := by
  sorry

/-- **BS-29.5 · Semiclassical band velocity at an isolated band.** `ħ⁻¹ ∂Ev/∂kᵢ` is the
expectation `Re ⟨u, ħ⁻¹ ∂ᵢH u⟩` of the velocity operator in any unit eigenvector at `k`. -/
theorem hasDerivAt_bandVelocity_of_gap {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : (ι → ℝ) → V →L[ℂ] V} {Ev : (ι → ℝ) → ℝ} {g : ℝ} {k : ι → ℝ} {u : V} (hbar : ℝ)
    (hSmooth : ContDiff ℝ 2 H) (hSelfAdj : ∀ q, IsSelfAdjoint (H q)) (hCont : Continuous Ev)
    (hGapPos : 0 < g)
    (hGap : ∀ q (e : ℝ) (w : V), w ≠ 0 → H q w = (e : ℂ) • w → e = Ev q ∨ g ≤ |e - Ev q|)
    (hUnit : ‖u‖ = 1) (hEigvec : H k u = (Ev k : ℂ) • u) (i : ι) :
    HasDerivAt (fun t : ℝ => hbar⁻¹ * Ev (k + t • Pi.single i (1 : ℝ)))
      (inner ℂ u (((hbar⁻¹ : ℝ) : ℂ) • fderiv ℝ H k (Pi.single i (1 : ℝ)) u)).re 0 := by
  sorry

end IsolatedBand

/-- **BS-29.6 · Velocity of the nearest-neighbour tight-binding chain.** For `E(k) = -2t cos(ka)`
the semiclassical velocity `ħ⁻¹ dE/dk` is `ħ⁻¹ 2ta sin(ka)`. -/
theorem hasDerivAt_chainBandVelocity (hbar t a k : ℝ) :
    HasDerivAt (fun q : ℝ => hbar⁻¹ * (-2 * t * Real.cos (q * a)))
      (hbar⁻¹ * (2 * t * a * Real.sin (k * a))) k := by
  sorry

end Coelestis.SolidElectronic
