import Mathlib

/-!
# PP-72 · Euclidean axial Ward identity for a finite Dirac mode sum

For a real Abelian potential on four-dimensional Euclidean coordinate
space, use the covariant derivative `∂μ + i e Aμ` and Hermitian gamma
matrices. The product rule and the anticommutation of the chirality
matrix with each gamma matrix give the divergence of the mode current
`ψ† γμ Γ ψ` as `-2 i λ ψ† Γ ψ` for an eigenmode of eigenvalue `i λ`.
Weighting the modes by `w/(m + i λ)` yields the exact finite-regulator
identity `div J - 2m P = -2 S`, where `S` is the chiral density with
weight `w`. For the heat cutoff, take `w = exp(-t λ²)`.
Pointwise unitary phase rotations leave the bilinear current invariant.
The continuum spectral construction, cutoff removal, local interacting
heat-kernel coefficient, and identification with the quantum Ward
identity remain separate.
-/

set_option autoImplicit false

open scoped BigOperators ComplexConjugate Matrix

namespace Coelestis.ParticlePhysics
noncomputable section

local notation "Point₄" => (Fin 4 → ℝ)

variable {s : Type*} [Fintype s]

/-- Coordinate derivative of a complex-valued function on real Euclidean space. -/
def abjModePartial (μ : Fin 4) (f : Point₄ → ℂ) (x : Point₄) : ℂ :=
  fderiv ℝ f x (Pi.single μ 1)

/-- The Euclidean Dirac differential expression on a charged spinor. -/
def abjModeDirac (γ : Fin 4 → Matrix s s ℂ) (e : ℝ) (A : Fin 4 → Point₄ → ℝ)
    (ψ : Point₄ → s → ℂ) (x : Point₄) : s → ℂ :=
  ∑ μ, γ μ *ᵥ ((fun j => abjModePartial μ (fun y => ψ y j) x) +
    (Complex.I * (e : ℂ) * (A μ x : ℂ)) • ψ x)

/-- The local axial current of an individual mode, for its Euclidean adjoint. -/
def abjModeCurrent (γ : Fin 4 → Matrix s s ℂ) (Γ : Matrix s s ℂ)
    (ψ : Point₄ → s → ℂ) (μ : Fin 4) (x : Point₄) : ℂ :=
  star (ψ x) ⬝ᵥ ((γ μ * Γ) *ᵥ ψ x)

/-- The local chirality density of one mode. -/
def abjModeChirality (Γ : Matrix s s ℂ) (ψ : Point₄ → s → ℂ) (x : Point₄) : ℂ :=
  star (ψ x) ⬝ᵥ (Γ *ᵥ ψ x)

/-- The divergence of the mode current follows from the covariant Dirac eigenmode equation. -/
theorem abj_mode_current_divergence
    (γ : Fin 4 → Matrix s s ℂ) (Γ : Matrix s s ℂ)
    (hHerm : ∀ μ, (γ μ).IsHermitian) (hAnti : ∀ μ, γ μ * Γ = -(Γ * γ μ))
    (e : ℝ) (A : Fin 4 → Point₄ → ℝ) (ψ : Point₄ → s → ℂ) (frequency : ℝ) (x : Point₄)
    (hDiff : ∀ j, DifferentiableAt ℝ (fun y => ψ y j) x)
    (hMode : abjModeDirac γ e A ψ x = (Complex.I * (frequency : ℂ)) • ψ x) :
    (∑ μ, abjModePartial μ (abjModeCurrent γ Γ ψ μ) x) =
      -2 * (Complex.I * (frequency : ℂ)) * abjModeChirality Γ ψ x := by
  sorry

/-- Finite diagonal mode sums satisfy the regulated axial Ward identity with mass term. -/
theorem abj_finite_mode_ward {n : Type*} (modes : Finset n)
    (γ : Fin 4 → Matrix s s ℂ) (Γ : Matrix s s ℂ)
    (hHerm : ∀ μ, (γ μ).IsHermitian) (hAnti : ∀ μ, γ μ * Γ = -(Γ * γ μ))
    (e : ℝ) (A : Fin 4 → Point₄ → ℝ) (ψ : n → Point₄ → s → ℂ) (frequency : n → ℝ)
    (w : n → ℂ) (m : ℝ) (hm : 0 < m) (x : Point₄)
    (hDiff : ∀ k ∈ modes, ∀ j, DifferentiableAt ℝ (fun y => ψ k y j) x)
    (hMode : ∀ k ∈ modes, abjModeDirac γ e A (ψ k) x = (Complex.I * (frequency k : ℂ)) • ψ k x) :
    let c (k : n) := w k / ((m : ℂ) + Complex.I * (frequency k : ℂ))
    (∑ μ, abjModePartial μ (fun y => ∑ k ∈ modes, c k * abjModeCurrent γ Γ (ψ k) μ y) x) -
      2 * (m : ℂ) * (∑ k ∈ modes, c k * abjModeChirality Γ (ψ k) x) =
        -2 * ∑ k ∈ modes, w k * abjModeChirality Γ (ψ k) x := by
  sorry

/-- Multiplying a mode by a unitary phase leaves each component of its axial current invariant. -/
theorem abj_mode_current_phase
    (γ : Fin 4 → Matrix s s ℂ) (Γ : Matrix s s ℂ) (ψ : Point₄ → s → ℂ)
    (u : Point₄ → ℂ) (μ : Fin 4) (x : Point₄) (hu : star (u x) * u x = 1) :
    abjModeCurrent γ Γ (fun y => u y • ψ y) μ x = abjModeCurrent γ Γ ψ μ x := by
  sorry

end
end Coelestis.ParticlePhysics
