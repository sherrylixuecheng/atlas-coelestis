import CoelestisStatements.ParticlePhysics.PartonShellConvolution
import Mathlib

/-!
# PP-22 · Scalar versus spin-half Bjorken scaling

Use the same null collinear momenta and charge-weighted density convention
as PartonTensor. The scalar vector current is the sum of the incident and
outgoing momenta. The reduced numerator is half its outer product, with
the same overall half as the spin-averaged Dirac trace in the reduced
spin-half numerator. On shell the current is parallel to the transverse
target momentum. A rank argument shows that the metric coefficient is
unique, independently of the choice of longitudinal coefficient.
No claim about target masses, radiative corrections or higher twist.
-/

set_option autoImplicit false
open MeasureTheory Filter
open scoped minkowskiMatrix Topology BoundedContinuousFunction
namespace Coelestis.ParticlePhysics

open Coelestis.QuantumFieldTheory

noncomputable def scalarPartonNumerator (k k' : Fin 1 ⊕ Fin 3 → ℝ) :
    Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ :=
  fun i j => (k i + k' i) * (k j + k' j) / 2

/-- A nonzero metric term cannot be expressed by two rank-one tensors. -/
theorem dis_first_coefficient_unique (P q : Fin 1 ⊕ Fin 3 → ℝ) (a b c d : ℝ)
    (he : transverseDISTensor P q a b = transverseDISTensor P q c d) : a = c := by
  sorry

theorem scalar_parton_tensor_decomposition
    (P q : Fin 1 ⊕ Fin 3 → ℝ) (x : ℝ) (ρ : ℝ → ℝ)
    (hP : disDot P P = 0) (hPq : 0 < disDot P q) (hq : disDot q q < 0)
    (hOut : disDot (fun i => x * P i + q i) (fun i => x * P i + q i) = 0) :
    (ρ x / (2 * x * disDot P q)) •
      scalarPartonNumerator (fun i => x * P i) (fun i => x * P i + q i) =
      transverseDISTensor P q 0 (x * ρ x) := by
  sorry

/-- The affine shell integral selects the scalar tensor, with vanishing F₁. -/
theorem scalar_parton_weak_convolution
    (P q : Fin 1 ⊕ Fin 3 → ℝ) (x : ℝ) (ρ : ℝ → ℝ) (i j : Fin 1 ⊕ Fin 3)
    (g : ℝ →ᵇ ℝ) (hP : disDot P P = 0) (hPq : 0 < disDot P q) (hq : disDot q q < 0)
    (hOut : disDot (fun l => x * P l + q l) (fun l => x * P l + q l) = 0)
    (hg : g x = (ρ x / x) *
      scalarPartonNumerator (fun l => x * P l) (fun l => x * P l + q l) i j) :
    Tendsto (fun ε : ℝ => ∫ ξ,
      scalarPropagatorJump ((2 * disDot P q) * (ξ - x)) ε * (g ξ : ℂ))
      (𝓝[>] 0)
      (𝓝 ((↑(-2 * Real.pi * transverseDISTensor P q 0 (x * ρ x) i j) : ℂ) *
        Complex.I)) := by
  sorry

/-- A null target with nonzero transfer has a nonvanishing transverse projection. -/
theorem dis_coefficients_unique (P q : Fin 1 ⊕ Fin 3 → ℝ) (a b c d : ℝ)
    (hP : disDot P P = 0) (hPq : 0 < disDot P q) (hq : disDot q q < 0)
    (he : transverseDISTensor P q a b = transverseDISTensor P q c d) :
    a = c ∧ b = d := by
  sorry

/-- Any extracted structure functions for these two reduced tensors have
the same F₂ for equal density, while only spin half obeys Callan–Gross
at positive x and nonzero density. -/
theorem parton_spin_comparison (P q : Fin 1 ⊕ Fin 3 → ℝ) (x : ℝ) (ρ : ℝ → ℝ)
    (hP : disDot P P = 0) (hPq : 0 < disDot P q) (hq : disDot q q < 0)
    (hOut : disDot (fun i => x * P i + q i) (fun i => x * P i + q i) = 0)
    (a b c d : ℝ)
    (hf : transverseDISTensor P q a b = (ρ x / (2 * x * disDot P q)) •
      spinHalfPartonNumerator (fun i => x * P i) (fun i => x * P i + q i))
    (hs : transverseDISTensor P q c d = (ρ x / (2 * x * disDot P q)) •
      scalarPartonNumerator (fun i => x * P i) (fun i => x * P i + q i)) :
    a = ρ x / 2 ∧ b = 2 * x * a ∧ c = 0 ∧ d = x * ρ x ∧ b = d := by
  sorry

end Coelestis.ParticlePhysics
