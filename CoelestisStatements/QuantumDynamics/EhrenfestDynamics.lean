import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.MeanValue

/-!
# QD-16 · Ehrenfest mixed quantum–classical dynamics

The electronic state lies in a finite-dimensional complex inner product space and classical
positions and momenta in a finite-dimensional real inner product space. With ħ = 1 and a
constant positive scalar mass, the electronic equation is `ψ̇ = -i H(q) ψ`, the position
equation is `q̇ = p/m`, and the force paired with any displacement `u` is
`⟪ṗ,u⟫ = -Re ⟪ψ,(DH(q) u) ψ⟫`. The Hamiltonian is Hermitian along the trajectory,
has no explicit time dependence, and has the indicated Fréchet derivative at each visited
position. All trajectory derivatives are taken within the same closed interval.

The electronic norm is conserved because evolution by `-i H(q)` contributes zero to
its squared derivative. For total energy, the two terms from differentiating the electronic
state cancel by Hermiticity. The remaining derivative of the electronic expectation is
the negative of the classical force paired with the velocity, which cancels the derivative
of classical kinetic energy. Trajectory existence, continuum electronic dynamics, and the
approximation of full quantum dynamics are outside the scope of these statements.

Catalogue id QD-16.
-/

namespace Coelestis.QuantumDynamics

open Set
open scoped InnerProductSpace

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- An Ehrenfest trajectory on `[a, b]`, with `pDot` the classical force. -/
def IsEhrenfestSolution (H : E → V →L[ℂ] V) (DH : E → E →L[ℝ] (V →L[ℂ] V))
    (m a b : ℝ) (q p pDot : ℝ → E) (ψ : ℝ → V) : Prop :=
  0 < m ∧ ∀ t ∈ Icc a b,
    HasFDerivAt H (DH (q t)) (q t) ∧
    HasDerivWithinAt q (m⁻¹ • p t) (Icc a b) t ∧
    HasDerivWithinAt p (pDot t) (Icc a b) t ∧
    HasDerivWithinAt ψ (-(Complex.I • H (q t) (ψ t))) (Icc a b) t ∧
    ∀ u : E, ⟪pDot t, u⟫_ℝ = -(⟪ψ t, DH (q t) u (ψ t)⟫_ℂ).re

/-- Classical kinetic energy plus the real electronic energy expectation. -/
noncomputable def ehrenfestEnergy (H : E → V →L[ℂ] V) (m : ℝ)
    (q p : E) (ψ : V) : ℝ :=
  m⁻¹ / 2 * ‖p‖ ^ 2 + (⟪ψ, H q ψ⟫_ℂ).re

/-- QD-16.1. A finite-dimensional Ehrenfest trajectory preserves the electronic norm. -/
theorem ehrenfest_norm_conserved [FiniteDimensional ℝ E] [FiniteDimensional ℂ V]
    {H : E → V →L[ℂ] V} {DH : E → E →L[ℝ] (V →L[ℂ] V)}
    {m a b : ℝ} {q p pDot : ℝ → E} {ψ : ℝ → V}
    (hHerm : ∀ t ∈ Icc a b, (H (q t)).toLinearMap.IsSymmetric)
    (hsol : IsEhrenfestSolution H DH m a b q p pDot ψ) :
    ∀ t ∈ Icc a b, ‖ψ t‖ = ‖ψ a‖ := by
  sorry

/-- QD-16.2. A finite-dimensional Ehrenfest trajectory preserves the total energy. -/
theorem ehrenfest_energy_conserved [FiniteDimensional ℝ E] [FiniteDimensional ℂ V]
    {H : E → V →L[ℂ] V} {DH : E → E →L[ℝ] (V →L[ℂ] V)}
    {m a b : ℝ} {q p pDot : ℝ → E} {ψ : ℝ → V}
    (hHerm : ∀ t ∈ Icc a b, (H (q t)).toLinearMap.IsSymmetric)
    (hsol : IsEhrenfestSolution H DH m a b q p pDot ψ) :
    ∀ t ∈ Icc a b, ehrenfestEnergy H m (q t) (p t) (ψ t) =
      ehrenfestEnergy H m (q a) (p a) (ψ a) := by
  sorry

end Coelestis.QuantumDynamics
