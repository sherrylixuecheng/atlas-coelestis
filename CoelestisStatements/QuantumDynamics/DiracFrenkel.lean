import CoelestisStatements.QuantumDynamics.McLachlanDiracFrenkel
import QM.Finite.Propagator

/-!
# QD-04 · The Dirac–Frenkel time-dependent variational principle (statement)

**Theory.** The exact state obeys the Schrödinger equation `i ψ̇ = H ψ` (ħ = 1). When the trial state
is restricted to a family of states (a variational manifold: a linear Galerkin space, Slater
determinants, Hartree products, Gaussians, ...), the Dirac–Frenkel principle chooses the velocity
`ψ̇` inside the tangent space `T_ψ` of the family at the current state, such that the residual
`i ψ̇ − H ψ` is orthogonal to every tangent direction:

  `⟪δψ, i ψ̇ − H ψ⟫ = 0` for all `δψ ∈ T_ψ`.

When the tangent spaces are complex subspaces, this is the same as the projected equation
`ψ̇ = −i P_{T_ψ} H ψ`, where `P_{T_ψ}` is the orthogonal projector onto `T_ψ`. Along a solution
the energy `⟪ψ, H ψ⟫` is conserved, and the norm `‖ψ‖` is conserved if the state lies in its own tangent
space (`ψ ∈ T_ψ`, true for every family closed under multiplication by complex numbers, and for any
linear Galerkin space). With `T_ψ` the whole space it is the exact Schrödinger equation, whose
solutions are given by the propagator of QD-01.

**Setting.** `V` is a complex inner product space; finite-dimensional (for example `ℂⁿ`) wherever
projectors or the continuity of `H` are needed. `H : V →ₗ[ℂ] V` is time independent and, for the
conservation laws, self-adjoint (`H.IsSymmetric`, i.e. Hermitian). The variational manifold is not
modelled as a smooth manifold: it is represented only by its tangent spaces, a map
`T : V → Submodule ℂ V` assigning to each state a complex subspace, given as a hypothesis. A
linear (Galerkin) variational space `W` is the constant map `fun _ => W`. A solution is a curve
`ψ` on a time interval `[a, b]` together with a velocity `ψ'` (its derivative within `[a, b]`) such
that at every time `ψ' t ∈ T (ψ t)` and the Dirac–Frenkel condition holds. The pointwise condition
`DiracFrenkel` and the residual `i v − H ψ` are the definitions of QD-05
(`CoelestisStatements/QuantumDynamics/McLachlanDiracFrenkel.lean`); QD-05 compares Dirac–Frenkel with
McLachlan's principle at one instant, while this file is about solutions in time.

**Statements.**
* QD-04.1 `diracFrenkel_iff_eq_projection`: for a complex subspace `T` (finite dimension), a
  velocity `v` lies in `T` and satisfies Dirac–Frenkel iff `v = −i P_T (H ψ)`.
* QD-04.2 `isDiracFrenkelSolution_iff_projected`: a curve with derivative `ψ'` on `[a, b]` is a
  Dirac–Frenkel solution iff `ψ' t = −i P_{T(ψ t)} H ψ t` for all `t ∈ [a, b]`.
* QD-04.3 `norm_conserved`: for self-adjoint `H`, along a solution with `ψ t ∈ T (ψ t)` the norm is
  constant: `‖ψ t‖ = ‖ψ a‖`.
* QD-04.4 `energy_conserved`: for self-adjoint `H` (finite dimension), along every solution the
  energy is constant: `⟪ψ t, H ψ t⟫ = ⟪ψ a, H ψ a⟫`.
* QD-04.5 `galerkin_mem_and_norm_conserved`: for a linear variational space `W` (finite dimension)
  and a solution starting in `W`, the state stays in `W` and its norm is constant (for self-adjoint
  `H`).
* QD-04.6 `isDiracFrenkelSolution_top_iff`: with the whole space as tangent space, a curve is a
  Dirac–Frenkel solution iff it solves the Schrödinger equation `ψ' t = −i H ψ t`.
* QD-04.7 `propagator_isDiracFrenkelSolution`: for a constant `H` and the QD-01 propagator `U` of
  `i U' = H U` on `[0, 1]` (`QM.Finite.IsPropagator` with `ε = 1`), the curve `s ↦ U s ψ₀` is a
  Dirac–Frenkel solution for the whole space.

**Not covered here.** Smooth manifolds, parametrizations `ψ(z)` and the equations of motion for the
parameters `ż` (and singular, redundant parametrizations); real (not complex) tangent spaces, where
Dirac–Frenkel may have no solution (QD-05.6); existence and uniqueness of solutions for a general
state-dependent `T` (a nonlinear ODE), and existence for the Galerkin case; time-dependent `H`;
infinite-dimensional Hilbert spaces and unbounded `H`. Time-dependent Hartree–Fock (QD-06) and
MCTDH (QD-07) are separate entries.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/QuantumDynamics/DiracFrenkel.lean` under the same names, and
`lake comparator` checks that they prove exactly these statements. Catalogue id QD-04
(propositions QD-04.1–QD-04.7).
-/

namespace Coelestis.QuantumDynamics

open scoped InnerProductSpace
open Set

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- **Dirac–Frenkel solution.** On the time interval `[a, b]`, the curve `ψ` with velocity `ψ'`
(its derivative within `[a, b]`) moves in the tangent spaces `T (ψ t)` and satisfies the
Dirac–Frenkel condition `⟪δψ, i ψ' t − H ψ t⟫ = 0` for every `δψ ∈ T (ψ t)`. -/
def IsDiracFrenkelSolution (T : V → Submodule ℂ V) (H : V →ₗ[ℂ] V) (a b : ℝ) (ψ ψ' : ℝ → V) :
    Prop :=
  ∀ t ∈ Icc a b, HasDerivWithinAt ψ (ψ' t) (Icc a b) t ∧ ψ' t ∈ T (ψ t) ∧
    DiracFrenkel ((T (ψ t)).restrictScalars ℝ) H (ψ t) (ψ' t)

/-- **QD-04.1. Dirac–Frenkel = projected Schrödinger velocity.** In finite dimension, for a complex
tangent space `T`, a velocity `v` lies in `T` and satisfies the Dirac–Frenkel condition iff
`v = −i P_T (H ψ)`. -/
theorem diracFrenkel_iff_eq_projection [FiniteDimensional ℂ V] (T : Submodule ℂ V)
    (H : V →ₗ[ℂ] V) (ψ v : V) :
    v ∈ T ∧ DiracFrenkel (T.restrictScalars ℝ) H ψ v ↔
      v = -(Complex.I • T.starProjection (H ψ)) := by
  sorry

/-- **QD-04.2. The Dirac–Frenkel equation of motion.** In finite dimension, a curve `ψ` with
derivative `ψ'` on `[a, b]` is a Dirac–Frenkel solution iff `ψ' t = −i P_{T(ψ t)} H ψ t` for every
`t ∈ [a, b]`. -/
theorem isDiracFrenkelSolution_iff_projected [FiniteDimensional ℂ V] (T : V → Submodule ℂ V)
    (H : V →ₗ[ℂ] V) {a b : ℝ} {ψ ψ' : ℝ → V}
    (hderiv : ∀ t ∈ Icc a b, HasDerivWithinAt ψ (ψ' t) (Icc a b) t) :
    IsDiracFrenkelSolution T H a b ψ ψ' ↔
      ∀ t ∈ Icc a b, ψ' t = -(Complex.I • (T (ψ t)).starProjection (H (ψ t))) := by
  sorry

/-- **QD-04.3. Norm conservation.** For self-adjoint `H`, along a Dirac–Frenkel solution whose
state lies in its own tangent space (`ψ t ∈ T (ψ t)`), the norm is constant. -/
theorem norm_conserved (T : V → Submodule ℂ V) {H : V →ₗ[ℂ] V} (hH : H.IsSymmetric) {a b : ℝ}
    {ψ ψ' : ℝ → V} (hsol : IsDiracFrenkelSolution T H a b ψ ψ')
    (hψT : ∀ t ∈ Icc a b, ψ t ∈ T (ψ t)) :
    ∀ t ∈ Icc a b, ‖ψ t‖ = ‖ψ a‖ := by
  sorry

/-- **QD-04.4. Energy conservation.** In finite dimension and for self-adjoint, time-independent
`H`, the energy `⟪ψ, H ψ⟫` is constant along every Dirac–Frenkel solution. -/
theorem energy_conserved [FiniteDimensional ℂ V] (T : V → Submodule ℂ V) {H : V →ₗ[ℂ] V}
    (hH : H.IsSymmetric) {a b : ℝ} {ψ ψ' : ℝ → V} (hsol : IsDiracFrenkelSolution T H a b ψ ψ') :
    ∀ t ∈ Icc a b, ⟪ψ t, H (ψ t)⟫_ℂ = ⟪ψ a, H (ψ a)⟫_ℂ := by
  sorry

/-- **QD-04.5. Linear (Galerkin) variational space.** In finite dimension, for a fixed complex
subspace `W` used as the tangent space everywhere, a Dirac–Frenkel solution that starts in `W`
stays in `W`, and for self-adjoint `H` its norm is constant. -/
theorem galerkin_mem_and_norm_conserved [FiniteDimensional ℂ V] (W : Submodule ℂ V)
    {H : V →ₗ[ℂ] V} (hH : H.IsSymmetric) {a b : ℝ} {ψ ψ' : ℝ → V}
    (hsol : IsDiracFrenkelSolution (fun _ => W) H a b ψ ψ') (h0 : ψ a ∈ W) :
    ∀ t ∈ Icc a b, ψ t ∈ W ∧ ‖ψ t‖ = ‖ψ a‖ := by
  sorry

/-- **QD-04.6. Full tangent space: the Schrödinger equation.** When the tangent space is the whole
space, a curve with derivative `ψ'` on `[a, b]` is a Dirac–Frenkel solution iff it solves the
Schrödinger equation `ψ' t = −i H ψ t`. -/
theorem isDiracFrenkelSolution_top_iff (H : V →ₗ[ℂ] V) {a b : ℝ} {ψ ψ' : ℝ → V}
    (hderiv : ∀ t ∈ Icc a b, HasDerivWithinAt ψ (ψ' t) (Icc a b) t) :
    IsDiracFrenkelSolution (fun _ => ⊤) H a b ψ ψ' ↔
      ∀ t ∈ Icc a b, ψ' t = -(Complex.I • H (ψ t)) := by
  sorry

/-- **QD-04.7. The QD-01 propagator gives Dirac–Frenkel solutions.** In finite dimension, if `U` is
the propagator of `i U' = H U` on `[0, 1]` for a constant `H` (`QM.Finite.IsPropagator` with
`ε = 1`), then `s ↦ U s ψ₀` is a Dirac–Frenkel solution on `[0, 1]` for the whole space as tangent
space, with velocity `−i H (U s ψ₀)`. -/
theorem propagator_isDiracFrenkelSolution [FiniteDimensional ℂ V] (H : V →L[ℂ] V)
    {U : ℝ → V →L[ℂ] V} (hU : QM.Finite.IsPropagator (fun _ => H) 1 U) (ψ₀ : V) :
    IsDiracFrenkelSolution (fun _ => ⊤) (H : V →ₗ[ℂ] V) 0 1 (fun s => U s ψ₀)
      (fun s => -(Complex.I • H (U s ψ₀))) := by
  sorry

end Coelestis.QuantumDynamics
