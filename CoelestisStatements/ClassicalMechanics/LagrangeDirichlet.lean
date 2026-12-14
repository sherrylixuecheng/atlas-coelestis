import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# CM-09 · Lagrange–Dirichlet stability theorem (statement)

**Theory.** A particle of mass `m > 0` moves in configuration space `ℝⁿ`
(`EuclideanSpace ℝ (Fin n)`, Euclidean norm) under a conservative force `−∇U` with potential
`U : ℝⁿ → ℝ`. In phase-space form the equation of motion `m q̈ = −∇U(q)` reads
`q̇ = p / m`, `ṗ = −∇U(q)` (`IsNewtonSolution`); the energy is
`H(q, p) = |p|² / (2m) + U(q)` (`mechanicalEnergy`).

**Results.**
1. `isNewtonSolution_of_newton`: a curve `q` with velocity `v = q̇` satisfying Newton's law
   `d/dt (m v) = −∇U(q)` gives a phase-space solution with momentum `p = m v` (for `m ≠ 0`).
2. `mechanicalEnergy_conserved`: along every solution, `H(q(t), p(t)) = H(q(0), p(0))` for all
   `t` (conservation of energy; proved, not assumed).
3. `exists_energy_gap`: if `U` is continuous with a strict local minimum at `q₀`, there is
   `r > 0` such that on every sphere `|q − q₀| = ρ` with `0 < ρ < r` the potential exceeds
   `U(q₀)` by a uniform gap `α > 0` (compactness of the sphere in finite dimension).
4. `lagrangeDirichlet_stable` (Lagrange–Dirichlet theorem): if `U` is differentiable with a strict
   local minimum at `q₀`, then the equilibrium `(q₀, 0)` is Lyapunov stable: for every `ε > 0`
   there is `δ > 0` such that every solution with `|q(0) − q₀| + |p(0)| < δ` satisfies
   `|q(t) − q₀| + |p(t)| < ε` for all `t ≥ 0`. `δ` depends only on `ε`, not on the solution.

**Assumptions (explicit).** `U` is differentiable on all of `ℝⁿ` (the catalogue asks for `C¹`;
differentiability suffices and is weaker). The strict local minimum is
`∀ᶠ x in 𝓝[≠] q₀, U q₀ < U x`: `U(x) > U(q₀)` for all `x ≠ q₀` near `q₀`. Solutions are
differentiable curves defined for all real times; their existence is a hypothesis of the
theorem (any solution that exists is covered), not something proved here.

**Not covered.** Existence or uniqueness of solutions (no Picard–Lindelöf; `∇U` need not be
Lipschitz); asymptotic stability (false for conservative systems) and the converse (instability
at a non-minimum, Lyapunov–Chetaev); position-dependent mass matrices `½ q̇ᵀ M(q) q̇` and
holonomically constrained systems in generalised coordinates (CM-04 supplies Lagrange's
equations but is not used: the theorem is stated directly for Newton's law in ℝⁿ); several
particles with different masses (these reduce to this form after mass-weighting coordinates,
which is not formalised); manifolds; degenerate (non-strict) minima.

**Proof sketch.** Energy: `d/dt H = ⟨p, ṗ⟩ / m + DU(q) q̇ = −⟨p, ∇U⟩ / m + ⟨∇U, p⟩ / m = 0`.
Stability: take `ρ ≤ ε/2` inside the strict-minimum ball and the gap `α` on the sphere of radius
`ρ`; choose `δ` so that the initial energy is below `U(q₀) + β`, `β = min(α, (ε/2)² / (2m))`.
If `|q(t) − q₀|` reached `ρ`, by the intermediate value theorem some `s ∈ [0, t]` has
`|q(s) − q₀| = ρ`, so `H ≥ U(q(s)) ≥ U(q₀) + α`, contradicting conservation. Inside the ball
`U(q(t)) ≥ U(q₀)`, so `|p(t)|² / (2m) < β` gives `|p(t)| < ε/2`.

Reused: Mathlib only (`EuclideanSpace`, `gradient`, `HasDerivAt.norm_sq`,
`IsCompact.exists_isMinOn`, `isCompact_sphere`, `intermediate_value_Icc`,
`is_const_of_deriv_eq_zero`). The vendored lean-mechanics subset (Noether, Hamiltonian,
SmallOscillations, …) contains no Lagrange–Dirichlet theorem (SmallOscillations only proves
`ω² > 0` for a positive-definite stiffness matrix in the linearised system); the upstream
lean-mechanics module listed in the census is not vendored. CM-07's `naturalHamiltonian` uses
`Fin n → ℝ` with dot products, so the Euclidean-norm form is stated here directly.

Catalogue: CM-09.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
-/

open scoped InnerProductSpace Topology

namespace Coelestis.ClassicalMechanics

variable {n : ℕ}

/-- Mechanical energy `H(q, p) = |p|² / (2m) + U(q)` of a particle of mass `m` at position `x`
with momentum `p`. -/
noncomputable def mechanicalEnergy (m : ℝ) (U : EuclideanSpace ℝ (Fin n) → ℝ)
    (x p : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖p‖ ^ 2 / (2 * m) + U x

/-- `(q, p)` solves Newton's equation `m q̈ = −∇U(q)` in phase-space form:
`q̇ = p / m` and `ṗ = −∇U(q)` at every time `t`. -/
def IsNewtonSolution (m : ℝ) (U : EuclideanSpace ℝ (Fin n) → ℝ)
    (q p : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ t, HasDerivAt q ((1 / m) • p t) t ∧ HasDerivAt p (-gradient U (q t)) t

/-- Newton's law `d/dt (m q̇) = −∇U(q)` for a curve `q` with velocity `v` gives a phase-space
solution with momentum `p = m v`. -/
theorem isNewtonSolution_of_newton {m : ℝ} (hm : m ≠ 0) {U : EuclideanSpace ℝ (Fin n) → ℝ}
    {q v : ℝ → EuclideanSpace ℝ (Fin n)} (hq : ∀ t, HasDerivAt q (v t) t)
    (hv : ∀ t, HasDerivAt (fun s => m • v s) (-gradient U (q t)) t) :
    IsNewtonSolution m U q (fun t => m • v t) := by
  sorry

/-- Conservation of energy along every solution. -/
theorem mechanicalEnergy_conserved {m : ℝ} {U : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : Differentiable ℝ U) {q p : ℝ → EuclideanSpace ℝ (Fin n)}
    (hsol : IsNewtonSolution m U q p) (t : ℝ) :
    mechanicalEnergy m U (q t) (p t) = mechanicalEnergy m U (q 0) (p 0) := by
  sorry

/-- Energy gap: near a strict local minimum, `U` exceeds `U(q₀)` by a uniform `α > 0` on every
small sphere around `q₀`. -/
theorem exists_energy_gap {U : EuclideanSpace ℝ (Fin n) → ℝ} (hU : Continuous U)
    {q₀ : EuclideanSpace ℝ (Fin n)} (hmin : ∀ᶠ x in 𝓝[≠] q₀, U q₀ < U x) :
    ∃ r > 0, ∀ ρ, 0 < ρ → ρ < r → ∃ α > 0, ∀ x, dist x q₀ = ρ → U q₀ + α ≤ U x := by
  sorry

/-- **Lagrange–Dirichlet theorem.** A strict local minimum `q₀` of the potential is a Lyapunov
stable equilibrium: small initial displacement and momentum stay small for all `t ≥ 0`. -/
theorem lagrangeDirichlet_stable {m : ℝ} (hm : 0 < m) {U : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : Differentiable ℝ U) {q₀ : EuclideanSpace ℝ (Fin n)}
    (hmin : ∀ᶠ x in 𝓝[≠] q₀, U q₀ < U x) :
    ∀ ε > 0, ∃ δ > 0, ∀ q p : ℝ → EuclideanSpace ℝ (Fin n), IsNewtonSolution m U q p →
      ‖q 0 - q₀‖ + ‖p 0‖ < δ → ∀ t, 0 ≤ t → ‖q t - q₀‖ + ‖p t‖ < ε := by
  sorry

end Coelestis.ClassicalMechanics
