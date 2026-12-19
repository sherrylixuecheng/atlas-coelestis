import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# CM-08 · Hamilton–Jacobi equation and Jacobi's theorem on complete integrals (statement)

**Setting (finite-dimensional, time-dependent).** Positions `q`, momenta `p` and parameters `α`
all live in `ℝⁿ` (`Fin n → ℝ`). A Hamiltonian is any function `H(q, p, t)`; a generating function
is any function `S(q, α, t)`. Partial derivatives are Fréchet derivatives along coordinate
directions, `(∇_q S)ᵢ = D(S(·, α, t))(q) eᵢ` (`gradFst`), `(∇_α S)ⱼ = D(S(q, ·, t))(α) eⱼ`
(`gradSnd`), `∂S/∂t` (`timeDeriv`). The same `gradFst`/`gradSnd` applied to `H` give `∂H/∂q` and
`∂H/∂p`. The mixed Hessian is the `n × n` matrix `(∂²S/∂qᵢ∂αⱼ)` (`mixedHessian`).

**Hamilton–Jacobi equation.** `∂S/∂t (q, α, t) + H(q, ∇_q S(q, α, t), t) = 0`.

**Complete integral** (`IsCompleteIntegral H S`): `S` is jointly `C²` in `(q, α, t)`, solves the
Hamilton–Jacobi equation for every `q`, `α`, `t`, and its mixed Hessian `∂²S/∂q∂α` is invertible
everywhere (determinant `≠ 0`).

**Results.**
1. `hamiltonJacobi_action` (the action companion): if `S(·, α, ·)` is differentiable and solves the
   Hamilton–Jacobi equation for one fixed `α`, then along *any* differentiable curve `q(t)`, with
   `p(t) := ∇_q S(q(t), α, t)`,
   `d/dt S(q(t), α, t) = p(t) · q̇(t) − H(q(t), p(t), t)`.
   Along trajectories of result 2, `p · q̇ − H` is the phase-space action density. Thus, on any
   interval from `t₀` to `t`, `S(q(t), α, t) − S(q(t₀), α, t₀)` is the corresponding action integral;
   identifying `S` itself with the action requires a chosen reference value.
2. `jacobi_hamilton` (Jacobi's theorem): let `S` be a complete integral and `H` differentiable
   (jointly in `(q, p, t)`). If `q(t)` is a differentiable curve along which
   `∇_α S(q(t), α, t) = β` is constant, then `q(t)` together with
   `p(t) := ∇_q S(q(t), α, t)` solves Hamilton's equations
   `q̇ = ∂H/∂p (q, p, t)`, `ṗ = −∂H/∂q (q, p, t)` at every time.

**Assumptions (explicit).** Joint `C²` regularity of `S`, joint differentiability of `H` (weaker
than the usual `C¹`/`C²`), the invertibility of the mixed Hessian and the existence of the curve
`q(t)` are hypotheses. The curve is required to be defined and differentiable for all real `t`.

**Not covered.** The construction of `q(t)` from `(α, β)` by the implicit function theorem
(here the existence of the curve is a hypothesis; invertibility of the mixed Hessian is what makes
it exist locally); existence of complete integrals for general Hamiltonians; local versions on open subsets of phase space;
separation of variables; canonical transformations and the symplectic/manifold formulation;
Hamilton's characteristic function for autonomous systems; the converse statement that every
solution of Hamilton's equations arises this way.

**Proof sketch.** Differentiate the Hamilton–Jacobi equation in `αⱼ` and in `qₖ` (chain rule) and
differentiate `∇_α S` and `∇_q S` along the curve. Symmetry of second derivatives (Schwarz, `S`
is `C²`) turns the first pair into `Σᵢ (q̇ − ∂H/∂p)ᵢ ∂²S/∂qᵢ∂αⱼ = 0`, so `q̇ = ∂H/∂p` by the
invertibility of the mixed Hessian; the second pair then gives `ṗ = −∂H/∂q`.

Catalogue: CM-08.
-/

namespace Coelestis.ClassicalMechanics

open Matrix

variable {n : ℕ}

/-- Coordinate gradient in the first vector slot: `(∇₁F)ᵢ (x, y, t) = D(F(·, y, t))(x) eᵢ`.
For `S(q, α, t)` this is `∇_q S`; for `H(q, p, t)` it is `∂H/∂q`. -/
noncomputable def gradFst (F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ) (x y : Fin n → ℝ) (t : ℝ) :
    Fin n → ℝ :=
  fun i => fderiv ℝ (fun x' => F x' y t) x (Pi.single i 1)

/-- Coordinate gradient in the second vector slot: `(∇₂F)ⱼ (x, y, t) = D(F(x, ·, t))(y) eⱼ`.
For `S(q, α, t)` this is `∇_α S`; for `H(q, p, t)` it is `∂H/∂p`. -/
noncomputable def gradSnd (F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ) (x y : Fin n → ℝ) (t : ℝ) :
    Fin n → ℝ :=
  fun j => fderiv ℝ (fun y' => F x y' t) y (Pi.single j 1)

/-- Partial time derivative `∂F/∂t (x, y, t)`. -/
noncomputable def timeDeriv (F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ) (x y : Fin n → ℝ) (t : ℝ) :
    ℝ :=
  deriv (fun t' => F x y t') t

/-- The mixed Hessian `(∂²S/∂qᵢ∂αⱼ)ᵢⱼ`: entry `(i, j)` is the derivative in `αⱼ` of `∂S/∂qᵢ`. -/
noncomputable def mixedHessian (S : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ) (q α : Fin n → ℝ)
    (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => fderiv ℝ (fun α' => gradFst S q α' t i) α (Pi.single j 1)

/-- `S(q, α, t)` is a **complete integral** of the Hamilton–Jacobi equation for `H(q, p, t)`:
`S` is jointly `C²`, satisfies `∂S/∂t + H(q, ∇_q S, t) = 0` for every `q`, `α`, `t`, and its mixed
Hessian `∂²S/∂q∂α` is invertible everywhere. -/
structure IsCompleteIntegral (H S : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ 2 (fun x : (Fin n → ℝ) × (Fin n → ℝ) × ℝ => S x.1 x.2.1 x.2.2)
  hamiltonJacobi : ∀ q α t, timeDeriv S q α t + H q (gradFst S q α t) t = 0
  det_mixedHessian_ne_zero : ∀ q α t, (mixedHessian S q α t).det ≠ 0

/-- **The action along a curve.** If `S(·, α, ·)` is differentiable and solves the Hamilton–Jacobi
equation for the fixed parameter `α`, then along any curve `q(t)` with velocity `v(t)`, and with
`p(t) = ∇_q S(q(t), α, t)`, the rate of change of `S` is `p · q̇ − H(q, p, t)`. -/
theorem hamiltonJacobi_action (H S : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ) (α : Fin n → ℝ)
    (hS : Differentiable ℝ (fun x : (Fin n → ℝ) × ℝ => S x.1 α x.2))
    (hHJ : ∀ q t, timeDeriv S q α t + H q (gradFst S q α t) t = 0)
    (q v : ℝ → Fin n → ℝ) (hq : ∀ t, HasDerivAt q (v t) t) (t : ℝ) :
    HasDerivAt (fun s => S (q s) α s)
      (gradFst S (q t) α t ⬝ᵥ v t - H (q t) (gradFst S (q t) α t) t) t := by
  sorry

/-- **Jacobi's theorem (CM-08).** Let `S` be a complete integral of the Hamilton–Jacobi equation
for a differentiable Hamiltonian `H`. If a differentiable curve `q(t)` keeps
`∇_α S(q(t), α, t) = β` constant, then `(q(t), p(t))` with `p(t) = ∇_q S(q(t), α, t)` solves
Hamilton's equations `q̇ = ∂H/∂p`, `ṗ = −∂H/∂q` at every time. -/
theorem jacobi_hamilton {H S : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ}
    (hCI : IsCompleteIntegral H S)
    (hH : Differentiable ℝ (fun x : (Fin n → ℝ) × (Fin n → ℝ) × ℝ => H x.1 x.2.1 x.2.2))
    (α β : Fin n → ℝ) (q : ℝ → Fin n → ℝ) (hq : Differentiable ℝ q)
    (hβ : ∀ t, gradSnd S (q t) α t = β) (t : ℝ) :
    HasDerivAt q (gradSnd H (q t) (gradFst S (q t) α t) t) t ∧
      HasDerivAt (fun s => gradFst S (q s) α s)
        (-gradFst H (q t) (gradFst S (q t) α t) t) t := by
  sorry

/-- Free-particle Hamiltonian `p · p / (2m)`. -/
noncomputable def freeH (m : ℝ) (_q p : Fin n → ℝ) (_t : ℝ) : ℝ := (p ⬝ᵥ p) / (2 * m)

/-- Free-particle complete integral `α · q − (α · α) t / (2m)`. -/
noncomputable def freeS (m : ℝ) (q α : Fin n → ℝ) (t : ℝ) : ℝ :=
  α ⬝ᵥ q - (α ⬝ᵥ α) * t / (2 * m)

theorem freeS_isCompleteIntegral {m : ℝ} (hm : 0 < m) :
    IsCompleteIntegral (freeH m) (freeS (n := n) m) := by
  sorry

theorem free_jacobi_straight_line {m : ℝ} (hm : 0 < m) (α β : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => β + (s / m) • α) ((1 / m) • α) t ∧
      HasDerivAt (fun s : ℝ => gradFst (freeS m) (β + (s / m) • α) α s) 0 t := by
  sorry

theorem free_action_rate {m : ℝ} (hm : 0 < m) (α β : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => freeS m (β + (s / m) • α) α s) ((α ⬝ᵥ α) / (2 * m)) t := by
  sorry

end Coelestis.ClassicalMechanics
