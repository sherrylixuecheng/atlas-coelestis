import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-!
# MD-16 · Algebraic SHAKE and RATTLE relations

This file proves algebraic consequences of fixed-inverse-mass kick–drift–kick equations with
position constraints `g q = 0`, a separately supplied normal field, and a separately supplied
force field `gradU`. For nonzero `h`, these are the usual RATTLE equations for a separable
Hamiltonian when `invMass` is the inverse of a fixed positive-definite mass and the supplied
fields are the constraint and potential gradients. The coefficients `lam` and `μ` absorb `h / 2`
from the force multipliers. These identifications are not imposed; at `h = 0` the relation can
still admit nonzero impulses. A
`RattleStep` already assumes a solution whose initial and terminal position and velocity
constraints hold, so no multiplier existence, uniqueness, or iterative projection result is
proved. `RattleVariation` is likewise a relation specified by linear equations, not a derivative
of a constructed solution branch. Under its stated self-adjointness and tangency assumptions,
the canonical pairing is preserved algebraically.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalDynamics

open scoped InnerProductSpace

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

/-- Normal impulse assembled from the supplied normal directions. -/
def rattleImpulse (normal : ι → E) (lam : ι → ℝ) : E :=
  ∑ i, lam i • normal i

/-- Position and supplied-normal velocity constraints for a separable Hamiltonian. -/
def rattleConsistent (g : E → ι → ℝ) (normal : E → ι → E)
    (invMass : E →ₗ[ℝ] E) (q p : E) : Prop :=
  g q = 0 ∧ ∀ i, ⟪normal q i, invMass p⟫_ℝ = 0

/-- A solution of the kick–drift–kick equations with endpoint constraints already satisfied.
The normal field and force field are supplied independently of `g` and a potential; neither
identification with a gradient is part of this structure. -/
structure RattleStep (g : E → ι → ℝ) (normal : E → ι → E)
    (invMass : E →ₗ[ℝ] E) (gradU : E → E) (h : ℝ)
    (q p pm Q P : E) (lam μ : ι → ℝ) : Prop where
  initial : rattleConsistent g normal invMass q p
  kick₀ : pm = p - ((h / 2) • gradU q + rattleImpulse (normal q) lam)
  drift : Q = q + h • invMass pm
  kick₁ : P = pm - ((h / 2) • gradU Q + rattleImpulse (normal Q) μ)
  terminal : rattleConsistent g normal invMass Q P

/-- Momentum reversal exchanges the endpoint impulses and negates the half-step momentum. -/
theorem rattle_reverse {g : E → ι → ℝ} {normal : E → ι → E}
    {invMass : E →ₗ[ℝ] E} {gradU : E → E} {h : ℝ} {q p pm Q P : E} {lam μ : ι → ℝ}
    (step : RattleStep g normal invMass gradU h q p pm Q P lam μ) :
    RattleStep g normal invMass gradU h Q (-P) (-pm) q (-p) μ lam := by
  refine ⟨⟨step.terminal.1, fun i => ?_⟩, ?_, ?_, ?_, ⟨step.initial.1, fun i => ?_⟩⟩
  · simp [step.terminal.2 i]
  · rw [step.kick₁]
    abel
  · rw [step.drift]
    simp
  · rw [step.kick₀]
    abel
  · simp [step.initial.2 i]

/-- Adjacent RATTLE steps give the SHAKE recursion with the two impulses at
the shared position added, and preserve the next position constraint. -/
theorem rattle_positions_shake {g : E → ι → ℝ} {normal : E → ι → E}
    {invMass : E →ₗ[ℝ] E} {gradU : E → E} {h : ℝ}
    {q₀ p₀ pm₀ q₁ p₁ pm₁ q₂ p₂ : E} {lam₀ μ₀ lam₁ μ₁ : ι → ℝ}
    (step₀ : RattleStep g normal invMass gradU h q₀ p₀ pm₀ q₁ p₁ lam₀ μ₀)
    (step₁ : RattleStep g normal invMass gradU h q₁ p₁ pm₁ q₂ p₂ lam₁ μ₁) :
    q₂ - q₁ - (q₁ - q₀) =
      -(h • invMass (h • gradU q₁ + rattleImpulse (normal q₁) (μ₀ + lam₁))) ∧
    g q₂ = 0 := by
  have halfMom : pm₁ = pm₀ -
      (h • gradU q₁ + rattleImpulse (normal q₁) (μ₀ + lam₁)) := by
    rw [step₁.kick₀, step₀.kick₁]
    simp only [rattleImpulse, Pi.add_apply, add_smul, Finset.sum_add_distrib]
    module
  refine ⟨?_, step₁.terminal.1⟩
  have nextDisplacement : q₂ - q₁ = h • invMass pm₁ := by rw [step₁.drift]; abel
  have prevDisplacement : q₁ - q₀ = h • invMass pm₀ := by rw [step₀.drift]; abel
  rw [nextDisplacement, prevDisplacement, halfMom, map_sub, smul_sub]
  abel

/-- Canonical alternating form on two position–momentum variations. -/
def rattleCanonical (u v : E × E) : ℝ :=
  ⟪u.1, v.2⟫_ℝ - ⟪v.1, u.2⟫_ℝ

/-- A linear relation with the form of a linearized RATTLE step. In an actual differentiated
method, each H models the step-weighted potential Hessian plus multiplier-weighted constraint
Hessians; no connection to a nonlinear solution branch is imposed here. -/
structure RattleVariation (normal₀ normal₁ : ι → E)
    (H₀ H₁ invMass : E →ₗ[ℝ] E) (h : ℝ)
    (dq dp dpm dQ dP : E) (dLam dμ : ι → ℝ) : Prop where
  tangent₀ : ∀ i, ⟪normal₀ i, dq⟫_ℝ = 0
  kick₀ : dpm = dp - (H₀ dq + rattleImpulse normal₀ dLam)
  drift : dQ = dq + h • invMass dpm
  kick₁ : dP = dpm - (H₁ dQ + rattleImpulse normal₁ dμ)
  tangent₁ : ∀ i, ⟪normal₁ i, dQ⟫_ℝ = 0

/-- The canonical pairing is preserved on two variations satisfying the specified linear
relations when the inverse mass and endpoint H operators are self-adjoint. This is the
algebraic preservation identity; identifying these relations with the derivative of an
actual constrained RATTLE map requires additional hypotheses. -/
theorem rattle_linearized_symplectic {normal₀ normal₁ : ι → E}
    {H₀ H₁ invMass : E →ₗ[ℝ] E} {h : ℝ}
    (massSymm : ∀ x y, ⟪x, invMass y⟫_ℝ = ⟪y, invMass x⟫_ℝ)
    (kick₀Symm : ∀ x y, ⟪x, H₀ y⟫_ℝ = ⟪y, H₀ x⟫_ℝ)
    (kick₁Symm : ∀ x y, ⟪x, H₁ y⟫_ℝ = ⟪y, H₁ x⟫_ℝ)
    {dq dp dpm dQ dP eq ep epm eQ eP : E} {dLam dμ eLam eμ : ι → ℝ}
    (d : RattleVariation normal₀ normal₁ H₀ H₁ invMass h dq dp dpm dQ dP dLam dμ)
    (e : RattleVariation normal₀ normal₁ H₀ H₁ invMass h eq ep epm eQ eP eLam eμ) :
    rattleCanonical (dQ, dP) (eQ, eP) = rattleCanonical (dq, dp) (eq, ep) := by
  have orthogonal (normal : ι → E) (x : E)
      (ht : ∀ i, ⟪normal i, x⟫_ℝ = 0) (l : ι → ℝ) :
      ⟪x, rattleImpulse normal l⟫_ℝ = 0 := by
    classical
    rw [real_inner_comm (rattleImpulse normal l) x]
    simp [rattleImpulse, sum_inner, real_inner_smul_left, ht]
  have kick (normal : ι → E) (H : E →ₗ[ℝ] E)
      (symm : ∀ x y, ⟪x, H y⟫_ℝ = ⟪y, H x⟫_ℝ)
      (x a y b : E) (l m : ι → ℝ)
      (tx : ∀ i, ⟪normal i, x⟫_ℝ = 0) (ty : ∀ i, ⟪normal i, y⟫_ℝ = 0) :
      rattleCanonical (x, a - (H x + rattleImpulse normal l))
          (y, b - (H y + rattleImpulse normal m)) = rattleCanonical (x, a) (y, b) := by
    simp only [rattleCanonical, inner_sub_right, inner_add_right,
      orthogonal _ _ tx, orthogonal _ _ ty, add_zero, symm x y]
    ring
  calc
    rattleCanonical (dQ, dP) (eQ, eP) = rattleCanonical (dQ, dpm) (eQ, epm) := by
      rw [d.kick₁, e.kick₁]
      exact kick normal₁ H₁ kick₁Symm dQ dpm eQ epm dμ eμ d.tangent₁ e.tangent₁
    _ = rattleCanonical (dq, dpm) (eq, epm) := by
      rw [d.drift, e.drift]
      simp only [rattleCanonical, inner_add_left, real_inner_smul_left,
        real_inner_comm epm (invMass dpm), real_inner_comm dpm (invMass epm),
        massSymm epm dpm]
      ring
    _ = rattleCanonical (dq, dp) (eq, ep) := by
      rw [d.kick₀, e.kick₀]
      exact kick normal₀ H₀ kick₀Symm dq dp eq ep dLam eLam d.tangent₀ e.tangent₀

end Coelestis.ClassicalDynamics
