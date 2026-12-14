import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# CM-04 · Lagrange's equations from d'Alembert's principle (holonomic constraints) (statement)

**Theory.** `N` point particles with masses `mᵢ` move in physical space `ℝ³`
(`EuclideanSpace ℝ (Fin 3)`). Holonomic (possibly time-dependent) constraints are described by a
parametrisation of the allowed configurations by `k` generalised coordinates,
`rᵢ = rᵢ(q, t)` with `q ∈ ℝᵏ` (`Fin k → ℝ`). Along a motion `q(t)` the particle positions are
`rᵢ(q(t), t)`.

* Velocity as a function of `(q, q̇, t)`: `ṙᵢ(q, q̇, t) = Σⱼ (∂rᵢ/∂qⱼ) q̇ⱼ + ∂rᵢ/∂t`
  (`constrainedVelocity`, written with the Fréchet derivative in `q` applied to `q̇`).
* Kinetic energy `T(q, q̇, t) = ½ Σᵢ mᵢ |ṙᵢ(q, q̇, t)|²` (`constrainedKineticEnergy`).
* Generalised force `Qⱼ = Σᵢ Fᵢ · ∂rᵢ/∂qⱼ` (`generalizedForce`).
* d'Alembert's principle (`DAlembertPrinciple`): the applied forces minus the inertial forces do
  no work in any virtual displacement compatible with the constraints at fixed time,
  `Σᵢ (Fᵢ − mᵢ r̈ᵢ) · ∂rᵢ/∂qⱼ = 0` for every `j`; equivalently (`dAlembert_iff_virtualWork`)
  `Σᵢ (Fᵢ − mᵢ r̈ᵢ) · δrᵢ = 0` for every `δrᵢ = (∂rᵢ/∂q) δq`.
* Lagrange's equations (`LagrangeEquations`): `d/dt ∂T/∂q̇ⱼ − ∂T/∂qⱼ = Qⱼ` for every `j`.

**Results.**
1. The true velocity `d/dt rᵢ(q(t), t)` is `ṙᵢ(q(t), q̇(t), t)` (`hasDerivAt_position`).
2. The two classical lemmas: `∂ṙᵢ/∂q̇ⱼ = ∂rᵢ/∂qⱼ` (`partialQDot_constrainedVelocity`, no hypotheses:
   `ṙ` is affine in `q̇` by definition) and `d/dt (∂rᵢ/∂qⱼ) = ∂ṙᵢ/∂qⱼ`
   (`hasDerivAt_constraintTangent`, from the symmetry of second derivatives of a `C²` map).
3. The key identity `d/dt ∂T/∂q̇ⱼ − ∂T/∂qⱼ = Σᵢ mᵢ r̈ᵢ · ∂rᵢ/∂qⱼ` (`lagrange_lhs_eq_inertia`),
   hence d'Alembert's principle holds at time `t` iff Lagrange's equations hold at `t`
   (`dAlembert_iff_lagrange`).
4. For potential forces `Fᵢ = −∇ᵢ V(r, t)` (`particleGradient`: gradient in the `i`-th particle's
   position), `Qⱼ = −∂/∂qⱼ V(r(q, t), t)` (`generalizedForce_potential`), and Lagrange's equations
   are the Euler–Lagrange equations `d/dt ∂L/∂q̇ⱼ = ∂L/∂qⱼ` of `L = T − V(r(q, t), t)`
   (`lagrange_iff_eulerLagrange`, `dAlembert_iff_eulerLagrange`).

**Regularity hypotheses (explicit).** Each map `(q, t) ↦ rᵢ(q, t)` on `ℝᵏ × ℝ` is `C²`
(`ContDiff ℝ 2`); the motion `t ↦ q(t)` is `C²`; for the potential case, `x ↦ V(x, t)` is
differentiable at the configuration `r(q(t), t)`. Lemma 1 needs only differentiability at the point.
Masses are arbitrary reals: positivity is not needed for these identities. All equations are
pointwise in time; "for all `t`" versions follow by quantifying.
Partial derivatives in generalised coordinates are Fréchet derivatives along coordinate directions,
`∂f/∂qⱼ = D_q f · eⱼ` (`partialQ`, `partialQDot`); `d/dt` is `deriv` along the motion and the
acceleration is `r̈ᵢ = deriv (deriv (s ↦ rᵢ(q(s), s)))`.

**Not covered.** That the `∂rᵢ/∂qⱼ` span the tangent space of the constraint manifold (the
parametrisation is not assumed to be an immersion; d'Alembert's principle is stated for the
virtual displacements it generates, which is the textbook form); constraint manifolds given
implicitly by equations `f(r, t) = 0`, or covered by several charts; nonholonomic constraints and
Lagrange multipliers; velocity-dependent (generalised) potentials such as the Lorentz force;
existence and uniqueness of motions; the variational principle (Hamilton's principle is CM-06).

**Proof sketch.** Write `R(q, t) = r(q, t)` and `DR` for its derivative on `ℝᵏ × ℝ`; then
`ṙ = DR(q, t)(q̇, 1)` and `∂r/∂qⱼ = DR(q, t)(eⱼ, 0)`. Differentiating `t ↦ DR(q(t), t)(eⱼ, 0)` gives
`D²R((q̇, 1), (eⱼ, 0))`, while `∂ṙ/∂qⱼ = D²R((eⱼ, 0), (q̇, 1))`; these agree because `D²R` is
symmetric for `C²` maps. With `∂T/∂q̇ⱼ = Σ mᵢ ṙᵢ · ∂rᵢ/∂qⱼ` and `∂T/∂qⱼ = Σ mᵢ ṙᵢ · ∂ṙᵢ/∂qⱼ` the
product rule gives the key identity. For potential forces, the chain rule for `V(r(q, t), t)`
splits into the particle gradients.

Reused: Mathlib (`fderiv`, `deriv`, `ContDiff`, `IsSymmSndFDerivAt` via
`ContDiffAt.isSymmSndFDerivAt`, `gradient`, `EuclideanSpace`). No vendored library contains this
derivation (physlib `ClassicalMechanics` has the Euler–Lagrange operator and worked constrained
systems such as pendulums, but not d'Alembert's principle; lean-mechanics has none).

Catalogue: CM-04.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
-/

open scoped InnerProductSpace

namespace Coelestis.ClassicalMechanics

variable {N k : ℕ}

/-- `∂rᵢ/∂qⱼ (q, t)`: the derivative of particle `i`'s position along generalised coordinate `j` at
fixed time. These span the virtual displacements compatible with the constraints. -/
noncomputable def constraintTangent (r : Fin N → (Fin k → ℝ) → ℝ → EuclideanSpace ℝ (Fin 3))
    (i : Fin N) (q : Fin k → ℝ) (t : ℝ) (j : Fin k) : EuclideanSpace ℝ (Fin 3) :=
  fderiv ℝ (fun q' => r i q' t) q (Pi.single j 1)

/-- Velocity of particle `i` as a function of `(q, q̇, t)`:
`ṙᵢ = (∂rᵢ/∂q) q̇ + ∂rᵢ/∂t = Σⱼ (∂rᵢ/∂qⱼ) q̇ⱼ + ∂rᵢ/∂t`. -/
noncomputable def constrainedVelocity (r : Fin N → (Fin k → ℝ) → ℝ → EuclideanSpace ℝ (Fin 3))
    (i : Fin N) (q qdot : Fin k → ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  fderiv ℝ (fun q' => r i q' t) q qdot + deriv (fun t' => r i q t') t

section partials

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- `∂f/∂qⱼ (q, q̇, t)` for a function `f(q, q̇, t)` of generalised coordinates, velocities and
time. -/
noncomputable def partialQ (f : (Fin k → ℝ) → (Fin k → ℝ) → ℝ → X) (q qdot : Fin k → ℝ) (t : ℝ)
    (j : Fin k) : X :=
  fderiv ℝ (fun q' => f q' qdot t) q (Pi.single j 1)

/-- `∂f/∂q̇ⱼ (q, q̇, t)` for a function `f(q, q̇, t)`. -/
noncomputable def partialQDot (f : (Fin k → ℝ) → (Fin k → ℝ) → ℝ → X) (q qdot : Fin k → ℝ)
    (t : ℝ) (j : Fin k) : X :=
  fderiv ℝ (fun qdot' => f q qdot' t) qdot (Pi.single j 1)

end partials

/-- Kinetic energy in generalised coordinates, `T(q, q̇, t) = ½ Σᵢ mᵢ |ṙᵢ(q, q̇, t)|²`. -/
noncomputable def constrainedKineticEnergy (m : Fin N → ℝ)
    (r : Fin N → (Fin k → ℝ) → ℝ → EuclideanSpace ℝ (Fin 3)) (q qdot : Fin k → ℝ) (t : ℝ) : ℝ :=
  (1 / 2) * ∑ i, m i * ‖constrainedVelocity r i q qdot t‖ ^ 2

/-- Generalised force `Qⱼ = Σᵢ Fᵢ · ∂rᵢ/∂qⱼ` of applied forces `Fᵢ` at configuration `q`, time `t`. -/
noncomputable def generalizedForce (r : Fin N → (Fin k → ℝ) → ℝ → EuclideanSpace ℝ (Fin 3))
    (F : Fin N → EuclideanSpace ℝ (Fin 3)) (q : Fin k → ℝ) (t : ℝ) (j : Fin k) : ℝ :=
  ∑ i, ⟪F i, constraintTangent r i q t j⟫_ℝ

/-- **d'Alembert's principle** at time `t` for the motion `q(·)` and applied forces `Fᵢ` (their
values at time `t`): `Σᵢ (Fᵢ − mᵢ r̈ᵢ) · ∂rᵢ/∂qⱼ = 0` for every generalised coordinate `j`, where
`r̈ᵢ` is the second time derivative of `s ↦ rᵢ(q(s), s)`. -/
def DAlembertPrinciple (m : Fin N → ℝ) (r : Fin N → (Fin k → ℝ) → ℝ → EuclideanSpace ℝ (Fin 3))
    (F : Fin N → EuclideanSpace ℝ (Fin 3)) (q : ℝ → Fin k → ℝ) (t : ℝ) : Prop :=
  ∀ j, ∑ i, ⟪F i - m i • deriv (deriv fun s => r i (q s) s) t,
    constraintTangent r i (q t) t j⟫_ℝ = 0

/-- **Lagrange's equations** at time `t`: `d/dt ∂T/∂q̇ⱼ − ∂T/∂qⱼ = Qⱼ` for every `j`, with `T` and
its partial derivatives evaluated along `(q(t), q̇(t), t)`. -/
def LagrangeEquations (m : Fin N → ℝ) (r : Fin N → (Fin k → ℝ) → ℝ → EuclideanSpace ℝ (Fin 3))
    (F : Fin N → EuclideanSpace ℝ (Fin 3)) (q : ℝ → Fin k → ℝ) (t : ℝ) : Prop :=
  ∀ j, deriv (fun s => partialQDot (constrainedKineticEnergy m r) (q s) (deriv q s) s j) t -
      partialQ (constrainedKineticEnergy m r) (q t) (deriv q t) t j =
    generalizedForce r F (q t) t j

/-- **Euler–Lagrange equations** of a Lagrangian `L(q, q̇, t)` at time `t`:
`d/dt ∂L/∂q̇ⱼ = ∂L/∂qⱼ` for every `j`, along `(q(t), q̇(t), t)`. -/
def EulerLagrangeEquations (L : (Fin k → ℝ) → (Fin k → ℝ) → ℝ → ℝ) (q : ℝ → Fin k → ℝ) (t : ℝ) :
    Prop :=
  ∀ j, deriv (fun s => partialQDot L (q s) (deriv q s) s j) t = partialQ L (q t) (deriv q t) t j

/-- `∇ᵢ V(x, t)`: the gradient of a potential `V(x₁, …, x_N, t)` with respect to the position of
particle `i`, the others held fixed. -/
noncomputable def particleGradient (V : (Fin N → EuclideanSpace ℝ (Fin 3)) → ℝ → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin 3)) (t : ℝ) (i : Fin N) : EuclideanSpace ℝ (Fin 3) :=
  gradient (fun y => V (Function.update x i y) t) (x i)

/-- Lagrangian in generalised coordinates, `L(q, q̇, t) = T(q, q̇, t) − V(r(q, t), t)`. -/
noncomputable def constrainedLagrangian (m : Fin N → ℝ)
    (r : Fin N → (Fin k → ℝ) → ℝ → EuclideanSpace ℝ (Fin 3))
    (V : (Fin N → EuclideanSpace ℝ (Fin 3)) → ℝ → ℝ) (q qdot : Fin k → ℝ) (t : ℝ) : ℝ :=
  constrainedKineticEnergy m r q qdot t - V (fun i => r i q t) t

/-! ### Kinematics: the two classical lemmas -/

/-- **True velocity.** If `(q, t) ↦ rᵢ(q, t)` is differentiable at `(q(t), t)` and `q` is
differentiable at `t`, then `d/dt rᵢ(q(t), t) = ṙᵢ(q(t), q̇(t), t)`. -/
theorem hasDerivAt_position {r : Fin N → (Fin k → ℝ) → ℝ → EuclideanSpace ℝ (Fin 3)} {i : Fin N}
    {q : ℝ → Fin k → ℝ} {t : ℝ}
    (hR : DifferentiableAt ℝ (fun p : (Fin k → ℝ) × ℝ => r i p.1 p.2) (q t, t))
    (hq : DifferentiableAt ℝ q t) :
    HasDerivAt (fun s => r i (q s) s) (constrainedVelocity r i (q t) (deriv q t) t) t := by
  sorry

/-- **Cancellation of the dots**, `∂ṙᵢ/∂q̇ⱼ = ∂rᵢ/∂qⱼ`. -/
theorem partialQDot_constrainedVelocity (r : Fin N → (Fin k → ℝ) → ℝ → EuclideanSpace ℝ (Fin 3))
    (i : Fin N) (q qdot : Fin k → ℝ) (t : ℝ) (j : Fin k) :
    partialQDot (constrainedVelocity r i) q qdot t j = constraintTangent r i q t j := by
  sorry

/-- **Interchange of `d/dt` and `∂/∂qⱼ`**, `d/dt (∂rᵢ/∂qⱼ (q(t), t)) = ∂ṙᵢ/∂qⱼ (q(t), q̇(t), t)`,
for a `C²` parametrisation and a motion differentiable at `t`. -/
theorem hasDerivAt_constraintTangent {r : Fin N → (Fin k → ℝ) → ℝ → EuclideanSpace ℝ (Fin 3)}
    {i : Fin N} (hR : ContDiff ℝ 2 (fun p : (Fin k → ℝ) × ℝ => r i p.1 p.2))
    {q : ℝ → Fin k → ℝ} {t : ℝ} (hq : DifferentiableAt ℝ q t) (j : Fin k) :
    HasDerivAt (fun s => constraintTangent r i (q s) s j)
      (partialQ (constrainedVelocity r i) (q t) (deriv q t) t j) t := by
  sorry

/-! ### Lagrange's equations from d'Alembert's principle -/

/-- **Key identity.** For a `C²` parametrisation and a `C²` motion,
`d/dt ∂T/∂q̇ⱼ − ∂T/∂qⱼ = Σᵢ mᵢ r̈ᵢ · ∂rᵢ/∂qⱼ`. -/
theorem lagrange_lhs_eq_inertia {m : Fin N → ℝ}
    {r : Fin N → (Fin k → ℝ) → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hR : ∀ i, ContDiff ℝ 2 (fun p : (Fin k → ℝ) × ℝ => r i p.1 p.2)) {q : ℝ → Fin k → ℝ}
    (hq : ContDiff ℝ 2 q) (t : ℝ) (j : Fin k) :
    deriv (fun s => partialQDot (constrainedKineticEnergy m r) (q s) (deriv q s) s j) t -
        partialQ (constrainedKineticEnergy m r) (q t) (deriv q t) t j =
      ∑ i, m i * ⟪deriv (deriv fun s => r i (q s) s) t, constraintTangent r i (q t) t j⟫_ℝ := by
  sorry

/-- **Virtual-work form.** d'Alembert's principle for the coordinate directions is equivalent to
`Σᵢ (Fᵢ − mᵢ r̈ᵢ) · δrᵢ = 0` for every virtual displacement `δrᵢ = (∂rᵢ/∂q) δq` tangent to the
constraints at fixed time. -/
theorem dAlembert_iff_virtualWork (m : Fin N → ℝ)
    (r : Fin N → (Fin k → ℝ) → ℝ → EuclideanSpace ℝ (Fin 3))
    (F : Fin N → EuclideanSpace ℝ (Fin 3)) (q : ℝ → Fin k → ℝ) (t : ℝ) :
    DAlembertPrinciple m r F q t ↔
      ∀ δq : Fin k → ℝ, ∑ i, ⟪F i - m i • deriv (deriv fun s => r i (q s) s) t,
        fderiv ℝ (fun q' => r i q' t) (q t) δq⟫_ℝ = 0 := by
  sorry

/-- **Lagrange's equations (CM-04).** For a `C²` parametrisation of the holonomic constraints and a
`C²` motion, d'Alembert's principle holds at time `t` iff `d/dt ∂T/∂q̇ⱼ − ∂T/∂qⱼ = Qⱼ` for all `j`. -/
theorem dAlembert_iff_lagrange {m : Fin N → ℝ}
    {r : Fin N → (Fin k → ℝ) → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hR : ∀ i, ContDiff ℝ 2 (fun p : (Fin k → ℝ) × ℝ => r i p.1 p.2)) {q : ℝ → Fin k → ℝ}
    (hq : ContDiff ℝ 2 q) (F : Fin N → EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    DAlembertPrinciple m r F q t ↔ LagrangeEquations m r F q t := by
  sorry

/-! ### Potential forces: the Lagrangian `L = T − V` -/

/-- **Generalised force of a potential.** If `Fᵢ = −∇ᵢ V(r(q, t), t)` with `V(·, t)`
differentiable at `r(q, t)` and each `rᵢ(·, t)` differentiable at `q`, then
`Qⱼ = −∂/∂qⱼ V(r(q, t), t)`. -/
theorem generalizedForce_potential {r : Fin N → (Fin k → ℝ) → ℝ → EuclideanSpace ℝ (Fin 3)}
    {V : (Fin N → EuclideanSpace ℝ (Fin 3)) → ℝ → ℝ} {q : Fin k → ℝ} {t : ℝ}
    (hr : ∀ i, DifferentiableAt ℝ (fun q' => r i q' t) q)
    (hV : DifferentiableAt ℝ (fun x => V x t) (fun i => r i q t)) (j : Fin k) :
    generalizedForce r (fun i => -particleGradient V (fun i => r i q t) t i) q t j =
      -fderiv ℝ (fun q' => V (fun i => r i q' t) t) q (Pi.single j 1) := by
  sorry

/-- **Lagrange's equations are Euler–Lagrange equations.** For a `C²` parametrisation and forces
`Fᵢ = −∇ᵢ V` with `V(·, t)` differentiable at `r(q(t), t)`, Lagrange's equations at time `t` are
the Euler–Lagrange equations of `L = T − V(r(q, t), t)`. -/
theorem lagrange_iff_eulerLagrange {m : Fin N → ℝ}
    {r : Fin N → (Fin k → ℝ) → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hR : ∀ i, ContDiff ℝ 2 (fun p : (Fin k → ℝ) × ℝ => r i p.1 p.2))
    {V : (Fin N → EuclideanSpace ℝ (Fin 3)) → ℝ → ℝ} {q : ℝ → Fin k → ℝ} {t : ℝ}
    (hV : DifferentiableAt ℝ (fun x => V x t) (fun i => r i (q t) t)) :
    LagrangeEquations m r (fun i => -particleGradient V (fun i => r i (q t) t) t i) q t ↔
      EulerLagrangeEquations (constrainedLagrangian m r V) q t := by
  sorry

/-- **d'Alembert ⇔ Euler–Lagrange for potential forces.** For a `C²` parametrisation, a `C²`
motion and `Fᵢ = −∇ᵢ V(r, t)` with `V(·, t)` differentiable at `r(q(t), t)`, d'Alembert's principle
at time `t` holds iff `q` satisfies the Euler–Lagrange equations of `L = T − V` at `t`. -/
theorem dAlembert_iff_eulerLagrange {m : Fin N → ℝ}
    {r : Fin N → (Fin k → ℝ) → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hR : ∀ i, ContDiff ℝ 2 (fun p : (Fin k → ℝ) × ℝ => r i p.1 p.2))
    {V : (Fin N → EuclideanSpace ℝ (Fin 3)) → ℝ → ℝ} {q : ℝ → Fin k → ℝ} (hq : ContDiff ℝ 2 q)
    {t : ℝ} (hV : DifferentiableAt ℝ (fun x => V x t) (fun i => r i (q t) t)) :
    DAlembertPrinciple m r (fun i => -particleGradient V (fun i => r i (q t) t) t i) q t ↔
      EulerLagrangeEquations (constrainedLagrangian m r V) q t := by
  sorry

end Coelestis.ClassicalMechanics
