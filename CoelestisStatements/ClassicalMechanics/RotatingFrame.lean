import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.CrossProduct
import Physlib.Mathematics.Modules.CrossProductMatrix

/- Narrow Physlib dependency: no existing CoelestisShared.Physlib wrapper exports Physlib.Mathematics.Modules.CrossProductMatrix. -/
/-!
# CM-29 · Rotating frames: Coriolis, centrifugal and Euler forces (statement)

A point particle moves in ℝ³. An inertial frame and a frame rotating about the same fixed
origin are related by a time-dependent matrix `R(t)`: a vector with components `r` in the
rotating frame has components `x = R(t) r` in the inertial frame. We assume `R(t)ᵀ R(t) = 1`
(an orthogonal change of basis) and that `R` is differentiable with `Ṙ = R [ω]ₓ`, where
`ω(t)` is the angular velocity of the rotating frame written in rotating-frame components and
`[ω]ₓ` is Physlib's hat matrix (`[ω]ₓ v = ω × v`). Then:

* **Transport law.** `d/dt (R A) = R (Ȧ + ω × A)` for any differentiable vector `A(t)` given by
  its rotating-frame components.
* **Kinematics.** With `ṙ = v`, `v̇ = a`, `ω̇ = ω'`, the inertial velocity is `R (v + ω × r)`
  and the inertial acceleration is `R (a + 2 ω × v + ω × (ω × r) + ω' × r)`.
* **Newton's law in the rotating frame.** If `F` are the rotating-frame components of the
  applied force (so `R F` is the force in the inertial frame), then `m ẍ = R F` holds iff
  `m a = F − 2m ω × v − m ω × (ω × r) − m ω' × r`, i.e. the Coriolis, centrifugal and
  Euler forces appear.
* The Coriolis force does no work (`v · F_cor = 0`); the centrifugal force equals
  `m (|ω|² r − (ω · r) ω)` and is minus the gradient of `U_cf = −(m/2)|ω × r|²` along
  any trajectory.
* **Jacobi integral.** For constant `ω` and a time-independent conservative force
  `F = −∇V` fixed in the rotating frame, `E_J = (m/2)|v|² + V(r) − (m/2)|ω × r|²` is
  constant along every solution; this holds both for the rotating-frame equation of motion
  and for an inertial Newtonian trajectory.

Not covered: frames whose origin accelerates (no translational fictitious force), existence
of solutions or of the frame `R(t)` for a given `ω(t)`, and anything relativistic. Only
`Rᵀ R = 1` is assumed, so reflections are not excluded. The angular velocity is given in
rotating-frame components. For a proper rotation its inertial components are `R ω`.
For an orthogonal transformation of either orientation, the axial-vector components are
`det(R) R ω`.

**Proof sketch.** Differentiate `R A` entrywise with the product rule and use
`Ṙ A = R (ω × A)`. Apply this twice to get the acceleration; the inertial velocity and
acceleration are unique derivatives, and `Rᵀ R = 1` makes `R` injective, so Newton's law
can be pulled back. For the Jacobi integral differentiate `E_J`, substitute the equation of
motion dotted with `v`, and use that the Coriolis force is perpendicular to `v`.

Catalogue: CM-29.
-/

namespace Coelestis.ClassicalMechanics

open Matrix

/-- Coriolis force `−2m ω × v` on a particle of mass `m` moving with rotating-frame velocity `v`. -/
noncomputable def coriolisForce (m : ℝ) (ω v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  -((2 * m) • (ω ⨯₃ v))

/-- Centrifugal force `−m ω × (ω × r)` at rotating-frame position `r`. -/
noncomputable def centrifugalForce (m : ℝ) (ω r : Fin 3 → ℝ) : Fin 3 → ℝ :=
  -(m • (ω ⨯₃ (ω ⨯₃ r)))

/-- Euler force `−m ω̇ × r`, present when the angular velocity changes (`dω` is `ω̇`). -/
noncomputable def eulerForce (m : ℝ) (dω r : Fin 3 → ℝ) : Fin 3 → ℝ :=
  -(m • (dω ⨯₃ r))

/-- Centrifugal potential `U_cf = −(m/2)|ω × r|²`. -/
noncomputable def centrifugalPotential (m : ℝ) (ω r : Fin 3 → ℝ) : ℝ :=
  -(m / 2 * ((ω ⨯₃ r) ⬝ᵥ (ω ⨯₃ r)))

/-- Jacobi integral `(m/2)|v|² + V(r) + U_cf(r)` in the rotating frame. -/
noncomputable def jacobiIntegral (m : ℝ) (ω : Fin 3 → ℝ) (V : (Fin 3 → ℝ) → ℝ)
    (r v : Fin 3 → ℝ) : ℝ :=
  m / 2 * (v ⬝ᵥ v) + V r + centrifugalPotential m ω r

/-- Transport law: `d/dt (R A) = R (Ȧ + ω × A)` when `Ṙ = R [ω]ₓ`. -/
theorem rotatingFrame_transport (R : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (ω : ℝ → Fin 3 → ℝ)
    (hRot : ∀ t, HasDerivAt R (R t * crossProductMatrix (ω t)) t)
    (A dA : ℝ → Fin 3 → ℝ) (t : ℝ) (hA : HasDerivAt A (dA t) t) :
    HasDerivAt (fun s => R s *ᵥ A s) (R t *ᵥ (dA t + ω t ⨯₃ A t)) t := by
  sorry

/-- Inertial velocity `R (v + ω × r)` and inertial acceleration
`R (a + 2 ω × v + ω × (ω × r) + ω̇ × r)` of the point with rotating-frame position `r`. -/
theorem rotatingFrame_acceleration (R : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (ω dω : ℝ → Fin 3 → ℝ)
    (hRot : ∀ t, HasDerivAt R (R t * crossProductMatrix (ω t)) t)
    (hω : ∀ t, HasDerivAt ω (dω t) t)
    (r v a : ℝ → Fin 3 → ℝ) (hr : ∀ t, HasDerivAt r (v t) t) (hv : ∀ t, HasDerivAt v (a t) t)
    (t : ℝ) :
    HasDerivAt (fun s => R s *ᵥ r s) (R t *ᵥ (v t + ω t ⨯₃ r t)) t ∧
      HasDerivAt (fun s => R s *ᵥ (v s + ω s ⨯₃ r s))
        (R t *ᵥ (a t + 2 • (ω t ⨯₃ v t) + ω t ⨯₃ (ω t ⨯₃ r t) + dω t ⨯₃ r t)) t := by
  sorry

/-- Newton's second law `m ẍ = R F` in the inertial frame holds iff, in the rotating frame,
`m a = F + F_cor + F_cf + F_Euler`. Here `u` and `acc` are any inertial velocity and
acceleration of `x = R r`, and `F t` are the rotating-frame components of the force. -/
theorem newton_rotatingFrame_iff (R : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (ω dω : ℝ → Fin 3 → ℝ)
    (hOrth : ∀ t, (R t)ᵀ * R t = 1)
    (hRot : ∀ t, HasDerivAt R (R t * crossProductMatrix (ω t)) t)
    (hω : ∀ t, HasDerivAt ω (dω t) t)
    (r v a : ℝ → Fin 3 → ℝ) (hr : ∀ t, HasDerivAt r (v t) t) (hv : ∀ t, HasDerivAt v (a t) t)
    (u acc : ℝ → Fin 3 → ℝ) (hu : ∀ t, HasDerivAt (fun s => R s *ᵥ r s) (u t) t)
    (hacc : ∀ t, HasDerivAt u (acc t) t) (m : ℝ) (F : ℝ → Fin 3 → ℝ) (t : ℝ) :
    m • acc t = R t *ᵥ F t ↔
      m • a t = F t + coriolisForce m (ω t) (v t) + centrifugalForce m (ω t) (r t) +
        eulerForce m (dω t) (r t) := by
  sorry

/-- The Coriolis force is perpendicular to the velocity, so it does no work. -/
theorem coriolisForce_dot_velocity (m : ℝ) (ω v : Fin 3 → ℝ) :
    v ⬝ᵥ coriolisForce m ω v = 0 := by
  sorry

/-- The centrifugal force is `m (|ω|² r − (ω · r) ω)`, directed away from the rotation axis. -/
theorem centrifugalForce_eq (m : ℝ) (ω r : Fin 3 → ℝ) :
    centrifugalForce m ω r = m • ((ω ⬝ᵥ ω) • r - (ω ⬝ᵥ r) • ω) := by
  sorry

/-- Along a trajectory, `d/dt U_cf(r) = −F_cf · ṙ`: the centrifugal force derives from `U_cf`. -/
theorem centrifugalPotential_hasDerivAt (m : ℝ) (ω : Fin 3 → ℝ) (r v : ℝ → Fin 3 → ℝ)
    (t : ℝ) (hr : HasDerivAt r (v t) t) :
    HasDerivAt (fun s => centrifugalPotential m ω (r s))
      (-(centrifugalForce m ω (r t) ⬝ᵥ v t)) t := by
  sorry

/-- For constant `ω` and a conservative force `F = −∇V` fixed in the rotating frame, the Jacobi
integral is constant along every solution of the rotating-frame equation of motion. -/
theorem jacobiIntegral_const (m : ℝ) (ω : Fin 3 → ℝ) (V : (Fin 3 → ℝ) → ℝ)
    (F : (Fin 3 → ℝ) → Fin 3 → ℝ) (hV : ∀ x, DifferentiableAt ℝ V x)
    (hF : ∀ x y, fderiv ℝ V x y = -(F x ⬝ᵥ y))
    (r v a : ℝ → Fin 3 → ℝ) (hr : ∀ t, HasDerivAt r (v t) t) (hv : ∀ t, HasDerivAt v (a t) t)
    (hEOM : ∀ t, m • a t = F (r t) + coriolisForce m ω (v t) + centrifugalForce m ω (r t))
    (t : ℝ) :
    jacobiIntegral m ω V (r t) (v t) = jacobiIntegral m ω V (r 0) (v 0) := by
  sorry

/-- The same conservation law for an inertial Newtonian trajectory `m ẍ = R F(r)` seen from a
frame rotating with constant angular velocity `ω`. -/
theorem jacobiIntegral_const_of_inertial (R : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (ω : Fin 3 → ℝ)
    (hOrth : ∀ t, (R t)ᵀ * R t = 1)
    (hRot : ∀ t, HasDerivAt R (R t * crossProductMatrix ω) t)
    (m : ℝ) (V : (Fin 3 → ℝ) → ℝ) (F : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (hV : ∀ x, DifferentiableAt ℝ V x) (hF : ∀ x y, fderiv ℝ V x y = -(F x ⬝ᵥ y))
    (r v a : ℝ → Fin 3 → ℝ) (hr : ∀ t, HasDerivAt r (v t) t) (hv : ∀ t, HasDerivAt v (a t) t)
    (u acc : ℝ → Fin 3 → ℝ) (hu : ∀ t, HasDerivAt (fun s => R s *ᵥ r s) (u t) t)
    (hacc : ∀ t, HasDerivAt u (acc t) t) (hNewton : ∀ t, m • acc t = R t *ᵥ F (r t)) (t : ℝ) :
    jacobiIntegral m ω V (r t) (v t) = jacobiIntegral m ω V (r 0) (v 0) := by
  sorry

end Coelestis.ClassicalMechanics
