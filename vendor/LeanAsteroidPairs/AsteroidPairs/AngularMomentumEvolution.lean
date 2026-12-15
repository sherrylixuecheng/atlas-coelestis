module

public import AsteroidPairs.RelativeDynamics

public section

/-!
# Differentiating the three-dimensional relative angular momentum

The first theorem proves the vector product rule for actual real-valued
differentiable trajectories, coordinate by coordinate. The second theorem
then relates its derivative to the tidal and vector NG accelerations
*under explicit instantaneous equations-of-motion hypotheses*.
It does not assume a force budget or numerical astronomical data.
-/

open Matrix

namespace AsteroidPairs

/-- Time-dependent relative angular momentum. -/
@[expose] def relativeAngularMomentum (q v : ℝ → Vec3) : ℝ → Vec3 :=
  fun t => q t ⨯₃ v t

/-- Unfold the angular momentum at a time without exposing the definition
across Lean module boundaries. -/
@[simp] theorem relativeAngularMomentum_apply (q v : ℝ → Vec3) (t : ℝ) :
    relativeAngularMomentum q v t = q t ⨯₃ v t := rfl

/-- The ordinary product rule for the cross product of two real 3-vectors
depending differentiably on time. -/
theorem hasDerivAt_crossProduct
    (q v : ℝ → Fin 3 → ℝ) (q' v' : Fin 3 → ℝ) (t : ℝ)
    (hq : HasDerivAt q q' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun τ => q τ ⨯₃ v τ)
      (q' ⨯₃ v t + q t ⨯₃ v') t := by
  apply hasDerivAt_pi.mpr
  intro i
  have hqj (j : Fin 3) : HasDerivAt (fun τ => q τ j) (q' j) t :=
    (hasDerivAt_pi.mp hq) j
  have hvj (j : Fin 3) : HasDerivAt (fun τ => v τ j) (v' j) t :=
    (hasDerivAt_pi.mp hv) j
  fin_cases i
  · convert ((hqj 1).mul (hvj 2)).sub ((hqj 2).mul (hvj 1)) using 1
    · funext τ
      simp [cross_apply, Pi.mul_apply, Pi.sub_apply]
    · simp [cross_apply, Pi.add_apply]
      ring
  · convert ((hqj 2).mul (hvj 0)).sub ((hqj 0).mul (hvj 2)) using 1
    · funext τ
      simp [cross_apply, Pi.mul_apply, Pi.sub_apply]
    · simp [cross_apply, Pi.add_apply]
      ring
  · convert ((hqj 0).mul (hvj 1)).sub ((hqj 1).mul (hvj 0)) using 1
    · funext τ
      simp [cross_apply, Pi.mul_apply, Pi.sub_apply]
    · simp [cross_apply, Pi.add_apply]
      ring

/-- The torque identity at a time t along a differentiable trajectory
that satisfies the relative equations of motion at t.

The state is required to agree with the trajectory's separation at t.
This makes the link to the acceleration field explicit and checkable. -/
theorem RelativeModel.relativeAngularMomentum_hasDerivAt
    (p : RelativeModel) (q v : ℝ → Vec3) (s : RelativeState) (t : ℝ)
    (hsep : s.separation = q t)
    (hq : HasDerivAt q (v t) t)
    (hv : HasDerivAt v (p.acceleration t s) t) :
    HasDerivAt (relativeAngularMomentum q v)
      (q t ⨯₃ p.tidal t (q t) +
        q t ⨯₃ (p.ngSecond t - p.ngFirst t)) t := by
  have hder := hasDerivAt_crossProduct q v (v t) (p.acceleration t s) t hq hv
  have htorque : q t ⨯₃ p.acceleration t s =
      q t ⨯₃ p.tidal t (q t) + q t ⨯₃ (p.ngSecond t - p.ngFirst t) := by
    rw [← hsep]
    exact p.acceleration_torque t s
  change HasDerivAt (fun τ => q τ ⨯₃ v τ)
    (q t ⨯₃ p.tidal t (q t) + q t ⨯₃ (p.ngSecond t - p.ngFirst t)) t
  simpa only [cross_self, zero_add, htorque] using hder

end AsteroidPairs
