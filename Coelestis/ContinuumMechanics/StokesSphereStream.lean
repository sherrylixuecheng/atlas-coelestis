import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic
import Coelestis.ContinuumMechanics.StokesSphereDrag

/-!
# FL-43 · Stokes sphere stream function in the axisymmetric reduction

Use the stream function f(r) sin² θ for a sphere of radius a > 0 and an
incident stream of speed U. The radial operator is L f = f″ − 2 f/r².
The explicit f has a double zero at the wall and solves L² f = 0 on
r > a because L f is proportional to 1/r. The reduction from the full
Cartesian Stokes system and uniqueness among all exterior flows are separate.
-/

namespace Coelestis.ContinuumMechanics

/-- The radial amplitude of the classical axisymmetric Stokes stream function. -/
noncomputable def stokesSphereStream (a U r : ℝ) : ℝ :=
  U * (r ^ 2 / 2 - 3 * a * r / 4 + a ^ 3 * r⁻¹ / 4)

/-- The reduced spherical Stokes operator on the stream function amplitude. -/
noncomputable def stokesRadialOp (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  deriv (deriv f) r - 2 * f r / r ^ 2

private theorem stokes_hasDerivAt_inv {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun x : ℝ => x⁻¹) (-1 / r ^ 2) r :=
  (hasDerivAt_id r).inv hr

private theorem stokesSphereStream_deriv {a U r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (stokesSphereStream a U)
      (U * (r - 3 * a / 4 - a ^ 3 / (4 * r ^ 2))) r := by
  have h := ((((hasDerivAt_id r).pow 2).div_const 2).sub
    (((hasDerivAt_id r).const_mul (3 * a)).div_const 4)).add
    (((stokes_hasDerivAt_inv hr).const_mul (a ^ 3)).div_const 4)
  convert h.const_mul U using 1
  · ext x
    rfl
  · simp only [id_eq]
    field_simp
    ring

private theorem stokesRadialOp_stream {a U r : ℝ} (hr : r ≠ 0) :
    stokesRadialOp (stokesSphereStream a U) r = 3 * U * a / (2 * r) := by
  have hlocal : deriv (stokesSphereStream a U) =ᶠ[nhds r]
      fun s => U * (s - 3 * a / 4 - a ^ 3 / (4 * s ^ 2)) := by
    filter_upwards [isOpen_ne.mem_nhds hr] with s hs
    exact (stokesSphereStream_deriv hs).deriv
  have hi : HasDerivAt (fun s => a ^ 3 / (4 * s ^ 2))
      (a ^ 3 / 4 * (2 * r⁻¹ * (-1 / r ^ 2))) r := by
    convert ((stokes_hasDerivAt_inv hr).pow 2).const_mul (a ^ 3 / 4) using 1
    · ext s
      simp only [Pi.pow_apply]
      ring
    · ring
  have h : HasDerivAt (fun s => U * (s - 3 * a / 4 - a ^ 3 / (4 * s ^ 2)))
      (U * (1 - a ^ 3 / 4 * (2 * r⁻¹ * (-1 / r ^ 2)))) r :=
    (((hasDerivAt_id r).sub_const (3 * a / 4)).sub hi).const_mul U
  rw [stokesRadialOp, hlocal.deriv_eq, h.deriv, stokesSphereStream]
  field_simp
  ring

/-- The classical radial stream function solves the exterior reduced Stokes
equation and satisfies both no-slip wall conditions. -/
theorem stokes_sphere_stream_solves {a : ℝ} (ha : 0 < a) (U : ℝ) :
    stokesSphereStream a U a = 0 ∧ deriv (stokesSphereStream a U) a = 0 ∧
      ∀ r > a, stokesRadialOp (stokesRadialOp (stokesSphereStream a U)) r = 0 := by
  refine ⟨?_, ?_, fun r hr => ?_⟩
  · unfold stokesSphereStream
    field_simp [ha.ne']
    ring
  · rw [(stokesSphereStream_deriv ha.ne').deriv]
    field_simp [ha.ne']
    ring
  · have hr0 := (ha.trans hr).ne'
    have hlocal : stokesRadialOp (stokesSphereStream a U) =ᶠ[nhds r]
        fun s => 3 * U * a / (2 * s) := by
      filter_upwards [isOpen_ne.mem_nhds hr0] with s hs
      exact stokesRadialOp_stream hs
    have hderiv (s : ℝ) (hs : s ≠ 0) :
        HasDerivAt (fun t => 3 * U * a / (2 * t)) (-(3 * U * a / 2) * s⁻¹ ^ 2) s := by
      convert (stokes_hasDerivAt_inv hs).const_mul (3 * U * a / 2) using 1
      · ext t
        ring
      · ring
    have hlocal' : deriv (fun s => 3 * U * a / (2 * s)) =ᶠ[nhds r]
        fun s => -(3 * U * a / 2) * s⁻¹ ^ 2 := by
      filter_upwards [isOpen_ne.mem_nhds hr0] with s hs
      exact (hderiv s hs).deriv
    have hsecond :
        deriv (fun s => -(3 * U * a / 2) * s⁻¹ ^ 2) r =
          -(3 * U * a / 2) * (2 * r⁻¹ * (-1 / r ^ 2)) := by
      simpa only [Pi.pow_apply, Nat.reduceSub, pow_one, Nat.cast_ofNat] using
        (((stokes_hasDerivAt_inv hr0).pow 2).const_mul (-(3 * U * a / 2))).deriv
    rw [stokesRadialOp, hlocal.deriv.deriv_eq, hlocal'.deriv_eq, hsecond,
      stokesRadialOp_stream hr0]
    field_simp
    ring

/-- The stream function gives the tangential velocity used in the surface
drag computation. In the axisymmetric convention the velocity is minus
the radial-amplitude derivative times sin θ divided by r. -/
theorem stokes_sphere_stream_tangential_velocity {a U r : ℝ} (hr : r ≠ 0) (θ : ℝ) :
    -deriv (stokesSphereStream a U) r * Real.sin θ / r =
      stokesTangentialVelocity a U θ r := by
  rw [(stokesSphereStream_deriv hr).deriv, stokesTangentialVelocity]
  field_simp

end Coelestis.ContinuumMechanics
