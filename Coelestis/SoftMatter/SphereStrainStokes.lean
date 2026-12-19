import Mathlib.Analysis.Calculus.Deriv.ZPow
import Coelestis.SoftMatter.SphereStrainStresslet
import Coelestis.SoftMatter.EinsteinStressletViscosity

/-!
# Exterior radial Stokes system for a no-slip sphere (PS-17)

Let E be a constant symmetric trace-free strain tensor, r = |x|, and
Q = x·E x. Write the velocity as A(r) E x + B(r) Q x and divide the
pressure by the solvent viscosity, giving C(r) Q. In three dimensions
the radial incompressibility coefficient of Q is A'/r + r B' + 5B.
In the Stokes equation the coefficients of E x and Q x are respectively
A'' + 4A'/r + 4B − 2C and B'' + 8B'/r − C'/r. The three equations and
no-slip boundary conditions are checked for the explicit profile. The
companion stresslet result computes the exterior traction moment for
pure shear, which is then used in the dilute independent-sphere average.

The radial differential formulas follow by the Euclidean product rule
and the identities ∇·(Ex)=0, ∇Q=2Ex, ΔQ=0, and Δ(Qx)=4Ex. The theorem
formalizes the resulting radial ODE system. It does not encode the
Cartesian tensor operators or prove exterior boundary-value uniqueness.

Proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter Topology

namespace Coelestis.SoftMatter

/-- Coefficient of the linear strain term `Ex` in the exterior velocity. -/
noncomputable def sphereStrainA (a r : ℝ) : ℝ := 1 - a^5 / r^5
/-- Coefficient of the cubic term `(x·Ex)x` in the exterior velocity. -/
noncomputable def sphereStrainB (a r : ℝ) : ℝ :=
  (-5 / 2 : ℝ) * a^3 / r^5 + (5 / 2 : ℝ) * a^5 / r^7
/-- Coefficient of `x·Ex` in the pressure divided by viscosity. -/
noncomputable def sphereStrainC (a r : ℝ) : ℝ := -5 * a^3 / r^5

private theorem hasDerivAt_div_pow (c r : ℝ) (n : ℕ) (hr : r ≠ 0) :
    HasDerivAt (fun x : ℝ => c / x^n) (-c * n / r^(n + 1)) r := by
  have hd := (hasDerivAt_const r c).div ((hasDerivAt_id r).pow n) (pow_ne_zero n hr)
  apply hd.congr_deriv
  rcases n with _ | n
  · simp
  · simp only [id, Nat.cast_succ, Nat.add_one_sub_one, mul_one, zero_mul, zero_sub, pow_succ]
    simp only [Pi.mul_apply, Pi.pow_apply, id]
    field_simp [hr, pow_ne_zero n hr]

/-- The explicit strain-flow coefficients solve incompressibility and both
components of the exterior radial Stokes system. -/
theorem sphere_strain_radial_stokes (a r : ℝ) (hr : 0 < r) :
    let A := sphereStrainA a
    let B := sphereStrainB a
    let C := sphereStrainC a
    deriv A r / r + r * deriv B r + 5 * B r = 0 ∧
      deriv (deriv A) r + 4 * deriv A r / r + 4 * B r = 2 * C r ∧
      deriv (deriv B) r + 8 * deriv B r / r = deriv C r / r := by
  intro A B C
  have hA (s : ℝ) (hs : 0 < s) : deriv A s = (5 * a^5) / s^6 := by
    have h := ((hasDerivAt_div_pow (a^5) s 5 hs.ne').const_sub 1).deriv
    change deriv A s = _ at h
    rw [h]
    ring
  have hB (s : ℝ) (hs : 0 < s) :
      deriv B s = ((25 / 2 : ℝ) * a^3) / s^6 - ((35 / 2 : ℝ) * a^5) / s^8 := by
    have h := ((hasDerivAt_div_pow ((-5 / 2 : ℝ) * a^3) s 5 hs.ne').add
      (hasDerivAt_div_pow ((5 / 2 : ℝ) * a^5) s 7 hs.ne')).deriv
    change deriv B s = _ at h
    rw [h]
    ring
  have hC : deriv C r = (25 * a^3) / r^6 := by
    have h := (hasDerivAt_div_pow (-5 * a^3) r 5 hr.ne').deriv
    change deriv C r = _ at h
    rw [h]
    ring
  have heA : deriv A =ᶠ[nhds r] (fun s => (5 * a^5) / s^6) :=
    (lt_mem_nhds hr).mono (fun s hs => hA s hs)
  have heB : deriv B =ᶠ[nhds r] (fun s => ((25 / 2 : ℝ) * a^3) / s^6 - ((35 / 2 : ℝ) * a^5) / s^8) :=
    (lt_mem_nhds hr).mono (fun s hs => hB s hs)
  have hBB := ((hasDerivAt_div_pow ((25 / 2 : ℝ) * a^3) r 6 hr.ne').sub
    (hasDerivAt_div_pow ((35 / 2 : ℝ) * a^5) r 8 hr.ne')).deriv
  change deriv (fun s : ℝ => ((25 / 2 : ℝ) * a^3) / s^6 -
    ((35 / 2 : ℝ) * a^5) / s^8) r = _ at hBB
  rw [heA.deriv_eq, heB.deriv_eq, (hasDerivAt_div_pow (5 * a^5) r 6 hr.ne').deriv,
    hBB, hA r hr, hB r hr, hC]
  dsimp [B, C, sphereStrainB, sphereStrainC]
  constructor
  · field_simp [hr.ne']
    ring
  constructor <;> field_simp [hr.ne'] <;> ring

/-- Zero boundary velocity and agreement of the radial ansatz with the profile
used to compute the surface stresslet. -/
theorem sphere_strain_no_slip (a r w q ni : ℝ) (ha : 0 < a) (hr : 0 < r) :
    sphereStrainA a a = 0 ∧ sphereStrainB a a = 0 ∧
      sphereStrainRay a w q ni r =
        sphereStrainA a r * r * w + sphereStrainB a r * r^3 * q * ni := by
  unfold sphereStrainA sphereStrainB sphereStrainRay
  constructor
  · simp [ha.ne']
  constructor
  · field_simp [ha.ne']
    ring
  · field_simp [hr.ne']
    ring

/-- The pressure in the radial ansatz gives the surface pressure correction
used in the Newtonian traction. -/
theorem sphere_strain_surface_pressure (a η q : ℝ) (ha : 0 < a) :
    η * sphereStrainC a a * (a^2 * q) = -5 * η * q := by
  unfold sphereStrainC
  field_simp [ha.ne']

/-- The exterior velocity approaches the imposed strain on each ray, and the
pressure correction vanishes there. -/
theorem sphere_strain_far_field (a w q ni : ℝ) :
    Tendsto (fun r : ℝ => sphereStrainRay a w q ni r - r * w) atTop (𝓝 0) ∧
      Tendsto (fun r : ℝ => -5 * a^3 * q / r^3) atTop (𝓝 0) := by
  have decay (c : ℝ) (n : ℕ) (hn : n ≠ 0) :
      Tendsto (fun r : ℝ => c / r^n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop hn)
  constructor
  · have h := ((decay (-a^5) 4 (by decide)).mul_const w).sub
      ((((decay (a^3) 2 (by decide)).sub (decay (a^5) 4 (by decide))).const_mul (5 / 2 : ℝ)).mul_const
        q |>.mul_const ni)
    simpa only [zero_mul, mul_zero, sub_zero] using h.congr (fun r => by unfold sphereStrainRay; ring)
  · exact decay (-5 * a^3 * q) 3 (by decide)

/-- The integrated isolated-sphere stresslet gives the Einstein viscosity
coefficient in the independent-sphere, dilute averaging model. -/
theorem einstein_viscosity_from_sphere_traction (a η rate : ℝ)
    (ha : 0 < a) (hRate : rate ≠ 0) :
    let stresslet :=
      ∫ _φ : ℝ in (0 : ℝ)..(2 * Real.pi), ∫ θ in (0 : ℝ)..Real.pi,
        (5 / 2 : ℝ) * η * rate * a^3 * Real.sin θ^3
    let volume := 4 * Real.pi * a^3 / 3
    HasDerivAt
      (fun fraction : ℝ => (2 * η * rate + (fraction / volume) * stresslet) / (2 * rate))
      (5 * η / 2) 0 := by
  dsimp
  rw [sphere_strain_shear_stresslet]
  exact einstein_stresslet_viscosity a η rate ha hRate

end Coelestis.SoftMatter
