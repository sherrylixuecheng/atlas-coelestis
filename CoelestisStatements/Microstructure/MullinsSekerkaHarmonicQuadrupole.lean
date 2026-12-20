import CoelestisStatements.Microstructure.MullinsSekerkaMovingMode

/-!
# MK-12 · Exterior harmonic quadrupole at a spherical interface

In the axisymmetric coordinate `u = cos θ`, the spherical Laplacian
multiplied by `r²` is `r² ∂ᵣ² + 2r ∂ᵣ + ∂ᵤ((1-u²) ∂ᵤ)`.
The explicit mode `(R/r)³ (3u²-1)/2` solves this equation and has
the required Dirichlet-to-Neumann multiplier at the unperturbed sphere.
At the equator its polar jet gives the angular input to the existing
moving-boundary calculation. The result is linearized and one-sided.
-/

set_option autoImplicit false
open Filter
open scoped Topology

namespace Coelestis.Microstructure

/-- Axisymmetric solid harmonic of degree two, normalized at radius `R`. -/
noncomputable def mullinsSekerkaQuadrupole (R r u : ℝ) : ℝ :=
  (R / r) ^ 3 * ((3 * u ^ 2 - 1) / 2)

/-- Spherical axisymmetric Laplace operator multiplied by the radial square. -/
noncomputable def mullinsSekerkaAxisLaplace (f : ℝ → ℝ → ℝ) (r u : ℝ) : ℝ :=
  r ^ 2 * deriv (deriv fun s => f s u) r + 2 * r * deriv (fun s => f s u) r +
    deriv (fun v => (1 - v ^ 2) * deriv (f r) v) u

/-- The exterior quadrupole is harmonic in spherical coordinates. -/
theorem mullinsSekerka_quadrupole_harmonic (R r u : ℝ) (hr : 0 < r) :
    mullinsSekerkaAxisLaplace (mullinsSekerkaQuadrupole R) r u = 0 := by
  let A := R ^ 3 * ((3 * u ^ 2 - 1) / 2)
  let B := (R / r) ^ 3
  have hf : (fun s => mullinsSekerkaQuadrupole R s u) = fun s => A * s⁻¹ ^ 3 := by
    funext s
    simp only [mullinsSekerkaQuadrupole, A, div_eq_mul_inv, mul_pow]
    ring
  have hrad (s : ℝ) (hs : s ≠ 0) :
      HasDerivAt (fun s => A * s⁻¹ ^ 3) (A * (-3 * s⁻¹ ^ 4)) s := by
    apply (((hasDerivAt_id' s).inv hs).pow 3 |>.const_mul A).congr_deriv
    simp only [Pi.inv_apply, inv_pow]
    field_simp [hs] <;> ring
  have hrad2 : HasDerivAt (deriv fun s => A * s⁻¹ ^ 3) (A * (12 * r⁻¹ ^ 5)) r := by
    have hd : HasDerivAt (fun s : ℝ => A * (-3 * s⁻¹ ^ 4)) (A * (12 * r⁻¹ ^ 5)) r := by
      apply ((((hasDerivAt_id' r).inv hr.ne').pow 4).const_mul (-3)).const_mul A |>.congr_deriv ?_
      simp only [Pi.inv_apply, inv_pow]
      field_simp [hr.ne'] <;> ring
    apply hd.congr_of_eventuallyEq
    filter_upwards [isOpen_ne.mem_nhds hr.ne'] with s hs
    exact (hrad s hs).deriv
  have ha (v : ℝ) : HasDerivAt (mullinsSekerkaQuadrupole R r) (B * (3 * v)) v := by
    unfold mullinsSekerkaQuadrupole
    apply (((((hasDerivAt_id' v).pow 2).const_mul 3).sub_const 1).div_const 2
      |>.const_mul B).congr_deriv
    ring
  have hang : HasDerivAt
      (fun v => (1 - v ^ 2) * deriv (mullinsSekerkaQuadrupole R r) v)
      (B * (-6 * ((3 * u ^ 2 - 1) / 2))) u := by
    simp_rw [(ha _).deriv]
    apply ((((hasDerivAt_id' u).pow 2).const_sub 1).fun_mul
      (((hasDerivAt_id' u).const_mul 3).const_mul B)).congr_deriv
    simp only [Pi.pow_apply]
    ring
  unfold mullinsSekerkaAxisLaplace
  rw [hf, (hrad r hr.ne').deriv, hrad2.deriv, hang.deriv]
  dsimp [A, B]
  field_simp [hr.ne'] <;> ring

/-- The harmonic disturbance decays in the far field. -/
theorem mullinsSekerka_quadrupole_far (R u : ℝ) :
    Tendsto (fun r => mullinsSekerkaQuadrupole R r u) atTop (𝓝 0) := by
  simpa [mullinsSekerkaQuadrupole, div_eq_mul_inv] using
    ((tendsto_inv_atTop_zero.const_mul R).pow 3).mul_const ((3 * u ^ 2 - 1) * (2 : ℝ)⁻¹)

/-- Boundary value and normal derivative of the actual harmonic mode. -/
theorem mullinsSekerka_quadrupole_trace (R u : ℝ) (hR : 0 < R) :
    mullinsSekerkaQuadrupole R R u = (3 * u ^ 2 - 1) / 2 ∧
      HasDerivAt (fun r => mullinsSekerkaQuadrupole R r u)
        (-(3 : ℝ) / R * ((3 * u ^ 2 - 1) / 2)) R := by
  constructor
  · simp [mullinsSekerkaQuadrupole, hR.ne']
  · have hd := (mullinsSekerka_exterior_mode_deriv 1 R hR).mul_const ((3 * u ^ 2 - 1) / 2)
    norm_num [mullinsSekerkaQuadrupole] at hd ⊢
    exact hd

/-- Polar values and derivatives of the actual quadrupole at the equator. -/
theorem mullinsSekerka_quadrupole_polar_jet :
    let g := fun θ : ℝ => (3 * (Real.cos θ) ^ 2 - 1) / 2
    g (Real.pi / 2) = -1 / 2 ∧
      HasDerivAt g 0 (Real.pi / 2) ∧
      HasDerivAt (deriv g) 3 (Real.pi / 2) := by
  let g := fun θ : ℝ => (3 * (Real.cos θ) ^ 2 - 1) / 2
  have hd (θ : ℝ) : HasDerivAt g (-3 * Real.cos θ * Real.sin θ) θ := by
    apply (((((Real.hasDerivAt_cos θ).pow 2).const_mul 3).sub_const 1).div_const 2).congr_deriv
    ring
  have heq : deriv g = fun θ => -3 * Real.cos θ * Real.sin θ := funext fun θ => (hd θ).deriv
  change g (Real.pi / 2) = -1 / 2 ∧ HasDerivAt g 0 (Real.pi / 2) ∧
    HasDerivAt (deriv g) 3 (Real.pi / 2)
  refine ⟨by norm_num [g, Real.cos_pi_div_two], ?_, ?_⟩
  · simpa [Real.cos_pi_div_two] using hd (Real.pi / 2)
  · rw [heq]
    convert (((Real.hasDerivAt_cos (Real.pi / 2)).const_mul (-3)).mul
      (Real.hasDerivAt_sin (Real.pi / 2))) using 1 <;>
      norm_num [Real.cos_pi_div_two, Real.sin_pi_div_two]

/-- The sign of the equatorial perturbation divided by its displacement
is the quadrupole growth sign. The equatorial value of the displacement
mode is `-1/2`, its polar slope is zero, and its second derivative is `3`. -/
theorem mullinsSekerka_quadrupole_equator_growth (Δ Γ R M : ℝ)
    (hΔ : 0 < Δ) (hR : 0 < R) (hM : 0 < M) :
    0 < (-2 : ℝ) * deriv (mullinsSekerkaMovingVelocity 1 Δ Γ R M
      (-1 / 2) 0 3 0 (fun _ => 0)) 0 ↔ 14 * Γ / Δ < R := by
  have hd := mullinsSekerka_moving_velocity_linearization 1 Δ Γ R M
    (-1 / 2) 0 3 0 hR (by norm_num) (fun _ => 0) (by fun_prop) rfl
  rw [hd.deriv]
  have he : (-2 : ℝ) * (-1 / 2 * mullinsSekerkaModeGrowth 1 Δ Γ R M) =
      mullinsSekerkaModeGrowth 1 Δ Γ R M := by ring
  rw [he, mullinsSekerkaModeGrowth_pos_iff 1 Δ Γ R M (by norm_num) hR hM,
    div_lt_iff₀ hΔ]
  norm_num [mullinsSekerkaModeFactor, mul_comm]

end Coelestis.Microstructure
