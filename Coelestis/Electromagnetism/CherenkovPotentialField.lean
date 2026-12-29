import Coelestis.Electromagnetism.CherenkovPowerLimit
import Coelestis.Electromagnetism.CherenkovTrackHelmholtz

/-!
# EL-44 · The Cherenkov Green-field model as the far field of a vector potential on ℝ³

Theory: Frank–Tamm spectrum of Cherenkov radiation (EL-44), in the Green-field model of
EL-66 (`CherenkovPowerLimit`).

Setting: a point charge q moves along the e₃ axis at speed v during [−T, T] in a homogeneous
medium with permeability μ; ω is the angular frequency and κ the wave number. Its
frequency-domain current is J(x) = q v e₃ ∫_{−T}^{T} e^{iωs} δ(x − v s e₃) ds, paired with
test functions by `cherenkovTrackCurrentPairing`. The vector potential
`cherenkovTrackVectorPotential` is the outgoing Green convolution A = μ G ⋆ J, that is
μ q v e₃ times the track Green potential of EL-71 (`cherenkovTrackGreenPotential`).
The observer point at radius R in the direction n = (sin θ, 0, cos θ), u = cos θ, is
`cherenkovObserver R u`.

What this module proves:
* `cherenkov_observer_dist`: for |u| ≤ 1 the distance from the observer to the track point
  z e₃ is the drafts' `cherenkovTrackDistance R u z`.
* `cherenkov_scaled_track_green_eq_potential`: the drafts' radius-scaled Green integral is
  exactly R e^{−iκR} times the track Green potential evaluated at the observer point.
* `cherenkov_track_vector_potential_weak_helmholtz`: each component of A satisfies the weak
  vector Helmholtz equation (Δ + κ²) A = −μ J against every compactly supported C² test
  function (from EL-71).
* `cherenkovPotentialRadiationE_eq`: the EL-66 field `cherenkovGreenTransverseE` equals the
  transverse part iω (A − (n·A) n) of iω A at the observer point, radius-scaled with the
  common phase removed. So the EL-66 finite-radius field is no longer a free-standing
  model expression: it is read off from a field on ℝ³ that solves the potential equation.
* `cherenkov_potential_radiation_field_tendsto`, `cherenkovPotentialSpherePower_eq`,
  `frankTamm_of_potential_sphere_power`, `frankTamm_of_potential_sphere_power_above_threshold`:
  the far-field and sphere-power limits of EL-66, restated for this field.

Proof sketch: the observer coordinates give ‖x − z e₃‖² = R² sin²θ + (R u − z)², which is the
drafts' distance because sin²θ = 1 − u² for |u| ≤ 1; the phase e^{iκ(d−R)} splits as
e^{iκd} e^{−iκR}. The weak equation is EL-71 multiplied by μ q v. The transverse part of
a e₃ is a sin θ (−u, 0, sin θ). The power statements follow by congruence on [−1, 1].

Not covered: the scalar potential (it needs the stationary endpoint charges of
`CherenkovConservedTrack`, whose frequency-domain transform requires a regularization) and
the Lorenz gauge condition; that the longitudinal part −∇φ − iω (n·A) n of E = iωA − ∇φ
vanishes in the far zone; H from Faraday's law instead of the plane-wave relation; the exact
near-zone Poynting flux; the joint (R, T) limit; dispersion n(ω).

Catalogue id: EL-44. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Electromagnetism

open MeasureTheory Filter Matrix
open scoped Topology Matrix

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- Observer point at radius R in the direction (sin θ, 0, cos θ), u = cos θ. -/
noncomputable def cherenkovObserver (R u : ℝ) : E3 :=
  (R * cherenkovPolarSine u) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
    (R * u) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)

/-- Frequency-domain vector potential μ G ⋆ J of the finite straight track current. -/
noncomputable def cherenkovTrackVectorPotential (q μ ω κ v T : ℝ) (x : E3) : Fin 3 → ℂ :=
  ![0, 0, ((μ * q * v : ℝ) : ℂ) * cherenkovTrackGreenPotential T ω κ v x]

/-- Pairing of the frequency-domain track current q v e₃ ∫ e^{iωs} δ(x − v s e₃) ds with a
test function. -/
noncomputable def cherenkovTrackCurrentPairing (q v T ω : ℝ) (φ : E3 → ℂ) : Fin 3 → ℂ :=
  ![0, 0, ((q * v : ℝ) : ℂ) * ∫ s in -T..T,
    Complex.exp (((ω * s : ℝ) : ℂ) * Complex.I) * φ (cherenkovAxialPosition v s)]

/-- Far direction n = (sin θ, 0, cos θ) as a complex vector. -/
noncomputable def cherenkovFarDirection (u : ℝ) : Fin 3 → ℂ :=
  ![(cherenkovPolarSine u : ℂ), 0, (u : ℂ)]

/-- Radius-scaled transverse part of iω A at the observer point, common phase removed. -/
noncomputable def cherenkovPotentialRadiationE (q μ ω κ v T u R : ℝ) : Fin 3 → ℂ :=
  let A := ((R : ℂ) * Complex.exp (-((κ * R : ℝ) : ℂ) * Complex.I)) •
    cherenkovTrackVectorPotential q μ ω κ v T (cherenkovObserver R u)
  let n := cherenkovFarDirection u
  ((ω : ℂ) * Complex.I) • (A - (n ⬝ᵥ A) • n)

/-- Plane-wave magnetic amplitude of the potential radiation field. -/
noncomputable def cherenkovPotentialRadiationH (q μ ω κ v T u R : ℝ) : Fin 3 → ℂ :=
  ((κ / (μ * ω) : ℝ) : ℂ) •
    (cherenkovFarDirection u ⨯₃ cherenkovPotentialRadiationE q μ ω κ v T u R)

/-- Spectral power of the potential radiation field through the sphere of radius R. -/
noncomputable def cherenkovPotentialSpherePower (q μ ω κ v T R : ℝ) : ℝ :=
  2 * Real.pi * ∫ u in (-1 : ℝ)..1,
    (cherenkovFarDirection u ⬝ᵥ (cherenkovPotentialRadiationE q μ ω κ v T u R ⨯₃
      fun i => star (cherenkovPotentialRadiationH q μ ω κ v T u R i))).re / Real.pi

private theorem cherenkovPolarSine_sq (u : ℝ) (hu : |u| ≤ 1) :
    cherenkovPolarSine u ^ 2 = 1 - u ^ 2 := by
  have hu₂ : 0 ≤ 1 - u ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg u) hu 2
    simpa [sq_abs] using sub_nonneg.mpr h
  rw [cherenkovPolarSine, Real.sq_sqrt (le_max_left _ _), max_eq_right hu₂]

/-- The observer's distance to the axial source point z e₃ is the drafts' track distance. -/
theorem cherenkov_observer_dist (R u z : ℝ) (hu : |u| ≤ 1) :
    ‖cherenkovObserver R u - z • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)‖ =
      cherenkovTrackDistance R u z := by
  rw [EuclideanSpace.norm_eq, cherenkovTrackDistance]
  congr 1
  have hs := cherenkovPolarSine_sq u hu
  simp only [Fin.sum_univ_three, cherenkovObserver, PiLp.sub_apply, PiLp.add_apply,
    PiLp.smul_apply, PiLp.single_apply, Real.norm_eq_abs, sq_abs, smul_eq_mul]
  simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, mul_one, mul_zero, add_zero, zero_add,
    sub_zero]
  linear_combination R ^ 2 * hs

/-- The drafts' radius-scaled Green integral is R e^{−iκR} times the track Green potential at
the observer point. -/
theorem cherenkov_scaled_track_green_eq_potential (T ω κ v u R : ℝ) (hu : |u| ≤ 1) :
    cherenkovScaledTrackGreen T ω κ v u R =
      (R : ℂ) * Complex.exp (-((κ * R : ℝ) : ℂ) * Complex.I) *
        cherenkovTrackGreenPotential T ω κ v (cherenkovObserver R u) := by
  unfold cherenkovScaledTrackGreen cherenkovTrackGreenPotential
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ => ?_
  simp only [helmholtzGreen3, cherenkovAxialPosition]
  rw [cherenkov_observer_dist R u (v * s) hu]
  set d := cherenkovTrackDistance R u (v * s)
  have hExp : Complex.exp (((ω * s + κ * (d - R) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((ω * s : ℝ) : ℂ) * Complex.I) * Complex.exp (Complex.I * κ * d) *
        Complex.exp (-((κ * R : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hExp]
  push_cast
  ring

/-- Weak vector Helmholtz equation (Δ + κ²) A = −μ J for the track vector potential. -/
theorem cherenkov_track_vector_potential_weak_helmholtz (q μ ω κ v T : ℝ) (φ : E3 → ℂ)
    (hSmooth : ContDiff ℝ 2 φ) (hSupport : HasCompactSupport φ) (i : Fin 3) :
    (∫ x : E3, cherenkovTrackVectorPotential q μ ω κ v T x i *
      (coordLaplacian3 φ x + (κ : ℂ) ^ 2 * φ x)) =
      -((μ : ℂ) * cherenkovTrackCurrentPairing q v T ω φ i) := by
  fin_cases i
  · simp [cherenkovTrackVectorPotential, cherenkovTrackCurrentPairing]
  · simp [cherenkovTrackVectorPotential, cherenkovTrackCurrentPairing]
  · simp only [cherenkovTrackVectorPotential, cherenkovTrackCurrentPairing, Fin.reduceFinMk,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    simp_rw [mul_assoc]
    rw [integral_const_mul, cherenkov_track_green_weak_helmholtz T ω κ v φ hSmooth hSupport]
    push_cast
    ring

/-- The EL-66 finite-radius Green field is the transverse part of iω A at the observer point. -/
theorem cherenkovPotentialRadiationE_eq (q μ ω κ v T u R : ℝ) (hu : |u| ≤ 1) :
    cherenkovPotentialRadiationE q μ ω κ v T u R = cherenkovGreenTransverseE q μ ω κ v T u R := by
  have hs : ((cherenkovPolarSine u : ℝ) : ℂ) ^ 2 = 1 - (u : ℂ) ^ 2 := by
    exact_mod_cast cherenkovPolarSine_sq u hu
  funext i
  simp only [cherenkovPotentialRadiationE, cherenkovGreenTransverseE,
    cherenkov_scaled_track_green_eq_potential T ω κ v u R hu, cherenkovTrackVectorPotential,
    cherenkovFarDirection]
  generalize Complex.exp (-((κ * R : ℝ) : ℂ) * Complex.I) = w
  generalize cherenkovTrackGreenPotential T ω κ v (cherenkovObserver R u) = P
  generalize cherenkovPolarSine u = s at hs ⊢
  fin_cases i <;>
    simp [dotProduct, Fin.sum_univ_three] <;>
    first
    | ring1
    | linear_combination (-(ω : ℂ) * Complex.I * (R : ℂ) * w * ((μ : ℂ) * q * v) * P) * hs

/-- Radius limit of the potential radiation field: the drafts' radiation-zone amplitude. -/
theorem cherenkov_potential_radiation_field_tendsto (q μ ω κ v T u : ℝ)
    (hT : 0 ≤ T) (hu : |u| ≤ 1) :
    Tendsto (cherenkovPotentialRadiationE q μ ω κ v T u) atTop
      (𝓝 (cherenkovRadiationE q μ ω κ v T u)) := by
  have h := cherenkov_green_transverse_field_tendsto q μ ω κ v T u hT hu
  refine h.congr fun R => ?_
  exact (cherenkovPotentialRadiationE_eq q μ ω κ v T u R hu).symm

/-- The sphere power of the potential radiation field equals the EL-66 Green sphere power. -/
theorem cherenkovPotentialSpherePower_eq (q μ ω κ v T R : ℝ) :
    cherenkovPotentialSpherePower q μ ω κ v T R = cherenkovGreenSpherePower q μ ω κ v T R := by
  unfold cherenkovPotentialSpherePower cherenkovGreenSpherePower
  refine congrArg (fun t => 2 * Real.pi * t) (intervalIntegral.integral_congr fun u hu => ?_)
  have hu' : |u| ≤ 1 := by
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hu
    exact abs_le.mpr hu
  show _ = cherenkovGreenPoyntingSpectrum q μ ω κ v T u R
  rw [cherenkovGreenPoyntingSpectrum, cherenkovGreenTransverseH,
    ← cherenkovPotentialRadiationE_eq q μ ω κ v T u R hu']
  rfl

/-- Frank–Tamm from the potential radiation field: radius limit, then long-track limit. -/
theorem frankTamm_of_potential_sphere_power (q μ ω v c n : ℝ)
    (hμ : 0 < μ) (hω : 0 < ω) (hv : 0 < v) (hc : 0 < c) (hn : 0 < n) :
    (∀ T : ℝ, 0 ≤ T →
      Tendsto (fun R => cherenkovPotentialSpherePower q μ ω (n * ω / c) v T R / (2 * v * T))
        atTop (𝓝 (cherenkovTrackSpectrumPerLength q μ ω (n * ω / c) v T))) ∧
    Tendsto (fun T => cherenkovTrackSpectrumPerLength q μ ω (n * ω / c) v T) atTop
      (𝓝 (if c < v * n then frankTamm q μ ω v c n else 0)) := by
  simp_rw [cherenkovPotentialSpherePower_eq]
  exact frankTamm_of_green_sphere_power q μ ω v c n hμ hω hv hc hn

/-- Above threshold (c < v n) the iterated limit for the potential radiation field is the
Frank–Tamm spectrum. -/
theorem frankTamm_of_potential_sphere_power_above_threshold (q μ ω v c n : ℝ)
    (hμ : 0 < μ) (hω : 0 < ω) (hv : 0 < v) (hc : 0 < c) (hn : 0 < n)
    (hAbove : c < v * n) :
    Tendsto (fun T => limUnder atTop
        (fun R => cherenkovPotentialSpherePower q μ ω (n * ω / c) v T R / (2 * v * T)))
      atTop (𝓝 (frankTamm q μ ω v c n)) := by
  simp_rw [cherenkovPotentialSpherePower_eq]
  exact frankTamm_of_green_sphere_power_above_threshold q μ ω v c n hμ hω hv hc hn hAbove

end Coelestis.Electromagnetism
