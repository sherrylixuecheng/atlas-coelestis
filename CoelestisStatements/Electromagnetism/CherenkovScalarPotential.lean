import CoelestisStatements.Electromagnetism.CherenkovPotentialField
import CoelestisStatements.Electromagnetism.CherenkovConservedTrack

/-!
# EL-44 · Scalar potential with endpoint charges, Lorenz gauge and the full far field

Theory: Frank–Tamm spectrum of Cherenkov radiation (EL-44), continuing the vector-potential
form of the EL-66 Green-field model (`CherenkovPotentialField`).

Setting: a point charge q rests at −vT e₃ for t < −T, moves along e₃ at speed v during
[−T, T] and rests at vT e₃ for t > T (`cherenkovClampTime`). The medium is homogeneous with
permeability μ and permittivity ε_m (`epsM`); ω is the angular frequency and κ the wave
number. Time dependence is e^{−iωt}, so a time profile f has frequency component
∫ f(t) e^{iωt} dt and ∂ₜ becomes −iω. The resting charges have no convergent Fourier
transform. Following the owner's choice (2026-12-26), the source is switched adiabatically:
it is multiplied by e^{−ε|t|} (`cherenkovSwitchWeight`) and ε → 0⁺ is taken afterwards.

What this module proves:
* `cherenkov_switched_clamped_integral`: for ε > 0 the switched transform of any continuous
  function of the clamped trajectory splits into the moving segment plus the two resting
  endpoints with weights e^{(iω−ε)T}/(ε−iω) and e^{−(iω+ε)T}/(ε+iω).
* `cherenkov_switched_charge_tendsto`, `cherenkov_switched_scalar_potential_tendsto`: as
  ε → 0⁺ the switched charge pairing and the switched scalar potential
  φ_ε = (q/ε_m) ∫ e^{iωt−ε|t|} G(x − X(t)) dt converge (ω ≠ 0, x off the axis) to the
  charge pairing ρ̂ and potential φ with endpoint terms (i/ω)(e^{iωT} G(x − vT e₃) −
  e^{−iωT} G(x + vT e₃)).
* `cherenkov_charge_continuity`: ρ̂ and the current of EL-66.14 satisfy the frequency-domain
  continuity equation −iω ρ̂ + ∇·Ĵ = 0 weakly, so the limit has the right endpoint charges.
* `cherenkovScalarPotential_hasDerivAt_line`: off the axis, φ is differentiable along every
  line, with the derivative under the integral sign.
* `cherenkov_lorenz_gauge`, `cherenkov_lorenz_gauge_div`: off the axis, ∇·A = iωμε_m φ.
* `cherenkov_full_field_far_tendsto`: for E = iωA − ∇φ (`cherenkovElectricField`, with ∇φ
  taken as genuine derivatives), R e^{−iκR} E(x_R(u)) tends to the drafts' radiation-zone
  amplitude `cherenkovRadiationE`, given the dispersion relation κ² = ω²με_m and |u| < 1.
* `cherenkov_full_field_sub_green_tendsto_zero`: R e^{−iκR} E minus the EL-66 field
  `cherenkovGreenTransverseE` tends to 0, so the EL-66 field is the full far-zone E.
* `cherenkov_full_field_longitudinal_tendsto_zero`: R (n·E)(x_R(u)) → 0.

Proof sketch: split ∫_ℝ at ±T; the outer pieces are complex exponential integrals. The
ε-dependence is continuous at ε = 0 when ω ≠ 0. The line derivative of
G(y) = e^{iκ|y|}/(4π|y|) is G(y)(iκ − 1/|y|) ⟨y, w⟩/|y|; off the axis it is bounded uniformly
on the track, so differentiation passes under the integral. For the Lorenz gauge,
∂₃ G(x − vs e₃) = −(1/v) ∂ₛ G(x − vs e₃), and integrating by parts against e^{iωs} gives the
endpoint terms of φ. In the far zone R e^{−iκR} G and its line derivatives converge uniformly on
the track (dominated convergence); the identity ia ∫_{−T}^{T} e^{ias} ds = e^{iaT} − e^{−iaT}
with a = ω − κvu, together with κ² = ω²με_m, cancels the longitudinal part.

Not covered: the weak Helmholtz equation for φ itself; H from Faraday's law instead of the
plane-wave relation; points on the axis; the exact near-zone Poynting flux; the joint (R, T)
limit; dispersion n(ω).

Catalogue id: EL-44. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Electromagnetism

open MeasureTheory Filter Set Matrix
open scoped Topology Matrix

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ### Adiabatically switched source -/

/-- Clamped time: the charge rests at the start point before −T and at the end point after T. -/
noncomputable def cherenkovClampTime (T t : ℝ) : ℝ := max (-T) (min T t)

/-- Adiabatic switching weight e^{iωt − ε|t|}. -/
noncomputable def cherenkovSwitchWeight (ω ε t : ℝ) : ℂ :=
  Complex.exp (((ω * t : ℝ) : ℂ) * Complex.I - ((ε * |t| : ℝ) : ℂ))

/-- Switched weight of the charge resting at the end point, e^{(iω−ε)T}/(ε − iω). -/
noncomputable def cherenkovEndCoeffPlus (ω ε T : ℝ) : ℂ :=
  Complex.exp (((ω : ℂ) * Complex.I - ε) * T) / ((ε : ℂ) - ω * Complex.I)

/-- Switched weight of the charge resting at the start point, e^{−(iω+ε)T}/(ε + iω). -/
noncomputable def cherenkovEndCoeffMinus (ω ε T : ℝ) : ℂ :=
  Complex.exp (-(((ω : ℂ) * Complex.I + ε) * T)) / ((ε : ℂ) + ω * Complex.I)

/-- Switched frequency-domain charge density q ∫ e^{iωt−ε|t|} δ(x − X(t)) dt paired with ψ. -/
noncomputable def cherenkovSwitchedChargePairing (q v T ω ε : ℝ) (ψ : E3 → ℂ) : ℂ :=
  (q : ℂ) * ∫ t : ℝ, cherenkovSwitchWeight ω ε t *
    ψ (cherenkovAxialPosition v (cherenkovClampTime T t))

/-- Frequency-domain charge density with endpoint charges, paired with ψ (limit ε → 0⁺). -/
noncomputable def cherenkovChargePairing (q v T ω : ℝ) (ψ : E3 → ℂ) : ℂ :=
  (q : ℂ) * ((∫ s in -T..T, Complex.exp (((ω * s : ℝ) : ℂ) * Complex.I) *
      ψ (cherenkovAxialPosition v s)) +
    Complex.I / ω * (Complex.exp (((ω * T : ℝ) : ℂ) * Complex.I) *
        ψ (cherenkovAxialPosition v T) -
      Complex.exp (((ω * (-T) : ℝ) : ℂ) * Complex.I) * ψ (cherenkovAxialPosition v (-T))))

/-- Switched scalar potential (q/ε_m) ∫ e^{iωt−ε|t|} G(x − X(t)) dt = G ⋆ ρ̂_ε / ε_m. -/
noncomputable def cherenkovSwitchedScalarPotential (q epsM ω κ v T ε : ℝ) (x : E3) : ℂ :=
  ((q / epsM : ℝ) : ℂ) * ∫ t : ℝ, cherenkovSwitchWeight ω ε t *
    helmholtzGreen3 κ (x - cherenkovAxialPosition v (cherenkovClampTime T t))

/-- Scalar potential of the moving charge with its resting endpoint charges (limit ε → 0⁺). -/
noncomputable def cherenkovScalarPotential (q epsM ω κ v T : ℝ) (x : E3) : ℂ :=
  ((q / epsM : ℝ) : ℂ) * (cherenkovTrackGreenPotential T ω κ v x +
    Complex.I / ω * (Complex.exp (((ω * T : ℝ) : ℂ) * Complex.I) *
        helmholtzGreen3 κ (x - cherenkovAxialPosition v T) -
      Complex.exp (((ω * (-T) : ℝ) : ℂ) * Complex.I) *
        helmholtzGreen3 κ (x - cherenkovAxialPosition v (-T))))

/-! ### Line derivatives -/

/-- Derivative of the outgoing Green function along w: G(y)(iκ − 1/|y|) ⟨y, w⟩/|y|. -/
noncomputable def helmholtzGreenDir3 (κ : ℝ) (y w : E3) : ℂ :=
  helmholtzGreen3 κ y * (Complex.I * κ - 1 / ((‖y‖ : ℝ) : ℂ)) * ((inner ℝ y w / ‖y‖ : ℝ) : ℂ)

/-- Track Green potential differentiated along w under the integral sign. -/
noncomputable def cherenkovTrackGreenDir (T ω κ v : ℝ) (x w : E3) : ℂ :=
  ∫ s in -T..T, Complex.exp (((ω * s : ℝ) : ℂ) * Complex.I) *
    helmholtzGreenDir3 κ (x - cherenkovAxialPosition v s) w

/-- Scalar potential differentiated along w under the integral sign. -/
noncomputable def cherenkovScalarPotentialDir (q epsM ω κ v T : ℝ) (x w : E3) : ℂ :=
  ((q / epsM : ℝ) : ℂ) * (cherenkovTrackGreenDir T ω κ v x w +
    Complex.I / ω * (Complex.exp (((ω * T : ℝ) : ℂ) * Complex.I) *
        helmholtzGreenDir3 κ (x - cherenkovAxialPosition v T) w -
      Complex.exp (((ω * (-T) : ℝ) : ℂ) * Complex.I) *
        helmholtzGreenDir3 κ (x - cherenkovAxialPosition v (-T)) w))

/-- Electric field E = iωA − ∇φ, with ∇φ the genuine coordinate derivatives of φ. -/
noncomputable def cherenkovElectricField (q μ epsM ω κ v T : ℝ) (x : E3) (i : Fin 3) : ℂ :=
  (ω : ℂ) * Complex.I * cherenkovTrackVectorPotential q μ ω κ v T x i -
    deriv (fun h : ℝ => cherenkovScalarPotential q epsM ω κ v T
      (x + h • EuclideanSpace.single i (1 : ℝ))) 0

/-- Unit vector n = (sin θ, 0, cos θ), u = cos θ, as a point of ℝ³. -/
noncomputable def cherenkovFarUnit (u : ℝ) : E3 :=
  cherenkovPolarSine u • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
    u • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)

/-! ### Elementary facts -/

/-- Line derivative of the outgoing Green function away from its pole. -/
theorem helmholtzGreen3_hasDerivAt_line (κ : ℝ) (y w : E3) (h₀ : ℝ) (hy : y + h₀ • w ≠ 0) :
    HasDerivAt (fun h : ℝ => helmholtzGreen3 κ (y + h • w))
      (helmholtzGreenDir3 κ (y + h₀ • w) w) h₀ := by
  sorry

/-! ### Off-axis bounds -/

/-! ### Differentiation under the integral sign -/

/-- Off the axis the track Green potential is differentiable along w, with the derivative
taken under the integral sign. -/
theorem cherenkovTrackGreenPotential_hasDerivAt_line (T ω κ v : ℝ) (x w : E3)
    (hOff : x 0 ≠ 0 ∨ x 1 ≠ 0) :
    HasDerivAt (fun h : ℝ => cherenkovTrackGreenPotential T ω κ v (x + h • w))
      (cherenkovTrackGreenDir T ω κ v x w) 0 := by
  sorry

/-- Off the axis the scalar potential is differentiable along every line. -/
theorem cherenkovScalarPotential_hasDerivAt_line (q epsM ω κ v T : ℝ) (x w : E3)
    (hOff : x 0 ≠ 0 ∨ x 1 ≠ 0) :
    HasDerivAt (fun h : ℝ => cherenkovScalarPotential q epsM ω κ v T (x + h • w))
      (cherenkovScalarPotentialDir q epsM ω κ v T x w) 0 := by
  sorry

/-! ### Lorenz gauge -/

/-- Axial derivative of the track Green potential, after integration by parts. -/
theorem cherenkov_trackGreenDir_axial (T ω κ v : ℝ) (x : E3) (hOff : x 0 ≠ 0 ∨ x 1 ≠ 0) :
    (v : ℂ) * cherenkovTrackGreenDir T ω κ v x (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) =
      (ω : ℂ) * Complex.I * cherenkovTrackGreenPotential T ω κ v x -
        (Complex.exp (((ω * T : ℝ) : ℂ) * Complex.I) *
            helmholtzGreen3 κ (x - cherenkovAxialPosition v T) -
          Complex.exp (((ω * (-T) : ℝ) : ℂ) * Complex.I) *
            helmholtzGreen3 κ (x - cherenkovAxialPosition v (-T))) := by
  sorry

/-- Lorenz gauge along the axis: ∂₃A₃ = iωμε_m φ off the axis. -/
theorem cherenkov_lorenz_gauge (q μ epsM ω κ v T : ℝ) (x : E3) (hOff : x 0 ≠ 0 ∨ x 1 ≠ 0)
    (hω : ω ≠ 0) (hε : epsM ≠ 0) :
    HasDerivAt (fun h : ℝ => cherenkovTrackVectorPotential q μ ω κ v T
        (x + h • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 2)
      ((ω : ℂ) * Complex.I * μ * epsM * cherenkovScalarPotential q epsM ω κ v T x) 0 := by
  sorry

/-- Lorenz gauge ∇·A = iωμε_m φ off the axis, with ∇·A the sum of coordinate derivatives. -/
theorem cherenkov_lorenz_gauge_div (q μ epsM ω κ v T : ℝ) (x : E3) (hOff : x 0 ≠ 0 ∨ x 1 ≠ 0)
    (hω : ω ≠ 0) (hε : epsM ≠ 0) :
    (∑ i : Fin 3, deriv (fun h : ℝ => cherenkovTrackVectorPotential q μ ω κ v T
        (x + h • EuclideanSpace.single i (1 : ℝ)) i) 0) =
      (ω : ℂ) * Complex.I * μ * epsM * cherenkovScalarPotential q epsM ω κ v T x := by
  sorry

/-! ### Switching limit -/

/-- For ε > 0 the switched transform of a function of the clamped trajectory splits into the
moving segment and the two resting endpoints. -/
theorem cherenkov_switched_clamped_integral (ω ε T : ℝ) (hε : 0 < ε) (hT : 0 ≤ T)
    (g : ℝ → ℂ) (hg : Continuous g) :
    (∫ t : ℝ, cherenkovSwitchWeight ω ε t * g (cherenkovClampTime T t)) =
      (∫ s in -T..T, cherenkovSwitchWeight ω ε s * g s) +
        cherenkovEndCoeffPlus ω ε T * g T + cherenkovEndCoeffMinus ω ε T * g (-T) := by
  sorry

/-- As ε → 0⁺ the switched charge pairing tends to the charge pairing with endpoint charges. -/
theorem cherenkov_switched_charge_tendsto (q v T ω : ℝ) (hT : 0 ≤ T) (hω : ω ≠ 0)
    (ψ : E3 → ℂ) (hψ : Continuous ψ) :
    Tendsto (fun ε => cherenkovSwitchedChargePairing q v T ω ε ψ) (𝓝[>] 0)
      (𝓝 (cherenkovChargePairing q v T ω ψ)) := by
  sorry

/-- As ε → 0⁺ the switched scalar potential tends, off the axis, to the scalar potential with
the endpoint charges. -/
theorem cherenkov_switched_scalar_potential_tendsto (q epsM ω κ v T : ℝ) (hT : 0 ≤ T)
    (hω : ω ≠ 0) (x : E3) (hOff : x 0 ≠ 0 ∨ x 1 ≠ 0) :
    Tendsto (fun ε => cherenkovSwitchedScalarPotential q epsM ω κ v T ε x) (𝓝[>] 0)
      (𝓝 (cherenkovScalarPotential q epsM ω κ v T x)) := by
  sorry

/-- Frequency-domain continuity equation −iω ρ̂ + ∇·Ĵ = 0, tested against a C¹ function:
iω ρ̂(ψ) + Ĵ(∇ψ) = 0, with Ĵ the current of `cherenkovTrackCurrentPairing`. -/
theorem cherenkov_charge_continuity (q v T ω : ℝ) (hω : ω ≠ 0) (ψ : E3 → ℂ)
    (hψ : ContDiff ℝ 1 ψ) :
    (ω : ℂ) * Complex.I * cherenkovChargePairing q v T ω ψ +
      cherenkovTrackCurrentPairing q v T ω
        (fun y => fderiv ℝ ψ y (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) 2 = 0 := by
  sorry

/-! ### Far zone -/

theorem cherenkovObserver_eq_smul (R u : ℝ) : cherenkovObserver R u = R • cherenkovFarUnit u := by
  sorry

/-- Far zone: R e^{−iκR} E(x_R(u)) tends to the drafts' radiation-zone amplitude. -/
theorem cherenkov_full_field_far_tendsto (q μ epsM ω κ v T u : ℝ) (hT : 0 ≤ T) (hu : |u| < 1)
    (hω : ω ≠ 0) (hε : epsM ≠ 0) (hDisp : κ ^ 2 = ω ^ 2 * μ * epsM) :
    Tendsto (fun R : ℝ => ((R : ℂ) * Complex.exp (-((κ * R : ℝ) : ℂ) * Complex.I)) •
        cherenkovElectricField q μ epsM ω κ v T (cherenkovObserver R u))
      atTop (𝓝 (cherenkovRadiationE q μ ω κ v T u)) := by
  sorry

/-- The EL-66 finite-radius field is the full far-zone field: R e^{−iκR} E(x_R(u)) minus
`cherenkovGreenTransverseE` tends to 0. -/
theorem cherenkov_full_field_sub_green_tendsto_zero (q μ epsM ω κ v T u : ℝ) (hT : 0 ≤ T)
    (hu : |u| < 1) (hω : ω ≠ 0) (hε : epsM ≠ 0) (hDisp : κ ^ 2 = ω ^ 2 * μ * epsM) :
    Tendsto (fun R : ℝ => ((R : ℂ) * Complex.exp (-((κ * R : ℝ) : ℂ) * Complex.I)) •
        cherenkovElectricField q μ epsM ω κ v T (cherenkovObserver R u) -
          cherenkovGreenTransverseE q μ ω κ v T u R)
      atTop (𝓝 0) := by
  sorry

/-- Far-zone vanishing of the longitudinal part: R (n·E)(x_R(u)) → 0. -/
theorem cherenkov_full_field_longitudinal_tendsto_zero (q μ epsM ω κ v T u : ℝ) (hT : 0 ≤ T)
    (hu : |u| < 1) (hω : ω ≠ 0) (hε : epsM ≠ 0) (hDisp : κ ^ 2 = ω ^ 2 * μ * epsM) :
    Tendsto (fun R : ℝ => (R : ℂ) * (cherenkovFarDirection u ⬝ᵥ
        cherenkovElectricField q μ epsM ω κ v T (cherenkovObserver R u)))
      atTop (𝓝 0) := by
  sorry

/-- The directional Helmholtz kernel is measurable, including its totalized values at the pole. -/
theorem helmholtzGreenDir3_measurable (κ : ℝ) (w : E3) :
    Measurable (fun y => helmholtzGreenDir3 κ y w) := by
  sorry

/-- A positive-radius observer with open-interval polar cosine is off the track axis. -/
theorem cherenkovObserver_offAxis (R u : ℝ) (hR : 0 < R) (hu : |u| < 1) :
    (cherenkovObserver R u) 0 ≠ 0 ∨ (cherenkovObserver R u) 1 ≠ 0 := by
  sorry

/-- Far-zone limit of the phase-removed, scaled directional derivative of the track potential. -/
theorem cherenkov_scaled_trackGreenDir_tendsto (T ω κ v u : ℝ) (w : E3) (hT : 0 ≤ T)
    (hu : |u| ≤ 1) :
    Tendsto (fun R : ℝ => (R : ℂ) * Complex.exp (-((κ * R : ℝ) : ℂ) * Complex.I) *
        cherenkovTrackGreenDir T ω κ v (cherenkovObserver R u) w)
      atTop (𝓝 (Complex.I * κ * ((inner ℝ (cherenkovFarUnit u) w : ℝ) : ℂ) *
        ((1 / (4 * Real.pi) : ℝ) : ℂ) * cherenkovTrackAmplitude T (ω - κ * v * u))) := by
  sorry

/-- The radius-scaled derivative of a single outgoing Green kernel is uniformly bounded
over all polar directions once the sphere is outside twice the source offset. -/
theorem cherenkov_scaled_greenDir_norm_le (κ R u z : ℝ) (w : E3) (hu : |u| ≤ 1)
    (hR2 : 2 ≤ R) (hz : 2 * |z| ≤ R) :
    ‖(R : ℂ) * Complex.exp (-((κ * R : ℝ) : ℂ) * Complex.I) *
      helmholtzGreenDir3 κ
        (cherenkovObserver R u - z • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) w‖ ≤
      1 / (2 * Real.pi) * (|κ| + 1) * ‖w‖ := by
  sorry

end Coelestis.Electromagnetism
