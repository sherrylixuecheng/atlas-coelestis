import Coelestis.Electromagnetism.DipoleRadiation
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# EL-20 · Rayleigh scattering (λ⁻⁴ law) and the Thomson cross section

A plane monochromatic wave with field `E(t) = cos(ωt) E₀` at a small isotropic scatterer induces
the point dipole `p(t) = Re(α E₀ e^{−iωt})` (complex polarizability `α`), which radiates as the
EL-12 oscillating dipole. The time-averaged scattered power is `|α|² |E₀|² ω⁴ / (12π ε₀ c³)`
(Rayleigh's `ω⁴ = (2πc/λ)⁴` law), the cross section `σ = |α|² ω⁴ / (6π ε₀² c⁴)` and the differential
cross section `|α|² ω⁴ / (16π² ε₀² c⁴) sin² Θ`. A free electron (`m ẍ = −e E`, steady state) has
`α = −e²/(m ω²)`, giving the frequency-independent Thomson values `dσ/dΩ = r_e² sin² Θ`,
`σ = (8π/3) r_e²` (also as the solid-angle integral of `dσ/dΩ`) and, for unpolarized light, the
average over two orthogonal polarizations `r_e² (1 + cos² θ)/2`. Statements, setting and what is not
covered: `CoelestisStatements/Electromagnetism/RayleighThomson.lean`.

**Proof sketch.** Writing `α = |α| e^{i arg α}`, the induced dipole is the EL-12 displacement
`cos(ωt′) |α| E₀` at the shifted time `t′ = t − arg α/ω`; second derivatives commute with the shift
(Mathlib `deriv_comp_sub_const`), so the flux and power at `t` are EL-12.2 and EL-12.3 at `t′`. The
time averages use `∫₀^{2π/ω} cos²(ωt − φ) dt = π/ω` (Mathlib `integral_comp_mul_sub`,
`integral_cos_sq`). The free-electron displacement `(e/(mω²)) cos(ωt) E₀` solves `m ẍ = −e E` by
EL-12.1. The solid-angle integral is EL-13.4 (`∫ sin² Θ dΩ = 8π/3`). For the unpolarized average,
`sin²∠(n, ê) = 1 − ⟪n, ê⟫²` for unit vectors and Parseval in the orthonormal basis `(ê₁, ê₂, k̂)`
gives `⟪n, ê₁⟫² + ⟪n, ê₂⟫² = 1 − ⟪n, k̂⟫² = 1 − cos² θ`.

Catalogue id EL-20 (propositions EL-20.1 – EL-20.13).
-/

namespace Coelestis.Electromagnetism

open Real MeasureTheory
open scoped InnerProductSpace

/-- The electric field `E(t) = Re(E₀ e^{−iωt}) = cos(ωt) E₀` of a linearly polarized plane
monochromatic wave at the position of the scatterer (real amplitude vector `E₀`). -/
noncomputable def incidentField (E₀ : EuclideanSpace ℝ (Fin 3)) (ω t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  Real.cos (ω * t) • E₀

/-- Assumption (linear isotropic response, dipole approximation): the scatterer is a point dipole
`p(t) = Re(α E₀ e^{−iωt})` with complex polarizability `α` (SI, `p = α E`). -/
noncomputable def inducedDipole (α : ℂ) (E₀ : EuclideanSpace ℝ (Fin 3)) (ω t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  (α * Complex.exp (-((ω * t : ℝ) : ℂ) * Complex.I)).re • E₀

/-- The far-zone radial energy flux at distance `r` in direction `n` scattered at time `t`: the EL-13
Larmor flux with `q a` replaced by `p̈(t)` (charge `1`, acceleration the second derivative of `p`). -/
noncomputable def scatteredFlux (ε₀ c r : ℝ) (n : EuclideanSpace ℝ (Fin 3)) (α : ℂ)
    (E₀ : EuclideanSpace ℝ (Fin 3)) (ω t : ℝ) : ℝ :=
  larmorFlux 1 ε₀ c r n (deriv (deriv (inducedDipole α E₀ ω)) t)

/-- The instantaneous scattered power through the sphere of radius `r`: the EL-13 Larmor power of
`p̈(t)`. -/
noncomputable def scatteredPower (ε₀ c r : ℝ) (α : ℂ) (E₀ : EuclideanSpace ℝ (Fin 3))
    (ω t : ℝ) : ℝ :=
  larmorPower 1 ε₀ c r (deriv (deriv (inducedDipole α E₀ ω)) t)

/-- The average `(ω/2π) ∫₀^{2π/ω} f(t) dt` of `f` over one period. -/
noncomputable def periodAverage (f : ℝ → ℝ) (ω : ℝ) : ℝ :=
  ω / (2 * π) * ∫ t in (0 : ℝ)..(2 * π / ω), f t

/-- The period-averaged scattered power `⟨P⟩`. -/
noncomputable def scatteredAveragePower (ε₀ c r : ℝ) (α : ℂ) (E₀ : EuclideanSpace ℝ (Fin 3))
    (ω : ℝ) : ℝ :=
  periodAverage (scatteredPower ε₀ c r α E₀ ω) ω

/-- The period-averaged intensity `I = ε₀ c |E₀|²/2` of the incident plane wave. -/
noncomputable def incidentIntensity (ε₀ c : ℝ) (E₀ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ε₀ * c * ‖E₀‖ ^ 2 / 2

/-- The total scattering cross section `σ = ⟨P⟩ / I`. -/
noncomputable def scatteringCrossSection (ε₀ c r : ℝ) (α : ℂ) (E₀ : EuclideanSpace ℝ (Fin 3))
    (ω : ℝ) : ℝ :=
  scatteredAveragePower ε₀ c r α E₀ ω / incidentIntensity ε₀ c E₀

/-- The differential cross section `dσ/dΩ = r² ⟨S · n⟩ / I` in direction `n`. -/
noncomputable def differentialCrossSection (ε₀ c r : ℝ) (n : EuclideanSpace ℝ (Fin 3)) (α : ℂ)
    (E₀ : EuclideanSpace ℝ (Fin 3)) (ω : ℝ) : ℝ :=
  periodAverage (scatteredFlux ε₀ c r n α E₀ ω) ω * r ^ 2 / incidentIntensity ε₀ c E₀

/-- Steady-state displacement `x(t) = (e/(m ω²)) cos(ωt) E₀` of a free electron (charge `−e`, mass
`m`) driven by the incident field: an EL-12 harmonic displacement. -/
noncomputable def freeElectronDisplacement (e m : ℝ) (E₀ : EuclideanSpace ℝ (Fin 3)) (ω : ℝ) :
    ℝ → EuclideanSpace ℝ (Fin 3) :=
  dipoleDisplacement ((e / (m * ω ^ 2)) • E₀) ω

/-- The free-electron polarizability `α = −e²/(m ω²)`. -/
noncomputable def freeElectronPolarizability (e m ω : ℝ) : ℂ :=
  ((-(e ^ 2 / (m * ω ^ 2)) : ℝ) : ℂ)

/-- The classical electron radius `r_e = e²/(4π ε₀ m c²)`. -/
noncomputable def classicalElectronRadius (e m ε₀ c : ℝ) : ℝ :=
  e ^ 2 / (4 * π * ε₀ * m * c ^ 2)

/-- `Re(α e^{−iωt}) = |α| cos(ωt − arg α)`. -/
private lemma re_mul_exp_neg (α : ℂ) (x : ℝ) :
    (α * Complex.exp (-(x : ℂ) * Complex.I)).re = ‖α‖ * Real.cos (x - Complex.arg α) := by
  have h : -(x : ℂ) * Complex.I = ((-x : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_sub,
    Real.cos_neg, Real.sin_neg, ← Complex.norm_mul_cos_arg, ← Complex.norm_mul_sin_arg]
  ring

/-- EL-20.1 · The induced dipole is the EL-12 oscillating dipole of amplitude `|α| E₀`, delayed by
the phase of `α`: `p(t) = cos(ω(t − arg α/ω)) |α| E₀`. -/
theorem inducedDipole_eq_dipoleDisplacement (α : ℂ) (E₀ : EuclideanSpace ℝ (Fin 3)) {ω : ℝ}
    (hω : ω ≠ 0) (t : ℝ) :
    inducedDipole α E₀ ω t =
      dipoleDisplacement (‖α‖ • E₀) ω (t - Complex.arg α / ω) := by
  rw [inducedDipole, dipoleDisplacement, re_mul_exp_neg, smul_smul, mul_sub,
    mul_div_cancel₀ _ hω, mul_comm]

/-- The second derivative of the induced dipole is that of the shifted EL-12 dipole. -/
private lemma inducedDipole_deriv_deriv (α : ℂ) (E₀ : EuclideanSpace ℝ (Fin 3)) {ω : ℝ} (hω : ω ≠ 0)
    (t : ℝ) :
    deriv (deriv (inducedDipole α E₀ ω)) t =
      deriv (deriv (dipoleDisplacement (‖α‖ • E₀) ω)) (t - Complex.arg α / ω) := by
  have hfun : inducedDipole α E₀ ω =
      fun t => dipoleDisplacement (‖α‖ • E₀) ω (t - Complex.arg α / ω) :=
    funext (inducedDipole_eq_dipoleDisplacement α E₀ hω)
  have h1 : deriv (inducedDipole α E₀ ω) =
      fun t => deriv (dipoleDisplacement (‖α‖ • E₀) ω) (t - Complex.arg α / ω) := by
    rw [hfun]; funext t; exact deriv_comp_sub_const _ _ t
  rw [h1]
  exact deriv_comp_sub_const _ _ t

/-- EL-20.2 · Angular distribution of the scattered flux:
`S · n = |α|² |E₀|² ω⁴ cos²(ωt − arg α) / (16π² ε₀ c³ r²) · sin² Θ`, `Θ = ∠(n, E₀)`. -/
theorem scatteredFlux_eq {ε₀ c r : ℝ} (hε₀ : 0 < ε₀) (hc : 0 < c) (hr : 0 < r)
    {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1) (α : ℂ) (E₀ : EuclideanSpace ℝ (Fin 3)) {ω : ℝ}
    (hω : ω ≠ 0) (t : ℝ) :
    scatteredFlux ε₀ c r n α E₀ ω t =
      ‖α‖ ^ 2 * ‖E₀‖ ^ 2 * ω ^ 4 * Real.cos (ω * t - Complex.arg α) ^ 2 /
          (16 * π ^ 2 * ε₀ * c ^ 3 * r ^ 2) *
        Real.sin (InnerProductGeometry.angle n E₀) ^ 2 := by
  have h := dipoleFlux_eq (q := 1) hε₀ hc hr hn (‖α‖ • E₀) ω (t - Complex.arg α / ω)
  rw [dipoleFlux, ← inducedDipole_deriv_deriv α E₀ hω] at h
  rw [scatteredFlux, h, one_smul, norm_smul, norm_norm, mul_sub, mul_div_cancel₀ _ hω]
  by_cases hα : α = 0
  · simp [hα]
  · rw [InnerProductGeometry.angle_smul_right_of_pos _ _ (norm_pos_iff.mpr hα)]
    ring

/-- EL-20.3 · Instantaneous scattered power:
`P(t) = |α|² |E₀|² ω⁴ cos²(ωt − arg α) / (6π ε₀ c³)`. -/
theorem scatteredPower_eq {ε₀ c r : ℝ} (hε₀ : 0 < ε₀) (hc : 0 < c) (hr : 0 < r) (α : ℂ)
    (E₀ : EuclideanSpace ℝ (Fin 3)) {ω : ℝ} (hω : ω ≠ 0) (t : ℝ) :
    scatteredPower ε₀ c r α E₀ ω t =
      ‖α‖ ^ 2 * ‖E₀‖ ^ 2 * ω ^ 4 * Real.cos (ω * t - Complex.arg α) ^ 2 /
        (6 * π * ε₀ * c ^ 3) := by
  have h := dipolePower_eq (q := 1) hε₀ hc hr (‖α‖ • E₀) ω (t - Complex.arg α / ω)
  rw [dipolePower, ← inducedDipole_deriv_deriv α E₀ hω] at h
  rw [scatteredPower, h, one_smul, norm_smul, norm_norm, mul_sub, mul_div_cancel₀ _ hω]
  ring

/-- `∫₀^{2π/ω} cos²(ωt − φ) dt = π/ω`. -/
private lemma integral_cos_sq_sub (φ : ℝ) {ω : ℝ} (hω : ω ≠ 0) :
    ∫ t in (0 : ℝ)..(2 * π / ω), Real.cos (ω * t - φ) ^ 2 = π / ω := by
  rw [intervalIntegral.integral_comp_mul_sub (fun x => Real.cos x ^ 2) hω, integral_cos_sq,
    mul_zero, mul_div_cancel₀ _ hω, zero_sub, Real.cos_neg, Real.sin_neg, Real.cos_sub,
    Real.sin_sub, Real.cos_two_pi, Real.sin_two_pi, smul_eq_mul]
  field_simp
  ring

/-- The period average of `A cos²(ωt − φ)` is `A/2`. -/
private lemma periodAverage_cos_sq (A φ : ℝ) {ω : ℝ} (hω : 0 < ω) :
    periodAverage (fun t => A * Real.cos (ω * t - φ) ^ 2) ω = A / 2 := by
  rw [periodAverage, intervalIntegral.integral_const_mul, integral_cos_sq_sub φ hω.ne']
  field_simp

/-- EL-20.4 · Rayleigh scattering: the period-averaged scattered power is
`⟨P⟩ = |α|² |E₀|² ω⁴ / (12π ε₀ c³)`, proportional to `ω⁴ |α|²`. -/
theorem scatteredAveragePower_eq {ε₀ c r : ℝ} (hε₀ : 0 < ε₀) (hc : 0 < c) (hr : 0 < r) (α : ℂ)
    (E₀ : EuclideanSpace ℝ (Fin 3)) {ω : ℝ} (hω : 0 < ω) :
    scatteredAveragePower ε₀ c r α E₀ ω =
      ‖α‖ ^ 2 * ‖E₀‖ ^ 2 * ω ^ 4 / (12 * π * ε₀ * c ^ 3) := by
  have hfun : scatteredPower ε₀ c r α E₀ ω = fun t =>
      ‖α‖ ^ 2 * ‖E₀‖ ^ 2 * ω ^ 4 / (6 * π * ε₀ * c ^ 3) *
        Real.cos (ω * t - Complex.arg α) ^ 2 := by
    funext t
    rw [scatteredPower_eq hε₀ hc hr α E₀ hω.ne']
    ring
  rw [scatteredAveragePower, hfun, periodAverage_cos_sq _ _ hω]
  field_simp
  ring

/-- EL-20.5 · The λ⁻⁴ law: at fixed `α`, for wavelength `λ = 2πc/ω`,
`⟨P⟩ = 4π³ c |α|² |E₀|² / (3 ε₀ λ⁴)`. -/
theorem scatteredAveragePower_wavelength {ε₀ c r : ℝ} (hε₀ : 0 < ε₀) (hc : 0 < c) (hr : 0 < r)
    (α : ℂ) (E₀ : EuclideanSpace ℝ (Fin 3)) {wl : ℝ} (hwl : 0 < wl) :
    scatteredAveragePower ε₀ c r α E₀ (2 * π * c / wl) =
      4 * π ^ 3 * c * ‖α‖ ^ 2 * ‖E₀‖ ^ 2 / (3 * ε₀ * wl ^ 4) := by
  rw [scatteredAveragePower_eq hε₀ hc hr α E₀ (by positivity)]
  have := pi_pos
  field_simp
  ring

/-- EL-20.6 · Rayleigh cross section: for `E₀ ≠ 0`, `σ = |α|² ω⁴ / (6π ε₀² c⁴)`. -/
theorem scatteringCrossSection_eq {ε₀ c r : ℝ} (hε₀ : 0 < ε₀) (hc : 0 < c) (hr : 0 < r) (α : ℂ)
    {E₀ : EuclideanSpace ℝ (Fin 3)} (hE₀ : E₀ ≠ 0) {ω : ℝ} (hω : 0 < ω) :
    scatteringCrossSection ε₀ c r α E₀ ω = ‖α‖ ^ 2 * ω ^ 4 / (6 * π * ε₀ ^ 2 * c ^ 4) := by
  have hE : ‖E₀‖ ≠ 0 := norm_ne_zero_iff.mpr hE₀
  rw [scatteringCrossSection, scatteredAveragePower_eq hε₀ hc hr α E₀ hω, incidentIntensity]
  have := pi_pos
  field_simp
  ring

/-- EL-20.7 · Rayleigh differential cross section: for `E₀ ≠ 0` and unit `n`,
`dσ/dΩ = |α|² ω⁴ / (16π² ε₀² c⁴) · sin² Θ`, `Θ = ∠(n, E₀)`. -/
theorem differentialCrossSection_eq {ε₀ c r : ℝ} (hε₀ : 0 < ε₀) (hc : 0 < c) (hr : 0 < r)
    {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1) (α : ℂ) {E₀ : EuclideanSpace ℝ (Fin 3)}
    (hE₀ : E₀ ≠ 0) {ω : ℝ} (hω : 0 < ω) :
    differentialCrossSection ε₀ c r n α E₀ ω =
      ‖α‖ ^ 2 * ω ^ 4 / (16 * π ^ 2 * ε₀ ^ 2 * c ^ 4) *
        Real.sin (InnerProductGeometry.angle n E₀) ^ 2 := by
  have hE : ‖E₀‖ ≠ 0 := norm_ne_zero_iff.mpr hE₀
  have hfun : scatteredFlux ε₀ c r n α E₀ ω = fun t =>
      ‖α‖ ^ 2 * ‖E₀‖ ^ 2 * ω ^ 4 / (16 * π ^ 2 * ε₀ * c ^ 3 * r ^ 2) *
        Real.sin (InnerProductGeometry.angle n E₀) ^ 2 * Real.cos (ω * t - Complex.arg α) ^ 2 := by
    funext t
    rw [scatteredFlux_eq hε₀ hc hr hn α E₀ hω.ne']
    ring
  rw [differentialCrossSection, hfun, periodAverage_cos_sq _ _ hω, incidentIntensity]
  have := pi_pos
  field_simp

/-- EL-20.8 · Free-electron response: the displacement `(e/(mω²)) cos(ωt) E₀` solves
`m ẍ = −e E(t)`, and the dipole `−e x(t)` is the induced dipole with `α = −e²/(m ω²)`. -/
theorem freeElectron_response {e m : ℝ} (hm : m ≠ 0) (E₀ : EuclideanSpace ℝ (Fin 3)) {ω : ℝ}
    (hω : ω ≠ 0) (t : ℝ) :
    m • deriv (deriv (freeElectronDisplacement e m E₀ ω)) t = -e • incidentField E₀ ω t ∧
      -e • freeElectronDisplacement e m E₀ ω t =
        inducedDipole (freeElectronPolarizability e m ω) E₀ ω t := by
  constructor
  · rw [freeElectronDisplacement, dipoleDisplacement_deriv_deriv, dipoleDisplacement,
      incidentField]
    simp only [smul_smul]
    congr 1
    field_simp
  · have hre : (Complex.exp (-((ω * t : ℝ) : ℂ) * Complex.I)).re = Real.cos (ω * t) := by
      rw [← Complex.ofReal_neg, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    rw [freeElectronDisplacement, dipoleDisplacement, inducedDipole, freeElectronPolarizability,
      Complex.re_ofReal_mul, hre]
    simp only [smul_smul]
    congr 1
    field_simp

/-- EL-20.9 · Thomson differential cross section: for a free electron, `E₀ ≠ 0` and unit `n`,
`dσ/dΩ = r_e² sin² Θ` with `r_e = e²/(4π ε₀ m c²)`, independent of the frequency. -/
theorem thomson_differentialCrossSection {ε₀ c r e m : ℝ} (hε₀ : 0 < ε₀) (hc : 0 < c)
    (hr : 0 < r) (hm : m ≠ 0) {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1)
    {E₀ : EuclideanSpace ℝ (Fin 3)} (hE₀ : E₀ ≠ 0) {ω : ℝ} (hω : 0 < ω) :
    differentialCrossSection ε₀ c r n (freeElectronPolarizability e m ω) E₀ ω =
      classicalElectronRadius e m ε₀ c ^ 2 * Real.sin (InnerProductGeometry.angle n E₀) ^ 2 := by
  rw [differentialCrossSection_eq hε₀ hc hr hn _ hE₀ hω, freeElectronPolarizability,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, classicalElectronRadius]
  have := pi_pos
  have := hω.ne'
  field_simp
  ring

/-- EL-20.10 · Thomson cross section as an angular integral: for a free electron and `E₀ ≠ 0`,
`∫ (dσ/dΩ) dΩ = (8π/3) r_e²` over the unit sphere. -/
theorem thomson_integral_differentialCrossSection {ε₀ c r e m : ℝ} (hε₀ : 0 < ε₀) (hc : 0 < c)
    (hr : 0 < r) (hm : m ≠ 0) {E₀ : EuclideanSpace ℝ (Fin 3)} (hE₀ : E₀ ≠ 0) {ω : ℝ}
    (hω : 0 < ω) :
    ∫ n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        differentialCrossSection ε₀ c r n.val (freeElectronPolarizability e m ω) E₀ ω
          ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere =
      8 * π / 3 * classicalElectronRadius e m ε₀ c ^ 2 := by
  have hpt (n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
      differentialCrossSection ε₀ c r n.val (freeElectronPolarizability e m ω) E₀ ω =
        classicalElectronRadius e m ε₀ c ^ 2 *
          Real.sin (InnerProductGeometry.angle n.val E₀) ^ 2 :=
    thomson_differentialCrossSection hε₀ hc hr hm (mem_sphere_zero_iff_norm.mp n.2) hE₀ hω
  simp_rw [hpt]
  rw [integral_const_mul, integral_sin_sq_angle_sphere hE₀]
  ring

/-- EL-20.11 · Thomson cross section: for a free electron and `E₀ ≠ 0`, `σ = ⟨P⟩/I = (8π/3) r_e²`,
independent of the frequency. -/
theorem thomson_crossSection {ε₀ c r e m : ℝ} (hε₀ : 0 < ε₀) (hc : 0 < c) (hr : 0 < r)
    (hm : m ≠ 0) {E₀ : EuclideanSpace ℝ (Fin 3)} (hE₀ : E₀ ≠ 0) {ω : ℝ} (hω : 0 < ω) :
    scatteringCrossSection ε₀ c r (freeElectronPolarizability e m ω) E₀ ω =
      8 * π / 3 * classicalElectronRadius e m ε₀ c ^ 2 := by
  rw [scatteringCrossSection_eq hε₀ hc hr _ hE₀ hω, freeElectronPolarizability,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, classicalElectronRadius]
  have := pi_pos
  have := hω.ne'
  field_simp
  ring

/-- For unit vectors, `sin² ∠(n, u) = 1 − ⟪n, u⟫²`. -/
private lemma sin_sq_angle_of_unit {n u : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1) (hu : ‖u‖ = 1) :
    Real.sin (InnerProductGeometry.angle n u) ^ 2 = 1 - ⟪n, u⟫_ℝ ^ 2 := by
  rw [Real.sin_sq, InnerProductGeometry.cos_angle, hn, hu, mul_one, div_one]

/-- EL-20.12 · Unpolarized geometry: for an orthonormal frame `(ê₁, ê₂, k̂)` (two polarizations
transverse to the propagation direction `k̂`) and a unit direction `n` at scattering angle
`θ = ∠(n, k̂)`, `sin² ∠(n, ê₁) + sin² ∠(n, ê₂) = 1 + cos² θ`. -/
theorem sin_sq_angle_add_sin_sq_angle {e₁ e₂ k n : EuclideanSpace ℝ (Fin 3)}
    (hFrame : Orthonormal ℝ ![e₁, e₂, k]) (hn : ‖n‖ = 1) :
    Real.sin (InnerProductGeometry.angle n e₁) ^ 2 +
        Real.sin (InnerProductGeometry.angle n e₂) ^ 2 =
      1 + Real.cos (InnerProductGeometry.angle n k) ^ 2 := by
  have h1 : ‖e₁‖ = 1 := by simpa using hFrame.1 0
  have h2 : ‖e₂‖ = 1 := by simpa using hFrame.1 1
  have h3 : ‖k‖ = 1 := by simpa using hFrame.1 2
  let b : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    (basisOfOrthonormalOfCardEqFinrank hFrame (by simp)).toOrthonormalBasis
      (by rw [coe_basisOfOrthonormalOfCardEqFinrank]; exact hFrame)
  have hb : ⇑b = ![e₁, e₂, k] := by
    simp [b, Module.Basis.coe_toOrthonormalBasis, coe_basisOfOrthonormalOfCardEqFinrank]
  have hsum := b.sum_sq_norm_inner_right n
  rw [hb, hn, Fin.sum_univ_three] at hsum
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Real.norm_eq_abs, sq_abs] at hsum
  rw [sin_sq_angle_of_unit hn h1, sin_sq_angle_of_unit hn h2, InnerProductGeometry.cos_angle, hn,
    h3, mul_one, div_one, real_inner_comm e₁, real_inner_comm e₂, real_inner_comm k] at *
  nlinarith [hsum]

/-- EL-20.13 · Unpolarized Thomson scattering: averaging `dσ/dΩ` over two orthogonal linear
polarizations `ê₁, ê₂ ⊥ k̂` (amplitude `E ≠ 0`) gives `r_e² (1 + cos² θ)/2`, `θ = ∠(n, k̂)`. -/
theorem thomson_unpolarized {ε₀ c r e m E : ℝ} (hε₀ : 0 < ε₀) (hc : 0 < c) (hr : 0 < r)
    (hm : m ≠ 0) {e₁ e₂ k n : EuclideanSpace ℝ (Fin 3)} (hFrame : Orthonormal ℝ ![e₁, e₂, k])
    (hn : ‖n‖ = 1) (hE : E ≠ 0) {ω : ℝ} (hω : 0 < ω) :
    (differentialCrossSection ε₀ c r n (freeElectronPolarizability e m ω) (E • e₁) ω +
        differentialCrossSection ε₀ c r n (freeElectronPolarizability e m ω) (E • e₂) ω) / 2 =
      classicalElectronRadius e m ε₀ c ^ 2 *
        ((1 + Real.cos (InnerProductGeometry.angle n k) ^ 2) / 2) := by
  have hne (i : Fin 3) : ![e₁, e₂, k] i ≠ 0 := fun h => by
    have := hFrame.1 i; rw [h, norm_zero] at this; exact zero_ne_one this
  have he₁ : E • e₁ ≠ 0 := smul_ne_zero hE (by simpa using hne 0)
  have he₂ : E • e₂ ≠ 0 := smul_ne_zero hE (by simpa using hne 1)
  rw [thomson_differentialCrossSection hε₀ hc hr hm hn he₁ hω,
    thomson_differentialCrossSection hε₀ hc hr hm hn he₂ hω,
    ← sin_sq_angle_add_sin_sq_angle hFrame hn]
  rcases lt_or_gt_of_ne hE with hneg | hpos
  · rw [InnerProductGeometry.angle_smul_right_of_neg _ _ hneg,
      InnerProductGeometry.angle_smul_right_of_neg _ _ hneg, InnerProductGeometry.angle_neg_right,
      InnerProductGeometry.angle_neg_right, Real.sin_pi_sub, Real.sin_pi_sub]
    ring
  · rw [InnerProductGeometry.angle_smul_right_of_pos _ _ hpos,
      InnerProductGeometry.angle_smul_right_of_pos _ _ hpos]
    ring

end Coelestis.Electromagnetism
