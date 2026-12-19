import CoelestisStatements.Electromagnetism.DipoleRadiation
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# EL-20 · Rayleigh scattering (λ⁻⁴ law) and the Thomson cross section (statement)

**Theory.** A plane monochromatic wave whose electric field at the scatterer is
`E(t) = Re(E₀ e^{−iωt}) = cos(ωt) E₀` falls on a scatterer much smaller than the wavelength. The
scatterer responds linearly and isotropically: it becomes a point dipole `p(t) = Re(α E₀ e^{−iωt})`
with complex polarizability `α`. Writing `α = |α| e^{i arg α}`, this is the EL-12 oscillating dipole
of amplitude `|α| E₀`, delayed by `arg α / ω`, so it radiates in the far zone

  `S · n̂ = |α|² |E₀|² ω⁴ cos²(ωt − arg α) / (16π² ε₀ c³ r²) · sin² Θ`,  `Θ = ∠(n̂, E₀)`,
  `P(t) = |α|² |E₀|² ω⁴ cos²(ωt − arg α) / (6π ε₀ c³)`,  `⟨P⟩ = |α|² |E₀|² ω⁴ / (12π ε₀ c³)`.

The averaged scattered power grows as `ω⁴ |α|²`; at fixed `α` and wavelength `λ = 2πc/ω` it is
`4π³ c |α|² |E₀|² / (3 ε₀ λ⁴)` (Rayleigh's `λ⁻⁴` law). Dividing by the incident intensity
`I = ε₀ c |E₀|²/2` gives `σ = |α|² ω⁴ / (6π ε₀² c⁴)` and `dσ/dΩ = |α|² ω⁴ / (16π² ε₀² c⁴) sin² Θ`.

For a free electron (charge `−e`, mass `m`), Newton's law `m ẍ = −e E(t)` has the steady-state
solution `x(t) = (e/(mω²)) cos(ωt) E₀`, so `p = −e x` corresponds to `α = −e²/(mω²)`. The `ω⁴`
cancels and Thomson's frequency-independent values follow: `dσ/dΩ = r_e² sin² Θ` with
`r_e = e²/(4π ε₀ m c²)`, and `σ = (8π/3) r_e²`, both as `⟨P⟩/I` and as the solid-angle integral of
`dσ/dΩ` (`∫ sin² Θ dΩ = 8π/3`, EL-13.4). Unpolarized light is modelled as the equal incoherent mixture
of two orthogonal linear polarizations `ê₁, ê₂` transverse to the propagation direction `k̂`; with
`θ = ∠(n̂, k̂)` the scattering angle, `sin² ∠(n̂, ê₁) + sin² ∠(n̂, ê₂) = 1 + cos² θ`, so the average
of the two differential cross sections is `r_e² (1 + cos² θ)/2`.

**Setting and assumptions.** SI units, vectors in `EuclideanSpace ℝ (Fin 3)`, `ε₀, c, r > 0`, `ω > 0`
(for the period averages), unit direction `n̂`, `E₀ ≠ 0` wherever `I` is divided by. Physical
assumptions are definitions documented as such: the incident field at the scatterer is the definition
`incidentField` (spatial variation over the scatterer neglected: size `≪ λ`); the response
`inducedDipole α E₀ ω t = Re(α e^{−iωt}) E₀` is the dipole approximation with a linear isotropic
polarizability (`p = α E`, SI); the scattered flux and power are the EL-13 Larmor flux and power of
the actual second derivative `p̈(t)` (charge `1`), i.e. EL-12's nonrelativistic far-zone dipole field,
with `t` standing for the retarded time; time averages are `(ω/2π) ∫₀^{2π/ω}`; the incident intensity
is the definition `I = ε₀ c |E₀|²/2` (period-averaged plane-wave Poynting flux, not derived here);
`dσ/dΩ = r² ⟨S · n̂⟩ / I`. The free electron is unbound (no restoring force, no damping): its
displacement is the definition `freeElectronDisplacement`, and EL-20.8 proves it solves `m ẍ = −e E`
and that `−e x` is the induced dipole with `α = −e²/(mω²)`; the charge symbol `e` may have either
sign. Unpolarized light is represented by the orthonormal frame `(ê₁, ê₂, k̂)` and the average of the
two polarized cross sections, not by a coherency matrix.

**Not covered here.** Derivation of the dipole radiation field from Maxwell's equations (EL-12/EL-13
take it as input); the polarizability of any particular scatterer (Clausius–Mossotti `α` of a
dielectric sphere, the Lorentz oscillator with resonance and damping, and hence the blue sky from a
real molecular `α(ω)` beyond "`α` independent of `ω`"); the sky's polarization; multiple and
collective scattering, interference between scatterers (Rayleigh's `N`-particle incoherent sum and
the turbidity/extinction coefficient); Mie scattering for sizes comparable to `λ`; radiation reaction
and the radiation-damped cross section; relativistic electron motion and the magnetic force;
Compton and Klein–Nishina corrections; quantum (Kramers–Heisenberg) treatment.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/Electromagnetism/RayleighThomson.lean` under the same names. Catalogue
id EL-20 (propositions EL-20.1 – EL-20.13).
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

/-- EL-20.1 · The induced dipole is the EL-12 oscillating dipole of amplitude `|α| E₀`, delayed by
the phase of `α`: `p(t) = cos(ω(t − arg α/ω)) |α| E₀`. -/
theorem inducedDipole_eq_dipoleDisplacement (α : ℂ) (E₀ : EuclideanSpace ℝ (Fin 3)) {ω : ℝ}
    (hω : ω ≠ 0) (t : ℝ) :
    inducedDipole α E₀ ω t =
      dipoleDisplacement (‖α‖ • E₀) ω (t - Complex.arg α / ω) := by
  sorry

/-- EL-20.2 · Angular distribution of the scattered flux:
`S · n = |α|² |E₀|² ω⁴ cos²(ωt − arg α) / (16π² ε₀ c³ r²) · sin² Θ`, `Θ = ∠(n, E₀)`. -/
theorem scatteredFlux_eq {ε₀ c r : ℝ} (hε₀ : 0 < ε₀) (hc : 0 < c) (hr : 0 < r)
    {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1) (α : ℂ) (E₀ : EuclideanSpace ℝ (Fin 3)) {ω : ℝ}
    (hω : ω ≠ 0) (t : ℝ) :
    scatteredFlux ε₀ c r n α E₀ ω t =
      ‖α‖ ^ 2 * ‖E₀‖ ^ 2 * ω ^ 4 * Real.cos (ω * t - Complex.arg α) ^ 2 /
          (16 * π ^ 2 * ε₀ * c ^ 3 * r ^ 2) *
        Real.sin (InnerProductGeometry.angle n E₀) ^ 2 := by
  sorry

/-- EL-20.3 · Instantaneous scattered power:
`P(t) = |α|² |E₀|² ω⁴ cos²(ωt − arg α) / (6π ε₀ c³)`. -/
theorem scatteredPower_eq {ε₀ c r : ℝ} (hε₀ : 0 < ε₀) (hc : 0 < c) (hr : 0 < r) (α : ℂ)
    (E₀ : EuclideanSpace ℝ (Fin 3)) {ω : ℝ} (hω : ω ≠ 0) (t : ℝ) :
    scatteredPower ε₀ c r α E₀ ω t =
      ‖α‖ ^ 2 * ‖E₀‖ ^ 2 * ω ^ 4 * Real.cos (ω * t - Complex.arg α) ^ 2 /
        (6 * π * ε₀ * c ^ 3) := by
  sorry

/-- EL-20.4 · Rayleigh scattering: the period-averaged scattered power is
`⟨P⟩ = |α|² |E₀|² ω⁴ / (12π ε₀ c³)`, proportional to `ω⁴ |α|²`. -/
theorem scatteredAveragePower_eq {ε₀ c r : ℝ} (hε₀ : 0 < ε₀) (hc : 0 < c) (hr : 0 < r) (α : ℂ)
    (E₀ : EuclideanSpace ℝ (Fin 3)) {ω : ℝ} (hω : 0 < ω) :
    scatteredAveragePower ε₀ c r α E₀ ω =
      ‖α‖ ^ 2 * ‖E₀‖ ^ 2 * ω ^ 4 / (12 * π * ε₀ * c ^ 3) := by
  sorry

/-- EL-20.5 · The λ⁻⁴ law: at fixed `α`, for wavelength `λ = 2πc/ω`,
`⟨P⟩ = 4π³ c |α|² |E₀|² / (3 ε₀ λ⁴)`. -/
theorem scatteredAveragePower_wavelength {ε₀ c r : ℝ} (hε₀ : 0 < ε₀) (hc : 0 < c) (hr : 0 < r)
    (α : ℂ) (E₀ : EuclideanSpace ℝ (Fin 3)) {wl : ℝ} (hwl : 0 < wl) :
    scatteredAveragePower ε₀ c r α E₀ (2 * π * c / wl) =
      4 * π ^ 3 * c * ‖α‖ ^ 2 * ‖E₀‖ ^ 2 / (3 * ε₀ * wl ^ 4) := by
  sorry

/-- EL-20.6 · Rayleigh cross section: for `E₀ ≠ 0`, `σ = |α|² ω⁴ / (6π ε₀² c⁴)`. -/
theorem scatteringCrossSection_eq {ε₀ c r : ℝ} (hε₀ : 0 < ε₀) (hc : 0 < c) (hr : 0 < r) (α : ℂ)
    {E₀ : EuclideanSpace ℝ (Fin 3)} (hE₀ : E₀ ≠ 0) {ω : ℝ} (hω : 0 < ω) :
    scatteringCrossSection ε₀ c r α E₀ ω = ‖α‖ ^ 2 * ω ^ 4 / (6 * π * ε₀ ^ 2 * c ^ 4) := by
  sorry

/-- EL-20.7 · Rayleigh differential cross section: for `E₀ ≠ 0` and unit `n`,
`dσ/dΩ = |α|² ω⁴ / (16π² ε₀² c⁴) · sin² Θ`, `Θ = ∠(n, E₀)`. -/
theorem differentialCrossSection_eq {ε₀ c r : ℝ} (hε₀ : 0 < ε₀) (hc : 0 < c) (hr : 0 < r)
    {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1) (α : ℂ) {E₀ : EuclideanSpace ℝ (Fin 3)}
    (hE₀ : E₀ ≠ 0) {ω : ℝ} (hω : 0 < ω) :
    differentialCrossSection ε₀ c r n α E₀ ω =
      ‖α‖ ^ 2 * ω ^ 4 / (16 * π ^ 2 * ε₀ ^ 2 * c ^ 4) *
        Real.sin (InnerProductGeometry.angle n E₀) ^ 2 := by
  sorry

/-- EL-20.8 · Free-electron response: the displacement `(e/(mω²)) cos(ωt) E₀` solves
`m ẍ = −e E(t)`, and the dipole `−e x(t)` is the induced dipole with `α = −e²/(m ω²)`. -/
theorem freeElectron_response {e m : ℝ} (hm : m ≠ 0) (E₀ : EuclideanSpace ℝ (Fin 3)) {ω : ℝ}
    (hω : ω ≠ 0) (t : ℝ) :
    m • deriv (deriv (freeElectronDisplacement e m E₀ ω)) t = -e • incidentField E₀ ω t ∧
      -e • freeElectronDisplacement e m E₀ ω t =
        inducedDipole (freeElectronPolarizability e m ω) E₀ ω t := by
  sorry

/-- EL-20.9 · Thomson differential cross section: for a free electron, `E₀ ≠ 0` and unit `n`,
`dσ/dΩ = r_e² sin² Θ` with `r_e = e²/(4π ε₀ m c²)`, independent of the frequency. -/
theorem thomson_differentialCrossSection {ε₀ c r e m : ℝ} (hε₀ : 0 < ε₀) (hc : 0 < c)
    (hr : 0 < r) (hm : m ≠ 0) {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1)
    {E₀ : EuclideanSpace ℝ (Fin 3)} (hE₀ : E₀ ≠ 0) {ω : ℝ} (hω : 0 < ω) :
    differentialCrossSection ε₀ c r n (freeElectronPolarizability e m ω) E₀ ω =
      classicalElectronRadius e m ε₀ c ^ 2 * Real.sin (InnerProductGeometry.angle n E₀) ^ 2 := by
  sorry

/-- EL-20.10 · Thomson cross section as an angular integral: for a free electron and `E₀ ≠ 0`,
`∫ (dσ/dΩ) dΩ = (8π/3) r_e²` over the unit sphere. -/
theorem thomson_integral_differentialCrossSection {ε₀ c r e m : ℝ} (hε₀ : 0 < ε₀) (hc : 0 < c)
    (hr : 0 < r) (hm : m ≠ 0) {E₀ : EuclideanSpace ℝ (Fin 3)} (hE₀ : E₀ ≠ 0) {ω : ℝ}
    (hω : 0 < ω) :
    ∫ n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        differentialCrossSection ε₀ c r n.val (freeElectronPolarizability e m ω) E₀ ω
          ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere =
      8 * π / 3 * classicalElectronRadius e m ε₀ c ^ 2 := by
  sorry

/-- EL-20.11 · Thomson cross section: for a free electron and `E₀ ≠ 0`, `σ = ⟨P⟩/I = (8π/3) r_e²`,
independent of the frequency. -/
theorem thomson_crossSection {ε₀ c r e m : ℝ} (hε₀ : 0 < ε₀) (hc : 0 < c) (hr : 0 < r)
    (hm : m ≠ 0) {E₀ : EuclideanSpace ℝ (Fin 3)} (hE₀ : E₀ ≠ 0) {ω : ℝ} (hω : 0 < ω) :
    scatteringCrossSection ε₀ c r (freeElectronPolarizability e m ω) E₀ ω =
      8 * π / 3 * classicalElectronRadius e m ε₀ c ^ 2 := by
  sorry

/-- EL-20.12 · Unpolarized geometry: for an orthonormal frame `(ê₁, ê₂, k̂)` (two polarizations
transverse to the propagation direction `k̂`) and a unit direction `n` at scattering angle
`θ = ∠(n, k̂)`, `sin² ∠(n, ê₁) + sin² ∠(n, ê₂) = 1 + cos² θ`. -/
theorem sin_sq_angle_add_sin_sq_angle {e₁ e₂ k n : EuclideanSpace ℝ (Fin 3)}
    (hFrame : Orthonormal ℝ ![e₁, e₂, k]) (hn : ‖n‖ = 1) :
    Real.sin (InnerProductGeometry.angle n e₁) ^ 2 +
        Real.sin (InnerProductGeometry.angle n e₂) ^ 2 =
      1 + Real.cos (InnerProductGeometry.angle n k) ^ 2 := by
  sorry

/-- EL-20.13 · Unpolarized Thomson scattering: averaging `dσ/dΩ` over two orthogonal linear
polarizations `ê₁, ê₂ ⊥ k̂` (amplitude `E ≠ 0`) gives `r_e² (1 + cos² θ)/2`, `θ = ∠(n, k̂)`. -/
theorem thomson_unpolarized {ε₀ c r e m E : ℝ} (hε₀ : 0 < ε₀) (hc : 0 < c) (hr : 0 < r)
    (hm : m ≠ 0) {e₁ e₂ k n : EuclideanSpace ℝ (Fin 3)} (hFrame : Orthonormal ℝ ![e₁, e₂, k])
    (hn : ‖n‖ = 1) (hE : E ≠ 0) {ω : ℝ} (hω : 0 < ω) :
    (differentialCrossSection ε₀ c r n (freeElectronPolarizability e m ω) (E • e₁) ω +
        differentialCrossSection ε₀ c r n (freeElectronPolarizability e m ω) (E • e₂) ω) / 2 =
      classicalElectronRadius e m ε₀ c ^ 2 *
        ((1 + Real.cos (InnerProductGeometry.angle n k) ^ 2) / 2) := by
  sorry

end Coelestis.Electromagnetism
