import CoelestisStatements.Electromagnetism.Larmor
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# EL-12 · Radiated power of an oscillating electric dipole (statement)

**Theory.** A charge `q` oscillates about a fixed opposite charge `−q` (which does not radiate) with
displacement `d(t) = d₀ cos ωt`, so the dipole moment is `p(t) = p₀ cos ωt` with amplitude
`p₀ = q d₀`. Its acceleration is `d̈(t) = −ω² d(t)`, and the Larmor formula (EL-13) applied at each
instant gives the radiated energy flux through a sphere of radius `r` in direction `n̂`,

  `S · n̂ = |p₀|² ω⁴ cos² ωt / (16 π² ε₀ c³ r²) · sin² θ`,  `θ` = angle between `n̂` and `p₀`,

(the doughnut pattern: nothing along the dipole axis, maximal broadside), the instantaneous total
power

  `P(t) = |p₀|² ω⁴ cos² ωt / (6 π ε₀ c³)`,

and, averaged over one period `T = 2π/ω`, the classic dipole formula

  `⟨P⟩ = |p₀|² ω⁴ / (12 π ε₀ c³)`.

**Setting.** As in EL-13: SI units, `ε₀ > 0`, `c > 0`, `r > 0`, vectors in
`EuclideanSpace ℝ (Fin 3)`, `dΩ` = Mathlib's surface measure on the unit sphere, `θ` =
`InnerProductGeometry.angle n d₀`. The displacement is the definition `dipoleDisplacement d₀ ω t =
cos(ωt) • d₀`; the acceleration fed into the Larmor flux and power is its actual second time
derivative `deriv (deriv (dipoleDisplacement d₀ ω)) t`, not a formula put in by hand. The period
average is `(ω/2π) ∫₀^{2π/ω} P(t) dt` for `ω > 0`. The flux formula holds for every `d₀`, `ω`, `t`
(when `p₀ = 0` or `cos ωt = 0` both sides vanish).

**This is the nonrelativistic point-dipole limit inherited from EL-13.** The radiation field
`E_rad = q/(4π ε₀ c² r) n̂ × (n̂ × a)` is taken as input there; so here the oscillation amplitude must
be small compared with the distance and with the wavelength (`|d₀| ≪ λ = 2πc/ω ≪ r`, equivalently
`ω |d₀| ≪ c`), and `t` stands for the retarded time `t − r/c` at the observer.

**Not covered here.** Derivation of the radiation field from Maxwell's equations or from Hertz's
retarded dipole potentials (EL-14), the near and intermediate zones (`1/r²`, `1/r³` field terms),
finite antennas (half-wave dipole) and radiation resistance, magnetic-dipole and electric-quadrupole
radiation, relativistic oscillation speeds, radiation reaction and damping of the oscillation, and
the quantum (spontaneous emission, Einstein A coefficient) analogue.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/Electromagnetism/DipoleRadiation.lean` under the same names. Catalogue
id EL-12 (propositions EL-12.1 – EL-12.4).
-/

namespace Coelestis.Electromagnetism

open Real MeasureTheory
open scoped InnerProductSpace

/-- The displacement `d(t) = d₀ cos ωt` of a charge oscillating harmonically about the origin with
vector amplitude `d₀` and angular frequency `ω`. -/
noncomputable def dipoleDisplacement (d₀ : EuclideanSpace ℝ (Fin 3)) (ω t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  Real.cos (ω * t) • d₀

/-- The radial energy flux `S · n` at distance `r` in direction `n` at time `t` radiated by a charge
`q` with displacement `d₀ cos ωt`: the Larmor flux of its acceleration `d̈(t)`. -/
noncomputable def dipoleFlux (q ε₀ c r : ℝ) (n d₀ : EuclideanSpace ℝ (Fin 3)) (ω t : ℝ) : ℝ :=
  larmorFlux q ε₀ c r n (deriv (deriv (dipoleDisplacement d₀ ω)) t)

/-- The instantaneous total power radiated at time `t` by a charge `q` with displacement
`d₀ cos ωt`: the Larmor power (flux integrated over a sphere of radius `r`) of `d̈(t)`. -/
noncomputable def dipolePower (q ε₀ c r : ℝ) (d₀ : EuclideanSpace ℝ (Fin 3)) (ω t : ℝ) : ℝ :=
  larmorPower q ε₀ c r (deriv (deriv (dipoleDisplacement d₀ ω)) t)

/-- The power averaged over one period `T = 2π/ω`: `⟨P⟩ = (1/T) ∫₀^T P(t) dt`. -/
noncomputable def dipoleAveragePower (q ε₀ c r : ℝ) (d₀ : EuclideanSpace ℝ (Fin 3)) (ω : ℝ) : ℝ :=
  ω / (2 * π) * ∫ t in (0 : ℝ)..(2 * π / ω), dipolePower q ε₀ c r d₀ ω t

/-- EL-12.1 · A harmonically oscillating charge has acceleration `d̈(t) = −ω² d(t)`. -/
theorem dipoleDisplacement_deriv_deriv (d₀ : EuclideanSpace ℝ (Fin 3)) (ω t : ℝ) :
    deriv (deriv (dipoleDisplacement d₀ ω)) t = -(ω ^ 2) • dipoleDisplacement d₀ ω t := by
  sorry

/-- EL-12.2 · Angular distribution of the dipole radiation: with `p₀ = q d₀`,
`S · n = |p₀|² ω⁴ cos² ωt / (16 π² ε₀ c³ r²) · sin² θ`, `θ` the angle between `n` and `d₀`. -/
theorem dipoleFlux_eq {q ε₀ c r : ℝ} (hε₀ : 0 < ε₀) (hc : 0 < c) (hr : 0 < r)
    {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1) (d₀ : EuclideanSpace ℝ (Fin 3)) (ω t : ℝ) :
    dipoleFlux q ε₀ c r n d₀ ω t =
      ‖q • d₀‖ ^ 2 * ω ^ 4 * Real.cos (ω * t) ^ 2 / (16 * π ^ 2 * ε₀ * c ^ 3 * r ^ 2) *
        Real.sin (InnerProductGeometry.angle n d₀) ^ 2 := by
  sorry

/-- EL-12.3 · Instantaneous radiated power of the oscillating dipole, with `p₀ = q d₀`:
`P(t) = |p₀|² ω⁴ cos² ωt / (6 π ε₀ c³)` through any sphere around it. -/
theorem dipolePower_eq {q ε₀ c r : ℝ} (hε₀ : 0 < ε₀) (hc : 0 < c) (hr : 0 < r)
    (d₀ : EuclideanSpace ℝ (Fin 3)) (ω t : ℝ) :
    dipolePower q ε₀ c r d₀ ω t =
      ‖q • d₀‖ ^ 2 * ω ^ 4 * Real.cos (ω * t) ^ 2 / (6 * π * ε₀ * c ^ 3) := by
  sorry

/-- EL-12.4 · Period-averaged radiated power of the oscillating electric dipole, with `p₀ = q d₀`:
`⟨P⟩ = |p₀|² ω⁴ / (12 π ε₀ c³)`. -/
theorem dipoleAveragePower_eq {q ε₀ c r : ℝ} (hε₀ : 0 < ε₀) (hc : 0 < c) (hr : 0 < r)
    (d₀ : EuclideanSpace ℝ (Fin 3)) {ω : ℝ} (hω : 0 < ω) :
    dipoleAveragePower q ε₀ c r d₀ ω = ‖q • d₀‖ ^ 2 * ω ^ 4 / (12 * π * ε₀ * c ^ 3) := by
  sorry

end Coelestis.Electromagnetism
