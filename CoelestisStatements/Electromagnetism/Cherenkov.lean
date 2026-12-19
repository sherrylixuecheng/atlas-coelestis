import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# EL-21 · Cherenkov radiation: emission threshold and cone angle (Huygens construction) (statement)

**Theory.** A point charge `q` moving uniformly with speed `v` along the `z` axis through a
homogeneous, isotropic, nonmagnetic, lossless medium of refractive index `n` (at the frequency
considered) emits Cherenkov radiation only if `v n > c`. In Huygens' picture the disturbance emitted
when the charge was at `z = v s` spreads as a spherical wavelet with phase speed `c/n`; it reaches the
point with axial coordinate `z` and distance `ρ` from the axis at the *arrival time*

  `T(s) = s + n √((z − v s)² + ρ²) / c`.

Wavelets reinforce (common envelope, stationary phase) at an emission time where `T'(s) = 0`, i.e.
`1 − (n v / c) cos θ = 0`, where `θ` is the angle between the velocity and the direction from the
emission point to the observation point. Hence

* `T'(s) = 1 − n v cos θ(s) / c`;
* off the axis a stationary emission time exists **iff** `n v > c` (Cherenkov threshold); for
  `n v ≤ c` the arrival time is strictly increasing in `s` (no envelope, no Cherenkov front);
* at every stationary emission time `cos θ = c / (n v)` (Cherenkov cone angle);
* for `n v > c` the first arrival time at `(z, ρ)` is `z/v + |ρ| √(n²v²/c² − 1) / v`, attained at a
  stationary emission time, so the wavefront at time `t` is the cone `v t − z = |ρ| √(n²v²/c² − 1)`
  with apex at the charge and half-angle `α` given by `sin α = c / (n v)` (so `α = π/2 − θ`).

For the Frank–Tamm spectral factor `F = (q² μ ω / 4π)(1 − c²/(v² n²))` only algebraic properties
are proved, not its derivation. In SI units `μ` is the absolute permeability; in this nonmagnetic
setting `μ = μ₀`, and `q² μ₀ ω/(4π)` has units J·s/m, as required for energy per path length per
angular frequency. The physical spectrum uses `F` only where `n v > c` and is zero at or below
threshold; `frankTamm` is the raw factor, which is negative below threshold. The factor is positive iff
`n v > c` (for `q ≠ 0`, `μ, ω, v, n, c > 0`) and equals `(q² μ ω / 4π) sin² θ` with
`θ = arccos(c/(n v))` above threshold. With `q = e`, `μ = μ₀`, `μ₀ ε₀ c² = 1` and
`α_fs = e²/(4π ε₀ ħ c)`, above threshold the photon number per unit length and angular frequency
`(dW/dx dω)/(ħ ω)` is `(α_fs / c)(1 − c²/(v² n²))`.

**Setting.** SI units; `z` and `ρ` are lengths, `s` and `t` are times, `c` and `v` are speeds, and `n`
is dimensionless. By axial symmetry the observation point is described by its axial coordinate `z`
and its signed transverse distance `ρ` (off-axis means `ρ ≠ 0`); `c > 0`, `n > 0`, `v > 0` are explicit
hypotheses. The index `n` is that at one fixed frequency (dispersion enters only through which
frequencies satisfy `n(ω) v > c`). The whole infinite straight trajectory is used in the Huygens
model. The first-arrival time is the minimum for these phase-speed wavelets, not a claim about the
signal front in a dispersive medium.

**Proof sketch.** Chain rule for `√`; `|z − v s| < R(s)` off axis gives `T' > 0` when `n v ≤ c`; for
`n v > c` the explicit point `z − v s = |ρ| / γ`, `γ = √(n²v²/c² − 1)`, is stationary; the lower bound is
Cauchy–Schwarz `w + |ρ| γ ≤ √(w² + ρ²) √(1 + γ²)`.

**Not covered.** The derivation of the Frank–Tamm formula itself (separate entry EL-45): the Fourier-space field of a
uniformly moving charge in a dispersive medium, the radiation condition, the large-distance (Hankel)
asymptotics or the Plemelj prescription of the transverse-momentum integral, and the energy flux
through a cylinder around the path. Also not covered: the link to the Liénard–Wiechert potentials of
EL-14 (stated there only for subluminal motion in vacuum), polarization of the emitted field,
absorption, magnetic media, finite path length and transition radiation.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/Electromagnetism/Cherenkov.lean` under the same names.
Catalogue id EL-21; the Frank–Tamm derivation is the separate todo entry EL-45.
-/

namespace Coelestis.Electromagnetism

open Real

/-- Arrival time at the point (axial coordinate `z`, transverse distance `ρ`) of the wavelet emitted,
with phase speed `c / n`, when the charge moving at speed `v` along the axis was at `z = v s`. -/
noncomputable def cherenkovArrival (c n v z ρ s : ℝ) : ℝ :=
  s + n * √((z - v * s) ^ 2 + ρ ^ 2) / c

/-- Frank–Tamm algebraic spectral factor `(q² μ ω / 4π)(1 − c² / (v² n²))`. In SI units `μ` is the
absolute permeability (`μ₀` in the nonmagnetic setting). The physical spectrum uses this factor only
above threshold and is zero otherwise; only algebraic properties of this raw factor are proved here. -/
noncomputable def frankTamm (q μ ω v c n : ℝ) : ℝ :=
  q ^ 2 * μ * ω / (4 * π) * (1 - c ^ 2 / (v ^ 2 * n ^ 2))

/-- Derivative of the arrival time: `T'(s) = 1 − n v cos θ / c` with `cos θ = (z − v s)/R(s)`. -/
theorem cherenkovArrival_hasDerivAt {c n v z ρ : ℝ} (s : ℝ) (hρ : ρ ≠ 0) :
    HasDerivAt (cherenkovArrival c n v z ρ)
      (1 - n * v * ((z - v * s) / √((z - v * s) ^ 2 + ρ ^ 2)) / c) s := by
  sorry

/-- Below or at threshold (`n v ≤ c`) the arrival time at an off-axis point is strictly increasing in
the emission time: wavelets have no common envelope. -/
theorem cherenkovArrival_strictMono {c n v z ρ : ℝ} (hc : 0 < c) (hn : 0 < n) (hv : 0 < v)
    (hρ : ρ ≠ 0) (hsub : n * v ≤ c) : StrictMono (cherenkovArrival c n v z ρ) := by
  sorry

/-- Cherenkov cone angle: at a stationary emission time, `cos θ = c / (n v)`. -/
theorem cherenkov_cone_angle {c n v z ρ s : ℝ} (hc : 0 < c) (hn : 0 < n) (hv : 0 < v)
    (hρ : ρ ≠ 0) (hstat : HasDerivAt (cherenkovArrival c n v z ρ) 0 s) :
    (z - v * s) / √((z - v * s) ^ 2 + ρ ^ 2) = c / (n * v) := by
  sorry

/-- Cherenkov threshold: off the axis, a stationary emission time (common wavelet envelope) exists iff
`n v > c`. -/
theorem cherenkov_threshold {c n v z ρ : ℝ} (hc : 0 < c) (hn : 0 < n) (hv : 0 < v)
    (hρ : ρ ≠ 0) :
    (∃ s, HasDerivAt (cherenkovArrival c n v z ρ) 0 s) ↔ c < n * v := by
  sorry

/-- First arrival (Huygens envelope): above threshold the least arrival time at an off-axis point is
`z / v + |ρ| √(n²v²/c² − 1) / v`. -/
theorem cherenkov_firstArrival {c n v z ρ : ℝ} (hc : 0 < c) (hn : 0 < n) (hv : 0 < v)
    (hρ : ρ ≠ 0) (hsup : c < n * v) :
    IsLeast (Set.range (cherenkovArrival c n v z ρ))
      (z / v + |ρ| * √((n * v / c) ^ 2 - 1) / v) := by
  sorry

/-- For a point on the wavefront `v t − z = |ρ| √(n²v²/c² − 1)`, the acute trailing-cone half-angle
`α := arcsin (|ρ| / √((v t − z)² + ρ²))`, measured from the backward track axis, satisfies
`sin α = c / (n v)`. -/
theorem cherenkov_cone_halfAngle {c n v z ρ t : ℝ} (hc : 0 < c) (hn : 0 < n) (hv : 0 < v)
    (hρ : ρ ≠ 0) (hsup : c < n * v)
    (hfront : v * t - z = |ρ| * √((n * v / c) ^ 2 - 1)) :
    Real.sin (Real.arcsin (|ρ| / √((v * t - z) ^ 2 + ρ ^ 2))) = c / (n * v) := by
  sorry

/-- The Frank–Tamm expression is positive iff `n v > c` (for `q ≠ 0` and positive `μ, ω, v, n, c`). -/
theorem frankTamm_pos_iff {q μ ω v c n : ℝ} (hq : q ≠ 0) (hμ : 0 < μ) (hω : 0 < ω) (hv : 0 < v)
    (hc : 0 < c) (hn : 0 < n) : 0 < frankTamm q μ ω v c n ↔ c < n * v := by
  sorry

/-- Above threshold the Frank–Tamm expression is `(q² μ ω / 4π) sin² θ` with `cos θ = c / (n v)`. -/
theorem frankTamm_eq_sin_sq {q μ ω v c n : ℝ} (hv : 0 < v) (hc : 0 < c) (hn : 0 < n)
    (hsup : c < n * v) :
    frankTamm q μ ω v c n = q ^ 2 * μ * ω / (4 * π) * Real.sin (Real.arccos (c / (n * v))) ^ 2 := by
  sorry

/-- Above threshold, photon number per unit length and angular frequency for `q = e`, `μ = μ₀` with
`μ₀ ε₀ c² = 1`: `(dW/dx dω)/(ħ ω) = (α_fs / c)(1 − c²/(v² n²))`,
`α_fs = e² / (4π ε₀ ħ c)`. -/
theorem frankTamm_photonNumber {e μ₀ ε₀ ħ ω v c n : ℝ} (hε : 0 < ε₀) (hħ : 0 < ħ) (hω : 0 < ω)
    (hc : 0 < c) (hv : 0 < v) (hn : 0 < n) (hsup : c < n * v)
    (hvac : μ₀ * ε₀ * c ^ 2 = 1) :
    frankTamm e μ₀ ω v c n / (ħ * ω)
      = e ^ 2 / (4 * π * ε₀ * ħ * c) / c * (1 - c ^ 2 / (v ^ 2 * n ^ 2)) := by
  sorry

end Coelestis.Electromagnetism
