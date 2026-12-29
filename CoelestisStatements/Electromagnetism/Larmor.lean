import Mathlib.LinearAlgebra.CrossProduct
import CoelestisStatements.Electromagnetism.LienardWiechert
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# EL-13 · Larmor formula for the power radiated by a slowly moving accelerated charge (statement)

**Theory.** A point charge `q` that moves slowly (`v ≪ c`) with acceleration `a` radiates. Far from
the charge (the radiation zone, distance `r`, unit direction `n̂` from the charge to the observer)
its electric field is the transverse radiation field

  `E_rad = q / (4π ε₀ c² r) · n̂ × (n̂ × a)`,

and the magnetic field is `B_rad = (1/c) n̂ × E_rad`. The Poynting vector `S = (1/μ₀) E × B`, with
`1/μ₀ = ε₀ c²`, then points radially outward with magnitude `ε₀ c |E_rad|²`, so the energy flux
through a sphere of radius `r` is

  `S · n̂ = q² |a|² / (16 π² ε₀ c³ r²) · sin² θ`,  `θ` = angle between `n̂` and `a`

(no radiation along the acceleration, maximal radiation perpendicular to it). Integrating over the
sphere, `dA = r² dΩ`, with `∫ sin² θ dΩ = 8π/3` gives Larmor's total radiated power

  `P = q² |a|² / (6 π ε₀ c³)`,

independent of `r`, as energy conservation requires.

**Setting.** SI units with parameters `q` (charge), `ε₀ > 0` (vacuum permittivity), `c > 0` (speed of
light), `r > 0` (distance). Vectors live in `EuclideanSpace ℝ (Fin 3)`; the cross product is Mathlib's
`crossProduct` (`⨯₃`) on the underlying coordinate vectors. Directions are points `n` of the unit
sphere `‖n‖ = 1`. The solid-angle measure `dΩ` is Mathlib's surface measure on the unit sphere,
`(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere`, of total mass `4π`; the angle `θ` is
`InnerProductGeometry.angle n a`. The radiation field `E_rad` is **taken as input** (it is a
definition here, `larmorField`), as in the textbook step from the Liénard–Wiechert field to Larmor's
formula; everything after it is derived. The flux formula with `sin² θ` needs `a ≠ 0` (otherwise the
angle is meaningless); the total power holds for every `a`.

**Derivation of `E_rad` (appended section).** At an event whose retarded velocity is zero, the
field `E = −∇Φ − ∂ₜA` of the Liénard–Wiechert potentials of EL-14 is the Coulomb field plus exactly
`larmorField` evaluated at the retarded distance, direction and acceleration
(`lw_electricField_eq_coulomb_add_radiation`).

**Not covered here.** Derivation of `E_rad` and `B_rad` from Maxwell's equations, `B_rad` from the
Liénard–Wiechert potentials, the field at nonzero retarded velocity, the `1/r²` terms in the flux,
retardation (`a` is evaluated at the retarded time, which here is just a parameter), relativistic
corrections (Liénard's generalization, EL-14), time averaging for periodic motion, radiation
reaction (Abraham–Lorentz), and the quantum (spontaneous emission) analogue.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/Electromagnetism/Larmor.lean` under the same names, and
`lake comparator` checks that they prove exactly these statements. Catalogue id EL-13 (propositions
EL-13.1 – EL-13.6).
-/

namespace Coelestis.Electromagnetism

open Real MeasureTheory Matrix
open scoped InnerProductSpace

/-- The nonrelativistic radiation electric field of a point charge `q` with acceleration `a`, seen at
distance `r` in direction `n`: `E_rad = q / (4π ε₀ c² r) · n × (n × a)`. -/
noncomputable def larmorField (q ε₀ c r : ℝ) (n a : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  (q / (4 * π * ε₀ * c ^ 2 * r)) • WithLp.toLp 2 (n.ofLp ⨯₃ (n.ofLp ⨯₃ a.ofLp))

/-- The radiation magnetic field `B_rad = (1/c) n × E` accompanying a radiation electric field `E`
travelling in direction `n`. -/
noncomputable def radiationMagneticField (c : ℝ) (n E : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  (1 / c) • WithLp.toLp 2 (n.ofLp ⨯₃ E.ofLp)

/-- The Poynting vector `S = (1/μ₀) E × B`, written with `1/μ₀ = ε₀ c²`. -/
noncomputable def poyntingVector (ε₀ c : ℝ) (E B : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  (ε₀ * c ^ 2) • WithLp.toLp 2 (E.ofLp ⨯₃ B.ofLp)

/-- The radial energy flux `S · n` of the radiation field of the accelerated charge at distance `r`
in direction `n`. -/
noncomputable def larmorFlux (q ε₀ c r : ℝ) (n a : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ⟪poyntingVector ε₀ c (larmorField q ε₀ c r n a)
      (radiationMagneticField c n (larmorField q ε₀ c r n a)), n⟫_ℝ

/-- The total power radiated through the sphere of radius `r` around the charge:
`P = ∮ (S · n) r² dΩ`, with `dΩ` the surface measure of the unit sphere. -/
noncomputable def larmorPower (q ε₀ c r : ℝ) (a : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∫ n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, larmorFlux q ε₀ c r n.val a * r ^ 2
    ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere

/-- EL-13.1 · In the radiation zone the Poynting vector of a transverse field points along the
direction of propagation with magnitude `ε₀ c |E|²`: for a field `E ⊥ n` (with `n` the unit
propagation direction; the identity itself needs only `E ⊥ n`), `S = ε₀ c |E|² n`. -/
theorem poyntingVector_radiation {ε₀ c : ℝ} (hc : c ≠ 0) {n E : EuclideanSpace ℝ (Fin 3)}
    (hperp : ⟪n, E⟫_ℝ = 0) :
    poyntingVector ε₀ c E (radiationMagneticField c n E) = (ε₀ * c * ‖E‖ ^ 2) • n := by
  sorry

/-- EL-13.2 · The radiation field is transverse, `E_rad · n = 0`, and its strength is
`|E_rad| = |q| |a| sin θ / (4π ε₀ c² r)`: `|E_rad|² = (q / (4π ε₀ c² r))² |a|² sin² θ`. -/
theorem larmorField_transverse_and_norm_sq (q ε₀ c r : ℝ) {n a : EuclideanSpace ℝ (Fin 3)}
    (hn : ‖n‖ = 1) (ha : a ≠ 0) :
    ⟪n, larmorField q ε₀ c r n a⟫_ℝ = 0 ∧
      ‖larmorField q ε₀ c r n a‖ ^ 2 =
        (q / (4 * π * ε₀ * c ^ 2 * r)) ^ 2 * ‖a‖ ^ 2 * Real.sin (InnerProductGeometry.angle n a) ^ 2 := by
  sorry

/-- EL-13.3 · Angular distribution of the radiated energy flux:
`S · n = q² |a|² / (16 π² ε₀ c³ r²) · sin² θ`. -/
theorem larmorFlux_eq {q ε₀ c r : ℝ} (hε₀ : 0 < ε₀) (hc : 0 < c) (hr : 0 < r)
    {n a : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1) (ha : a ≠ 0) :
    larmorFlux q ε₀ c r n a =
      q ^ 2 * ‖a‖ ^ 2 / (16 * π ^ 2 * ε₀ * c ^ 3 * r ^ 2) *
        Real.sin (InnerProductGeometry.angle n a) ^ 2 := by
  sorry

/-- EL-13.4 · The solid-angle integral `∫ sin² θ dΩ = 8π/3` over the unit sphere, `θ` measured
from any fixed nonzero axis `a`. -/
theorem integral_sin_sq_angle_sphere {a : EuclideanSpace ℝ (Fin 3)} (ha : a ≠ 0) :
    ∫ n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        Real.sin (InnerProductGeometry.angle n.val a) ^ 2
          ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere = 8 * π / 3 := by
  sorry

/-- EL-13.5 · Larmor formula: the total power radiated through any sphere around a slowly moving
charge `q` with acceleration `a` is `P = q² |a|² / (6π ε₀ c³)`. -/
theorem larmor_power {q ε₀ c r : ℝ} (hε₀ : 0 < ε₀) (hc : 0 < c) (hr : 0 < r)
    (a : EuclideanSpace ℝ (Fin 3)) :
    larmorPower q ε₀ c r a = q ^ 2 * ‖a‖ ^ 2 / (6 * π * ε₀ * c ^ 3) := by
  sorry


-- ==== appended: R-EL13 (Claude Opus 5.5 medium, 2026-12-26) ====

/-! ### The radiation field from the Liénard–Wiechert potentials

Version: trajectory `z` with a global Lipschitz bound `k < c`; observation event `(x, t)` with
retarded time `τ = lwRetardedTime z x c t` (EL-14) and `x ≠ z τ`; `z` differentiable and its
derivative `ż` differentiable at `τ` (twice differentiable at the retarded time only); retarded
velocity `ż(τ) = 0`, the instantaneous-rest form of the slowly-moving setting of Larmor's formula.
The field is `E = −∇Φ − ∂ₜA` with `Φ = lwScalarField`, `A = lwVectorField` (SI units,
`μ₀ = 1/(ε₀ c²)`), the spatial derivatives taken along the coordinate axes. The conclusion splits
`E` into the Coulomb field `q n / (4π ε₀ R²)` and the radiation field
`q/(4π ε₀ c² R) n × (n × a) = larmorField q ε₀ c R n a`, the only part falling off as `1/R`, with
`R = ‖x − z τ‖`, `n = (x − z τ)/R`, `a = z̈(τ)`. Not covered: the field at nonzero retarded
velocity (Liénard's general field with the factor `κ⁻³`), the magnetic field `B = ∇ × A`. -/

section FromLienardWiechert

open scoped NNReal

/-- The electric field `E = −∇Φ − ∂ₜA` of the Liénard–Wiechert potentials (EL-14) at the event
`(x, t)`, component by component, with `∂ᵢ` the derivative along the `i`-th coordinate axis. -/
noncomputable def lwElectricField (z : ℝ → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) (c ε₀ q t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i =>
    -deriv (fun h : ℝ => lwScalarField z (x + h • EuclideanSpace.single i 1) c ε₀ q t) 0 -
      deriv (fun s : ℝ => lwVectorField z x c ε₀ q s i) t

/-- **The radiation field from the Liénard–Wiechert potentials.** For a trajectory with Lipschitz
bound `k < c`, an observer `x ≠ z τ` at the retarded time `τ = t_r(x, t)`, `z` and `ż`
differentiable at `τ`, and zero velocity at `τ`, the field `E = −∇Φ − ∂ₜA` is the Coulomb field
`q n / (4π ε₀ R²)` plus the radiation field `larmorField q ε₀ c R n a = q/(4π ε₀ c² R) n × (n × a)`,
where `R = ‖x − z τ‖` is the retarded distance, `n = (x − z τ)/R` and `a = z̈(τ)`. -/
theorem lw_electricField_eq_coulomb_add_radiation {z : ℝ → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} {c ε₀ t τ : ℝ} {k : ℝ≥0} (q : ℝ) (hc : 0 < c)
    (hε₀ : 0 < ε₀) (hk : (k : ℝ) < c) (hz : LipschitzWith k z)
    (hτ : lwRetardedTime z x c t = τ) (hx : x ≠ z τ) (hd : DifferentiableAt ℝ z τ)
    (hd2 : DifferentiableAt ℝ (deriv z) τ) (hv : deriv z τ = 0) :
    lwElectricField z x c ε₀ q t =
      (q / (4 * π * ε₀ * ‖x - z τ‖ ^ 2)) • (‖x - z τ‖⁻¹ • (x - z τ)) +
        larmorField q ε₀ c ‖x - z τ‖ (‖x - z τ‖⁻¹ • (x - z τ)) (deriv (deriv z) τ) := by
  sorry

end FromLienardWiechert

end Coelestis.Electromagnetism
