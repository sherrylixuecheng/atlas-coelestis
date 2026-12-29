import CoelestisStatements.Electromagnetism.LienardWiechertFields
import CoelestisStatements.Electromagnetism.LienardPower
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Liénard power from the retarded radiation flux (EL-79)

In vacuum SI units, sample the fields of a uniformly subluminal point charge at radius
`R` and reception time `s + R/c` for fixed source time `s` and unit direction `n`.
The limit of `R² S·n` gives the received power per solid angle. The derivative of
arrival time with respect to emission time at the fixed detector is
`κ = 1 − n·v/c`, giving the emitted angular power by multiplication by `κ`.
The exact sphere integral of the resulting radiation term equals `lienardPower`
for arbitrary directions of velocity and acceleration, including zero velocity.
-/

set_option autoImplicit false

open Filter MeasureTheory Metric
open scoped InnerProductSpace NNReal Topology

namespace Coelestis.Electromagnetism

/-- The light-cone arrival-time factor at an observation direction. -/
noncomputable def lienardAngularKappa (c : ℝ) (n v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  1 - ⟪n, v⟫_ℝ / c

/-- The coefficient of the inverse-distance electric acceleration field. -/
noncomputable def lienardRadiationAmplitude (q ε₀ c : ℝ)
    (n v a : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (q / (4 * Real.pi * ε₀ * c ^ 2 * lienardAngularKappa c n v ^ 3)) •
    lwCross n (lwCross (n - c⁻¹ • v) a)

/-- Angular radiation power per unit reception time at the detector. -/
noncomputable def lienardObservedAngularFlux (q ε₀ c : ℝ)
    (n v a : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ε₀ * c * ‖lienardRadiationAmplitude q ε₀ c n v a‖ ^ 2

/-- Angular radiation power per unit emission time, with a fifth power of the
light-cone factor in the denominator. -/
noncomputable def lienardEmittedAngularFlux (q ε₀ c : ℝ)
    (n v a : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (q ^ 2 / (16 * Real.pi ^ 2 * ε₀ * c ^ 3)) *
    (‖lwCross n (lwCross (n - c⁻¹ • v) a)‖ ^ 2 / lienardAngularKappa c n v ^ 5)

/-- The received far-field flux, the fixed-detector arrival-time Jacobian,
and the resulting conversion to emitted angular power. -/
theorem lienard_radial_flux_and_arrival (z : ℝ → EuclideanSpace ℝ (Fin 3))
    (n : EuclideanSpace ℝ (Fin 3)) (hn : ‖n‖ = 1) (s q : ℝ)
    {c ε₀ : ℝ} {k : ℝ≥0} (hc : 0 < c) (hε₀ : 0 < ε₀)
    (hk : (k : ℝ) < c) (hz : LipschitzWith k z) (hd : Differentiable ℝ z)
    (hd2 : DifferentiableAt ℝ (deriv z) s) :
    let v := deriv z s
    let a := deriv (deriv z) s
    let xR := fun R : ℝ => z s + R • n
    let tR := fun R : ℝ => s + R / c
    Tendsto (fun R : ℝ => R ^ 2 *
      ⟪poyntingVector ε₀ c (lwElectricField z (xR R) c ε₀ q (tR R))
          (lwMagneticField z (xR R) c ε₀ q (tR R)), n⟫_ℝ)
      atTop (𝓝 (lienardObservedAngularFlux q ε₀ c n v a)) ∧
      (∀ R > 0, lwRetardedTime z (xR R) c (tR R) = s ∧
        HasDerivAt (lwArrivalTime z (xR R) c) (lienardAngularKappa c n v) s) ∧
      lienardAngularKappa c n v * lienardObservedAngularFlux q ε₀ c n v a =
        lienardEmittedAngularFlux q ε₀ c n v a := by
  sorry

/-- Exact solid-angle integration of the emitted angular flux gives Liénard's
radiated power for every subluminal velocity and every acceleration. -/
theorem lienard_emission_solid_angle (q : ℝ) {ε₀ c : ℝ}
    (hε₀ : 0 < ε₀) (hc : 0 < c) (v a : EuclideanSpace ℝ (Fin 3)) (hv : ‖v‖ < c) :
    (∫ n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, lienardEmittedAngularFlux q ε₀ c n.val v a
      ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) = lienardPower q ε₀ c v a := by
  sorry

/-- At one emission event, the emitted angular power is the arrival-rate-weighted
limit of the actual retarded Poynting flux, and its sphere integral is the
Liénard power of that event's velocity and acceleration. -/
theorem lienard_power_from_retarded_flux (z : ℝ → EuclideanSpace ℝ (Fin 3)) (s q : ℝ)
    {c ε₀ : ℝ} {k : ℝ≥0} (hc : 0 < c) (hε₀ : 0 < ε₀)
    (hk : (k : ℝ) < c) (hz : LipschitzWith k z) (hd : Differentiable ℝ z)
    (hd2 : DifferentiableAt ℝ (deriv z) s) :
    let v := deriv z s
    let a := deriv (deriv z) s
    (∀ n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      let xR := fun R : ℝ => z s + R • n.val
      let tR := fun R : ℝ => s + R / c
      (Tendsto (fun R : ℝ => lienardAngularKappa c n.val v *
          (R ^ 2 * ⟪poyntingVector ε₀ c
            (lwElectricField z (xR R) c ε₀ q (tR R))
            (lwMagneticField z (xR R) c ε₀ q (tR R)), n.val⟫_ℝ))
        atTop (𝓝 (lienardEmittedAngularFlux q ε₀ c n.val v a))) ∧
        ∀ R > 0, lwRetardedTime z (xR R) c (tR R) = s ∧
          HasDerivAt (lwArrivalTime z (xR R) c) (lienardAngularKappa c n.val v) s) ∧
      (∫ n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, lienardEmittedAngularFlux q ε₀ c n.val v a
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) =
          lienardPower q ε₀ c v a := by
  sorry

end Coelestis.Electromagnetism
