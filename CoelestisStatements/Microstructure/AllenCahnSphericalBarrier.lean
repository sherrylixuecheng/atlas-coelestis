import CoelestisStatements.Microstructure.AllenCahnDistanceResidual

/-!
# MK-14 · Signed-distance barriers near a shrinking sphere

At radius ρ near a spherical interface with radius R, take the outward
signed distance ρ − R and the mean-curvature speed R' = −m/R.
Its heat residual is m(ρ − R)/(Rρ). A tube of width δ < R bounds it
in absolute value by mδ/(R(R − δ)). Adding a time-only offset to the
distance whose slope dominates this bound gives opposite Allen–Cahn
residual signs for the shifted profiles. These are local tube barriers;
extension outside the tube and comparison on a curved moving domain
remain to be established.
-/

set_option autoImplicit false

namespace Coelestis.Microstructure

/-- Bound the signed-distance heat residual on a spherical tube. -/
theorem allenCahn_sphere_distance_error (m R δ ρ : ℝ)
    (hm : 0 ≤ m) (hδ : 0 ≤ δ) (hR : δ < R) (hρ : |ρ - R| ≤ δ) :
    |m / R - m / ρ| ≤ m * δ / (R * (R - δ)) := by
  sorry

/-- A distance shift with sufficient speed makes a spherical upper barrier. -/
theorem allenCahn_sphere_upper_residual (ε s m R δ ρ speed : ℝ)
    (hε : 0 < ε) (hm : 0 ≤ m) (hδ : 0 ≤ δ)
    (hR : δ < R) (hρ : |ρ - R| ≤ δ) (hspeed : m * δ / (R * (R - δ)) ≤ speed) :
    0 ≤ deriv (allenCahnWave ε) s * (m / R + speed) -
      (deriv (deriv (allenCahnWave ε)) s * 1 + deriv (allenCahnWave ε) s * (m / ρ)) +
      (allenCahnWave ε s ^ 3 - allenCahnWave ε s) / ε ^ 2 := by
  sorry

/-- The opposite shift gives a lower barrier on the same tube. -/
theorem allenCahn_sphere_lower_residual (ε s m R δ ρ speed : ℝ)
    (hε : 0 < ε) (hm : 0 ≤ m) (hδ : 0 ≤ δ)
    (hR : δ < R) (hρ : |ρ - R| ≤ δ) (hspeed : m * δ / (R * (R - δ)) ≤ speed) :
    deriv (allenCahnWave ε) s * (m / R - speed) -
      (deriv (deriv (allenCahnWave ε)) s * 1 + deriv (allenCahnWave ε) s * (m / ρ)) +
      (allenCahnWave ε s ^ 3 - allenCahnWave ε s) / ε ^ 2 ≤ 0 := by
  sorry

end Coelestis.Microstructure
