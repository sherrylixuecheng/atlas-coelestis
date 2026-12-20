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
  have hRp : 0 < R := hδ.trans_lt hR
  have hInner : 0 < R - δ := sub_pos.mpr hR
  have hRad : R - δ ≤ ρ := by linarith [(abs_le.mp hρ).1]
  have hρp : 0 < ρ := hInner.trans_le hRad
  rw [show m / R - m / ρ = m * (ρ - R) / (R * ρ) by
    field_simp [hRp.ne', hρp.ne'] <;> ring]
  rw [abs_div, abs_mul, abs_of_nonneg hm, abs_of_pos (mul_pos hRp hρp)]
  gcongr
/-- A distance shift with sufficient speed makes a spherical upper barrier. -/
theorem allenCahn_sphere_upper_residual (ε s m R δ ρ speed : ℝ)
    (hε : 0 < ε) (hm : 0 ≤ m) (hδ : 0 ≤ δ)
    (hR : δ < R) (hρ : |ρ - R| ≤ δ) (hspeed : m * δ / (R * (R - δ)) ≤ speed) :
    0 ≤ deriv (allenCahnWave ε) s * (m / R + speed) -
      (deriv (deriv (allenCahnWave ε)) s * 1 + deriv (allenCahnWave ε) s * (m / ρ)) +
      (allenCahnWave ε s ^ 3 - allenCahnWave ε s) / ε ^ 2 := by
  rw [allenCahn_distance_residual hε, sub_self, mul_zero, add_zero]
  have h := allenCahn_sphere_distance_error m R δ ρ hm hδ hR hρ
  exact mul_nonneg (allenCahnWave_deriv_pos hε s).le (by linarith [(abs_le.mp h).1])

/-- The opposite shift gives a lower barrier on the same tube. -/
theorem allenCahn_sphere_lower_residual (ε s m R δ ρ speed : ℝ)
    (hε : 0 < ε) (hm : 0 ≤ m) (hδ : 0 ≤ δ)
    (hR : δ < R) (hρ : |ρ - R| ≤ δ) (hspeed : m * δ / (R * (R - δ)) ≤ speed) :
    deriv (allenCahnWave ε) s * (m / R - speed) -
      (deriv (deriv (allenCahnWave ε)) s * 1 + deriv (allenCahnWave ε) s * (m / ρ)) +
      (allenCahnWave ε s ^ 3 - allenCahnWave ε s) / ε ^ 2 ≤ 0 := by
  rw [allenCahn_distance_residual hε, sub_self, mul_zero, add_zero]
  have h := allenCahn_sphere_distance_error m R δ ρ hm hδ hR hρ
  exact mul_nonpos_of_nonneg_of_nonpos (allenCahnWave_deriv_pos hε s).le
    (by linarith [(abs_le.mp h).2])

end Coelestis.Microstructure
