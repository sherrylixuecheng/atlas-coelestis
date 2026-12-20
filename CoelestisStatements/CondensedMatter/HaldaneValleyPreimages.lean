import CoelestisStatements.CondensedMatter.HaldaneExteriorGauge

/-!
# CD-14 · Pole preimages in the Haldane phase-angle square

Use the phase angles in `[-π,π] × [-π,π]`, with the orientation in which
the first angle precedes the second. The two zeros of the in-plane Bloch
coefficients are strictly in the interior. Their angular Jacobians and
masses have explicit values. In the interior mass regime, the normalized
Bloch texture takes each polar value at exactly one of these two valleys.

The poles here refer to the texture `d / |d|` for the Pauli coefficients
`d`. The relationship between the signed pole count and the occupied-band
Berry integral requires a degree or winding argument.
Proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.CondensedMatter

/-- Exact phase-angle zeros of the two in-plane coefficients. -/
theorem haldane_angle_planar_zero_iff (k : ℝ × ℝ)
    (hk₁ : k.1 ∈ Set.Icc (-Real.pi) Real.pi) (hk₂ : k.2 ∈ Set.Icc (-Real.pi) Real.pi) :
    (haldaneAngleX k = 0 ∧ haldaneAngleY k = 0) ↔
      k = (2 * Real.pi / 3, -(2 * Real.pi / 3)) ∨
        k = (-(2 * Real.pi / 3), 2 * Real.pi / 3) := by
  sorry

/-- The determinant of the in-plane Jacobian in the ordered coordinates
`(k₁,k₂)` at the two valleys is, respectively, `±√3/2`. -/
theorem haldane_valley_angle_jacobian (ε : ℝ) (hε : ε = 1 ∨ ε = -1) :
    let k₁ := ε * (2 * Real.pi / 3)
    let k₂ := -k₁
    deriv (fun t => haldaneAngleX (t, k₂)) k₁ *
        deriv (fun t => haldaneAngleY (k₁, t)) k₂ -
      deriv (fun t => haldaneAngleX (k₁, t)) k₂ *
        deriv (fun t => haldaneAngleY (t, k₂)) k₁ = ε * (Real.sqrt 3 / 2) := by
  sorry

/-- In the opposite-mass regime, the normalized texture's north pole
occurs at the positively oriented valley for positive `c` and at the
negatively oriented valley for negative `c`. Its south pole occurs at
the other valley. -/
theorem haldane_interior_pole_preimages (m c : ℝ) (hInterior : m ^ 2 < 27 * c ^ 2)
    (k : ℝ × ℝ) (hk₁ : k.1 ∈ Set.Icc (-Real.pi) Real.pi)
    (hk₂ : k.2 ∈ Set.Icc (-Real.pi) Real.pi) :
    let t := if 0 < c then 2 * Real.pi / 3 else -(2 * Real.pi / 3)
    let radius := haldaneAngleRadius m c k
    ((haldaneAngleX k / radius = 0 ∧ haldaneAngleY k / radius = 0 ∧
      haldaneAngleZ m c k / radius = 1) ↔ k = (t, -t)) ∧
    ((haldaneAngleX k / radius = 0 ∧ haldaneAngleY k / radius = 0 ∧
      haldaneAngleZ m c k / radius = -1) ↔ k = (-t, t)) := by
  sorry

end Coelestis.CondensedMatter
