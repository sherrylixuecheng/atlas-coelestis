import CoelestisStatements.CondensedMatter.HaldaneValleyIndex
import CoelestisStatements.CondensedMatter.HaldaneBlochGaugeCharts

/-!
# CD-14 · Global occupied-band chart in the Haldane exterior region

When the squared onsite mass exceeds the squared critical mass, the two
valleys have the same mass sign. An explicit occupied eigenvector then
avoids its chart singularity everywhere on the Brillouin torus. The
section is smooth and periodic in both angles and trivializes the
occupied line in this parameter region. The nonzero winding in the
opposite-mass region is a separate calculation.
-/

set_option autoImplicit false
open Complex Matrix
open scoped Matrix

namespace Coelestis.CondensedMatter

noncomputable def haldaneAngleX (k : ℝ × ℝ) : ℝ :=
  1 + Real.cos k.1 + Real.cos k.2

noncomputable def haldaneAngleY (k : ℝ × ℝ) : ℝ :=
  Real.sin k.1 + Real.sin k.2

noncomputable def haldaneAngleZ (m c : ℝ) (k : ℝ × ℝ) : ℝ :=
  haldaneMass m c (Real.cos k.1) (Real.sin k.1) (Real.cos k.2) (Real.sin k.2)

noncomputable def haldaneAngleRadius (m c : ℝ) (k : ℝ × ℝ) : ℝ :=
  Real.sqrt (haldaneAngleX k ^ 2 + haldaneAngleY k ^ 2 + haldaneAngleZ m c k ^ 2)

/-- Pick the occupied chart using the sign of the onsite mass. -/
noncomputable def haldaneExteriorGauge (m c : ℝ) (k : ℝ × ℝ) : Fin 2 → ℂ :=
  let x := haldaneAngleX k
  let y := haldaneAngleY k
  let z := haldaneAngleZ m c k
  let r := haldaneAngleRadius m c k
  if 0 < m then haldaneSouthChart (-x) (-y) (-z) r
  else haldaneNorthChart (-x) (-y) (-z) r

theorem haldane_exterior_valley_sign (m c : ℝ) (k : ℝ × ℝ)
    (hg : 27 * c ^ 2 < m ^ 2) (hx : haldaneAngleX k = 0) (hy : haldaneAngleY k = 0) :
    0 < m * haldaneAngleZ m c k := by
  sorry

theorem haldane_exterior_global_gauge (m c : ℝ) (hg : 27 * c ^ 2 < m ^ 2) :
    (∀ k, haldaneExteriorGauge m c k ≠ 0 ∧
      haldanePauliMatrix (haldaneAngleX k) (haldaneAngleY k) (haldaneAngleZ m c k) *ᵥ
        haldaneExteriorGauge m c k =
          (-(haldaneAngleRadius m c k : ℂ)) • haldaneExteriorGauge m c k) ∧
    (∀ i, ContDiff ℝ 2 (fun k => haldaneExteriorGauge m c k i)) ∧
    (∀ k, haldaneExteriorGauge m c (k.1 + 2 * Real.pi, k.2) = haldaneExteriorGauge m c k) ∧
    (∀ k, haldaneExteriorGauge m c (k.1, k.2 + 2 * Real.pi) = haldaneExteriorGauge m c k) := by
  sorry

end Coelestis.CondensedMatter
