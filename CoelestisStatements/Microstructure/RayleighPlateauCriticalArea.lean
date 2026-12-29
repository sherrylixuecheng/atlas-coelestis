import CoelestisStatements.Microstructure.RayleighPlateauArea

/-!
# MK-54 · Critical fixed-volume cosine perturbations of a cylinder

At the critical wave number `kR=1`, the quadratic area change vanishes for
the native one-period axisymmetric cosine family. An exact upper bound gives
strict area decrease for every nonzero amplitude of magnitude less than one.
Applying the second-order square-root polynomial to the actual radius and
slope gives a uniform sixth-order remainder and an exact normalized quartic
coefficient. The volume is fixed by the native normalization. The result
concerns the area of this family of surfaces of revolution.
-/

namespace Coelestis.Microstructure

open Filter
open scoped Topology

/-- A uniform upper bound for the actual normalized lateral area at the critical wave number. -/
theorem rayleigh_plateau_critical_area_upper (R k ε : ℝ)
    (hR : 0 < R) (hk : 0 < k) (hCritical : k * R = 1) (hε : |ε| ≤ 1) :
    lateralArea R k ε / lateralArea R k 0 ≤
      (1 + ε ^ 2 / (4 * (1 + ε ^ 2 / 2))) / Real.sqrt (1 + ε ^ 2 / 2) := by
  sorry

/-- Exact fixed volume and strict area decrease for a nonzero critical cosine perturbation. -/
theorem rayleigh_plateau_critical_area_decreases (R k ε : ℝ)
    (hR : 0 < R) (hk : 0 < k) (hCritical : k * R = 1) (hε : |ε| < 1) (hNonzero : ε ≠ 0) :
    enclosedVolume R k ε = enclosedVolume R k 0 ∧ lateralArea R k ε < lateralArea R k 0 := by
  sorry

/-- The second-order square-root polynomial yields a one-sided sixth-order error bound
for the actual normalized area, uniformly over amplitudes of magnitude at most one. -/
theorem rayleigh_plateau_critical_area_expansion (R k ε : ℝ)
    (hR : 0 < R) (hk : 0 < k) (hCritical : k * R = 1) (hε : |ε| ≤ 1) :
    let q := 1 + ε ^ 2 / 2
    let β := ε ^ 2 / q
    let approximation := (1 + β / 4 - 3 * β ^ 2 / 64) / Real.sqrt q
    0 ≤ lateralArea R k ε / lateralArea R k 0 - approximation ∧
      lateralArea R k ε / lateralArea R k 0 - approximation ≤ ε ^ 6 / 4 := by
  sorry

/-- At the critical wave number the leading normalized area change is
`-(9/64) ε⁴` for the native fixed-volume cosine perturbation. -/
theorem rayleigh_plateau_critical_area_quartic_limit (R k : ℝ)
    (hR : 0 < R) (hk : 0 < k) (hCritical : k * R = 1) :
    Tendsto (fun ε : ℝ =>
      (lateralArea R k ε / lateralArea R k 0 - 1) / ε ^ 4) (𝓝[≠] 0) (𝓝 (-(9 / 64))) := by
  sorry

end Coelestis.Microstructure
