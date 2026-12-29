import Mathlib

/-!
# FL-20 · Longitudinal and transverse geometry for two horizontal coordinates

At a nonzero horizontal wavevector, the three-dimensional divergence constraint
leaves two velocity polarizations. The unit longitudinal polarization couples
to buoyancy, and the purely horizontal transverse polarization is perpendicular
to it. Every compatible complex Fourier velocity coefficient decomposes in
these two real polarizations. This decomposition specifies the kinetic amplitude
and the transverse component directly from physical initial velocity.
-/

set_option autoImplicit false

namespace Coelestis.ContinuumMechanics

/-- Longitudinal unit polarization, with horizontal wavevector `(x,y)` and
signed vertical wavenumber `z`. -/
noncomputable def rayleighLongitudinalPolarization (x y z : ℝ) : ℝ × ℝ × ℝ :=
  let k := Real.sqrt (x ^ 2 + y ^ 2)
  let d := Real.sqrt (k ^ 2 + z ^ 2)
  (-(z * x) / (k * d), -(z * y) / (k * d), k / d)

/-- Transverse unit polarization in the horizontal plane. -/
noncomputable def rayleighTransversePolarization (x y : ℝ) : ℝ × ℝ × ℝ :=
  let k := Real.sqrt (x ^ 2 + y ^ 2)
  (-y / k, x / k, 0)

/-- The two polarizations are solenoidal and orthonormal. The component of
vertical buoyancy perpendicular to the wavevector is purely longitudinal. -/
theorem rayleigh_benard_solenoidal_polarizations (x y z : ℝ) (hξ : 0 < x ^ 2 + y ^ 2) :
    let k := Real.sqrt (x ^ 2 + y ^ 2)
    let q := k ^ 2 + z ^ 2
    let s := k / Real.sqrt q
    let l := rayleighLongitudinalPolarization x y z
    let r := rayleighTransversePolarization x y
    x * l.1 + y * l.2.1 + z * l.2.2 = 0 ∧
    x * r.1 + y * r.2.1 + z * r.2.2 = 0 ∧
    l.1 ^ 2 + l.2.1 ^ 2 + l.2.2 ^ 2 = 1 ∧
    r.1 ^ 2 + r.2.1 ^ 2 + r.2.2 ^ 2 = 1 ∧
    l.1 * r.1 + l.2.1 * r.2.1 + l.2.2 * r.2.2 = 0 ∧
    s * l.1 = -(z * x / q) ∧ s * l.2.1 = -(z * y / q) ∧
    s * l.2.2 = 1 - z ^ 2 / q := by
  let k := Real.sqrt (x ^ 2 + y ^ 2)
  let q := k ^ 2 + z ^ 2
  let d := Real.sqrt q
  have hk : 0 < k := Real.sqrt_pos.mpr hξ
  have hq : 0 < q := add_pos_of_pos_of_nonneg (sq_pos_of_pos hk) (sq_nonneg _)
  have hd : 0 < d := Real.sqrt_pos.mpr hq
  have hkSq : k ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt hξ.le
  have hdSq : d ^ 2 = k ^ 2 + z ^ 2 := Real.sq_sqrt hq.le
  have hdQ : d ^ 2 = q := hdSq
  change x * (-(z * x) / (k * d)) + y * (-(z * y) / (k * d)) + z * (k / d) = 0 ∧
    x * (-y / k) + y * (x / k) + z * 0 = 0 ∧
    (-(z * x) / (k * d)) ^ 2 + (-(z * y) / (k * d)) ^ 2 + (k / d) ^ 2 = 1 ∧
    (-y / k) ^ 2 + (x / k) ^ 2 + (0 : ℝ) ^ 2 = 1 ∧
    (-(z * x) / (k * d)) * (-y / k) + (-(z * y) / (k * d)) * (x / k) + (k / d) * 0 = 0 ∧
    (k / d) * (-(z * x) / (k * d)) = -(z * x / q) ∧
    (k / d) * (-(z * y) / (k * d)) = -(z * y / q) ∧
    (k / d) * (k / d) = 1 - z ^ 2 / q
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · field_simp [hk.ne', hd.ne']
    linear_combination z * hkSq
  · field_simp [hk.ne'] <;> ring
  · field_simp [hk.ne', hd.ne']
    linear_combination -(z ^ 2) * hkSq - k ^ 2 * hdSq
  · field_simp [hk.ne']
    linear_combination -hkSq
  · field_simp [hk.ne', hd.ne'] <;> ring
  · rw [← hdQ]
    field_simp [hk.ne', hd.ne'] <;> ring
  · rw [← hdQ]
    field_simp [hk.ne', hd.ne'] <;> ring
  · rw [← hdQ]
    field_simp [hd.ne']
    linear_combination -hdSq

/-- Horizontal divergence and vertical velocity constrain a complex Fourier
coefficient to the two physical polarizations. -/
theorem rayleigh_benard_solenoidal_coefficient_decomposition (x y z : ℝ)
    (hξ : 0 < x ^ 2 + y ^ 2) (u v w : ℂ)
    (hDiv : (x : ℂ) * u + (y : ℂ) * v + (z : ℂ) * w = 0) :
    let l := rayleighLongitudinalPolarization x y z
    let r := rayleighTransversePolarization x y
    let A := (l.1 : ℂ) * u + (l.2.1 : ℂ) * v + (l.2.2 : ℂ) * w
    let B := (r.1 : ℂ) * u + (r.2.1 : ℂ) * v
    u = (l.1 : ℂ) * A + (r.1 : ℂ) * B ∧
    v = (l.2.1 : ℂ) * A + (r.2.1 : ℂ) * B ∧
    w = (l.2.2 : ℂ) * A := by
  let k := Real.sqrt (x ^ 2 + y ^ 2)
  let q := k ^ 2 + z ^ 2
  let d := Real.sqrt q
  have hk : 0 < k := Real.sqrt_pos.mpr hξ
  have hq : 0 < q := add_pos_of_pos_of_nonneg (sq_pos_of_pos hk) (sq_nonneg _)
  have hd : 0 < d := Real.sqrt_pos.mpr hq
  have hkSq : (k : ℂ) ^ 2 = (x : ℂ) ^ 2 + (y : ℂ) ^ 2 := by
    exact_mod_cast (Real.sq_sqrt hξ.le : k ^ 2 = x ^ 2 + y ^ 2)
  have hdSq : (d : ℂ) ^ 2 = (k : ℂ) ^ 2 + (z : ℂ) ^ 2 := by
    exact_mod_cast (Real.sq_sqrt hq.le : d ^ 2 = k ^ 2 + z ^ 2)
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  have hdC : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
  let X : ℂ := x
  let Y : ℂ := y
  let Z : ℂ := z
  let K : ℂ := k
  let D : ℂ := d
  change K ≠ 0 at hkC
  change D ≠ 0 at hdC
  change K ^ 2 = X ^ 2 + Y ^ 2 at hkSq
  change D ^ 2 = K ^ 2 + Z ^ 2 at hdSq
  change X * u + Y * v + Z * w = 0 at hDiv
  let A := -(Z * X) / (K * D) * u + -(Z * Y) / (K * D) * v + K / D * w
  let B := -Y / K * u + X / K * v
  have hA : A = D / K * w := by
    dsimp only [A]
    field_simp [hkC, hdC]
    linear_combination -Z * hDiv - w * hdSq
  have hu : u = (-(Z * X) / (K * D)) * A + (-Y / K) * B := by
    rw [hA, show -(Z * X) / (K * D) * (D / K * w) = -(Z * X) * w / K ^ 2 by
      field_simp [hkC, hdC] <;> ring]
    dsimp only [B]
    field_simp [hkC]
    linear_combination X * hDiv + u * hkSq
  have hv : v = (-(Z * Y) / (K * D)) * A + (X / K) * B := by
    rw [hA, show -(Z * Y) / (K * D) * (D / K * w) = -(Z * Y) * w / K ^ 2 by
      field_simp [hkC, hdC] <;> ring]
    dsimp only [B]
    field_simp [hkC]
    linear_combination Y * hDiv + v * hkSq
  have hw : w = K / D * A := by
    rw [hA]
    field_simp [hkC, hdC] <;> ring
  dsimp only [rayleighLongitudinalPolarization, rayleighTransversePolarization]
  push_cast
  exact ⟨hu, hv, hw⟩

end Coelestis.ContinuumMechanics
