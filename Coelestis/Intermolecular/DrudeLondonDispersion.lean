import Mathlib

/-!
# London dispersion from two coupled Drude oscillators (extension of IM-03)

Theory. Each of two identical neutral atoms is modelled as a Drude oscillator: a charge `q` of
mass `m` bound isotropically to its nucleus with stiffness `κ = m ω₀²`, so that its static
polarizability is `α = q² / κ`. At separation `R` the leading dipole–dipole coupling of the two
displacements is bilinear. Along one axis the coupled potential is
`(κ/2) x₁² + (κ/2) x₂² − κ k x₁ x₂`, which separates into the in-phase and out-of-phase normal
coordinates `x₁ ± x₂` with stiffnesses `κ (1 ∓ k)` (`coupled_oscillator_normal_modes`).
The normal-mode frequencies are therefore `ω₀ √(1 ∓ k)`, and the zero-point energy shift relative to
the uncoupled pair is `ΔE(k) = (ħ/2)(ω₀ √(1 + k) + ω₀ √(1 − k) − 2 ω₀)` (`drudeZeroPointShift`).

Version: three-dimensional isotropic oscillators, coupling read in units with `4π ε₀ = 1`
(`α` a polarizability volume). With the separation along `z`, the dipole tensor gives
`k_z = 2 α / R³` on the collinear axis and `k_x = k_y = −α / R³` on the two transverse axes
(axis factors `2, −1, −1`). The three axes are independent one-dimensional problems, so the total
shift is `ΔE(2c) + 2 ΔE(−c)` with `c = α / R³` (`drudeDispersionEnergy`). The map from the
microscopic constants to `k` is part of this modelling and enters only through this definition.

Results.
* `drudeZeroPointShift_quartic_bound`: for `|k| ≤ 1/2`,
  `|ΔE(k) + ħ ω₀ k² / 8| ≤ ħ ω₀ k⁴ / 8`, i.e. `ΔE(k) = −(ħ ω₀ / 8) k² + O(k⁴)` with an explicit
  constant.
* `drude_london_dispersion`: for `4 α ≤ R³`,
  `|E(R) + C₆ / R⁶| ≤ (9/4) ħ ω₀ α⁴ / R¹²` with `C₆ = (3/4) ħ ω₀ α²` (`drudeC6`), the London
  `−C₆/R⁶` law for the Drude model.

Assumptions (explicit hypotheses): `ħ > 0`, `ω₀ > 0`, `α > 0`, `R > 0`, and the separation
condition `4 α ≤ R³` (so that every `|k| ≤ 1/2`).

Proof sketch. With `s = √(1+k)`, `t = √(1−k)` one has `(s+t)² = 2 + 2 s t` and `(s t)² = 1 − k²`.
Squaring comparisons give `1 − k²/2 − k⁴/4 ≤ s t ≤ 1 − k²/2`, hence
`2 − k²/4 − k⁴/4 ≤ s + t ≤ 2 − k²/4`. The three axes are summed with the triangle inequality.

Not covered: quantization of the oscillators (the zero-point energy `ħω/2` per normal mode is
taken as the model's energy), the derivation of the dipole tensor and of the axis factors from
electrostatics, higher multipoles, retardation (Casimir–Polder), non-identical oscillators
(the general `C₆` with two frequencies), and any relation to real atomic polarizabilities.
Catalogue parent: IM-03 (London dispersion); compare IM-14 (finite-basis perturbation route).
Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Intermolecular

/-- One-axis coupled Drude oscillators: the potential with bilinear coupling `−κ k x₁ x₂`
separates into the normal coordinates `x₁ + x₂` and `x₁ − x₂` with stiffnesses `κ (1 − k)`
and `κ (1 + k)`. -/
theorem coupled_oscillator_normal_modes (κ k x₁ x₂ : ℝ) :
    κ / 2 * x₁ ^ 2 + κ / 2 * x₂ ^ 2 - κ * k * x₁ * x₂
      = κ * (1 - k) / 4 * (x₁ + x₂) ^ 2 + κ * (1 + k) / 4 * (x₁ - x₂) ^ 2 := by
  ring

/-- The normal-mode frequencies `ω₀ √(1 ± k)` square to `ω₀² (1 ± k)`, the stiffnesses
`κ (1 ± k)` divided by the mass when `κ = m ω₀²`. -/
theorem normal_mode_frequency_sq (ω₀ k : ℝ) (hLower : -1 ≤ k) (hUpper : k ≤ 1) :
    (ω₀ * Real.sqrt (1 + k)) ^ 2 = ω₀ ^ 2 * (1 + k) ∧
      (ω₀ * Real.sqrt (1 - k)) ^ 2 = ω₀ ^ 2 * (1 - k) := by
  constructor
  · rw [mul_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 1 + k by linarith)]
  · rw [mul_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 1 - k by linarith)]

/-- Zero-point energy shift of two identical oscillators of frequency `ω₀` whose normal modes
have frequencies `ω₀ √(1 + k)` and `ω₀ √(1 − k)`. -/
noncomputable def drudeZeroPointShift (hbar ω₀ k : ℝ) : ℝ :=
  hbar / 2 * (ω₀ * Real.sqrt (1 + k) + ω₀ * Real.sqrt (1 - k) - 2 * ω₀)

/-- Two-sided bounds on `√(1+k) + √(1−k) − 2 + k²/4` for `|k| ≤ 1/2`. -/
private lemma sqrt_pair_bounds (k : ℝ) (hk : |k| ≤ 1 / 2) :
    -(k ^ 4 / 4) ≤ Real.sqrt (1 + k) + Real.sqrt (1 - k) - 2 + k ^ 2 / 4 ∧
      Real.sqrt (1 + k) + Real.sqrt (1 - k) - 2 + k ^ 2 / 4 ≤ 0 := by
  obtain ⟨hkLo, hkHi⟩ := abs_le.mp hk
  have hk2 : k ^ 2 ≤ 1 / 4 := by nlinarith
  have hk2nn : 0 ≤ k ^ 2 := sq_nonneg k
  have hCube : 0 ≤ (k ^ 2) ^ 2 * (1 / 4 - k ^ 2) :=
    mul_nonneg (sq_nonneg (k ^ 2)) (sub_nonneg.2 hk2)
  have hQuart : 0 ≤ (k ^ 2) ^ 2 * k ^ 2 * (1 / 4 - k ^ 2) :=
    mul_nonneg (mul_nonneg (sq_nonneg (k ^ 2)) hk2nn) (sub_nonneg.2 hk2)
  have hSq : 0 ≤ k ^ 2 * (1 / 4 - k ^ 2) := mul_nonneg hk2nn (sub_nonneg.2 hk2)
  have hp : 0 ≤ 1 + k := by linarith
  have hm : 0 ≤ 1 - k := by linarith
  have hs0 : 0 ≤ Real.sqrt (1 + k) := Real.sqrt_nonneg _
  have ht0 : 0 ≤ Real.sqrt (1 - k) := Real.sqrt_nonneg _
  have hs2 : Real.sqrt (1 + k) ^ 2 = 1 + k := Real.sq_sqrt hp
  have ht2 : Real.sqrt (1 - k) ^ 2 = 1 - k := Real.sq_sqrt hm
  set s := Real.sqrt (1 + k) with hsDef
  set t := Real.sqrt (1 - k) with htDef
  have hw0 : 0 ≤ s * t := mul_nonneg hs0 ht0
  have hw2 : (s * t) ^ 2 = 1 - k ^ 2 := by rw [mul_pow, hs2, ht2]; ring
  have hu0 : 0 ≤ s + t := add_nonneg hs0 ht0
  have hu2 : (s + t) ^ 2 = 2 + 2 * (s * t) := by
    have hExpand : (s + t) ^ 2 = s ^ 2 + t ^ 2 + 2 * (s * t) := by ring
    rw [hExpand, hs2, ht2]; ring
  -- upper bound on the product `s t = √(1 − k²)`
  have hB : 0 < 1 - k ^ 2 / 2 := by linarith
  have hwUp : s * t ≤ 1 - k ^ 2 / 2 := by
    by_contra hcon
    push_neg at hcon
    have h1 : (1 - k ^ 2 / 2) * (1 - k ^ 2 / 2) < (s * t) * (s * t) :=
      mul_self_lt_mul_self hB.le hcon
    first
      | linarith [sq_nonneg (k ^ 2)]
      | nlinarith [sq_nonneg (k ^ 2)]
  -- lower bound on the product
  have hwLo : 1 - k ^ 2 / 2 - k ^ 4 / 4 ≤ s * t := by
    by_contra hcon
    push_neg at hcon
    have h1 : (s * t) * (s * t) < (1 - k ^ 2 / 2 - k ^ 4 / 4) * (1 - k ^ 2 / 2 - k ^ 4 / 4) :=
      mul_self_lt_mul_self hw0 hcon
    first
      | linarith [sq_nonneg (k ^ 2)]
      | nlinarith [sq_nonneg (k ^ 2)]
  -- upper bound on the sum
  have hA : 0 < 2 - k ^ 2 / 4 := by linarith
  have huUp : s + t ≤ 2 - k ^ 2 / 4 := by
    by_contra hcon
    push_neg at hcon
    have h1 : (2 - k ^ 2 / 4) * (2 - k ^ 2 / 4) < (s + t) * (s + t) :=
      mul_self_lt_mul_self hA.le hcon
    first
      | linarith [sq_nonneg (k ^ 2)]
      | nlinarith [sq_nonneg (k ^ 2)]
  -- lower bound on the sum
  have huLo : 2 - k ^ 2 / 4 - k ^ 4 / 4 ≤ s + t := by
    by_contra hcon
    push_neg at hcon
    have h1 : (s + t) * (s + t) < (2 - k ^ 2 / 4 - k ^ 4 / 4) * (2 - k ^ 2 / 4 - k ^ 4 / 4) :=
      mul_self_lt_mul_self hu0 hcon
    first
      | linarith [sq_nonneg (k ^ 2)]
      | nlinarith [sq_nonneg (k ^ 2)]
  constructor <;> linarith

/-- The zero-point shift is `−(ħ ω₀ / 8) k²` up to an explicit quartic remainder. -/
theorem drudeZeroPointShift_quartic_bound (hbar ω₀ k : ℝ) (hHbar : 0 < hbar) (hOmega : 0 < ω₀)
    (hk : |k| ≤ 1 / 2) :
    |drudeZeroPointShift hbar ω₀ k + hbar * ω₀ * k ^ 2 / 8| ≤ hbar * ω₀ * k ^ 4 / 8 := by
  obtain ⟨hLo, hHi⟩ := sqrt_pair_bounds k hk
  have hP : 0 < hbar * ω₀ := mul_pos hHbar hOmega
  have hk4 : 0 ≤ k ^ 4 := by positivity
  have hEq : drudeZeroPointShift hbar ω₀ k + hbar * ω₀ * k ^ 2 / 8
      = hbar * ω₀ / 2 * (Real.sqrt (1 + k) + Real.sqrt (1 - k) - 2 + k ^ 2 / 4) := by
    unfold drudeZeroPointShift
    ring
  rw [hEq, abs_le]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hLo hP.le]
  · nlinarith [mul_le_mul_of_nonneg_left hHi hP.le, mul_nonneg hP.le hk4]

/-- London coefficient of two identical three-dimensional Drude oscillators. -/
noncomputable def drudeC6 (hbar ω₀ α : ℝ) : ℝ := 3 / 4 * hbar * ω₀ * α ^ 2

/-- Total zero-point shift of two three-dimensional Drude oscillators at separation `R`:
axis factors `2` (collinear) and `−1`, `−1` (transverse) times `α / R³`. -/
noncomputable def drudeDispersionEnergy (hbar ω₀ α R : ℝ) : ℝ :=
  drudeZeroPointShift hbar ω₀ (2 * (α / R ^ 3)) + 2 * drudeZeroPointShift hbar ω₀ (-(α / R ^ 3))

/-- London law for the Drude model: `E(R) = −C₆ / R⁶ + O(R⁻¹²)` with `C₆ = (3/4) ħ ω₀ α²`. -/
theorem drude_london_dispersion (hbar ω₀ α R : ℝ) (hHbar : 0 < hbar) (hOmega : 0 < ω₀)
    (hAlpha : 0 < α) (hR : 0 < R) (hFar : 4 * α ≤ R ^ 3) :
    |drudeDispersionEnergy hbar ω₀ α R + drudeC6 hbar ω₀ α / R ^ 6|
      ≤ 9 / 4 * hbar * ω₀ * α ^ 4 / R ^ 12 := by
  have hR3 : 0 < R ^ 3 := pow_pos hR 3
  have hc0 : 0 < α / R ^ 3 := div_pos hAlpha hR3
  have hc : α / R ^ 3 ≤ 1 / 4 := by
    rw [div_le_iff₀ hR3]
    linarith
  have hz : |2 * (α / R ^ 3)| ≤ 1 / 2 := by
    rw [abs_of_pos (show (0 : ℝ) < 2 * (α / R ^ 3) by linarith)]
    linarith
  have hx : |-(α / R ^ 3)| ≤ 1 / 2 := by
    rw [abs_neg, abs_of_pos hc0]
    linarith
  have e1 := abs_le.mp (drudeZeroPointShift_quartic_bound hbar ω₀ _ hHbar hOmega hz)
  have e2 := abs_le.mp (drudeZeroPointShift_quartic_bound hbar ω₀ _ hHbar hOmega hx)
  have hSum : drudeDispersionEnergy hbar ω₀ α R + drudeC6 hbar ω₀ α / R ^ 6
      = (drudeZeroPointShift hbar ω₀ (2 * (α / R ^ 3))
          + hbar * ω₀ * (2 * (α / R ^ 3)) ^ 2 / 8)
        + 2 * (drudeZeroPointShift hbar ω₀ (-(α / R ^ 3))
          + hbar * ω₀ * (-(α / R ^ 3)) ^ 2 / 8) := by
    unfold drudeDispersionEnergy drudeC6
    ring
  have hBound : hbar * ω₀ * (2 * (α / R ^ 3)) ^ 4 / 8 + 2 * (hbar * ω₀ * (-(α / R ^ 3)) ^ 4 / 8)
      = 9 / 4 * hbar * ω₀ * α ^ 4 / R ^ 12 := by
    ring
  rw [hSum, ← hBound, abs_le]
  constructor
  · linarith [e1.1, e2.1]
  · linarith [e1.2, e2.2]

end Coelestis.Intermolecular
