import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Born–Landé and Kapustinskii lattice energies (IC-11)

For a rigid ionic crystal, vary the positive separation `r` in the assumed
potential `-A / r + B / r^n`, with positive Coulomb and repulsion coefficients and real `n > 1`.
For a one-pair reference, `A = M |z₊ z₋| e² / (4π ε₀)`; to get molar dissociation
energy for that normalization, multiply the negative of the minimum by Avogadro's constant.
The Madelung coefficient is an input. In the variable `x = r₀ / r`, the energy is proportional
to `-x + x^n / n`, and the strict tangent inequality for `x^n` at one proves the global result.

Kapustinskii's 1956 equation (4) instead uses the Born–Mayer correction factor at the sum of
the six-coordinate radii and scales the rock-salt Madelung coefficient by the number of ions
per formula unit. The empirical substitution is an explicit hypothesis about the surrogate
Madelung coefficient. The fitted length and Coulomb scale are inputs in consistent units.
This model provides no error bound for real crystals and includes no thermal,
zero-point or polarization corrections.
-/

set_option autoImplicit false

namespace Coelestis.Inorganic

/-- Signed Born–Landé potential relative to separated ions, at positive separation. -/
noncomputable def bornLandePotential (A B n r : ℝ) : ℝ :=
  -A / r + B / r ^ n

/-- Candidate equilibrium separation in the Born–Landé model. -/
noncomputable def bornLandeRadius (A B n : ℝ) : ℝ :=
  (n * B / A) ^ (1 / (n - 1))

/-- The explicit Born–Landé radius is positive and gives the unique global minimum
on positive separations, with the signed energy of the bound state. -/
theorem born_lande_unique_minimum (A B n : ℝ) (hA : 0 < A) (hB : 0 < B) (hn : 1 < n) :
    let r₀ := bornLandeRadius A B n
    0 < r₀ ∧
      bornLandePotential A B n r₀ = -A / r₀ * (1 - 1 / n) ∧
      ∀ r : ℝ, 0 < r → r ≠ r₀ → bornLandePotential A B n r₀ < bornLandePotential A B n r := by
  dsimp only
  set r₀ := bornLandeRadius A B n
  have hn0 : 0 < n := by linarith
  have hn1 : 0 < n - 1 := sub_pos.mpr hn
  have hbase : 0 < n * B / A := by positivity
  have hr₀ : 0 < r₀ := Real.rpow_pos_of_pos hbase _
  have hroot : r₀ ^ (n - 1) = n * B / A := by
    rw [show r₀ = (n * B / A) ^ (1 / (n - 1)) from rfl,
      ← Real.rpow_mul hbase.le, one_div_mul_cancel hn1.ne', Real.rpow_one]
  have hbalance : B = (A / r₀) / n * r₀ ^ n := by
    rw [Real.rpow_sub_one hr₀.ne'] at hroot
    rw [show r₀ ^ n = n * B / A * r₀ from (div_eq_iff hr₀.ne').mp hroot]
    field_simp
  have hscale (r : ℝ) (hr : 0 < r) :
      bornLandePotential A B n r = A / r₀ * (-(r₀ / r) + (r₀ / r) ^ n / n) := by
    unfold bornLandePotential
    rw [hbalance, Real.div_rpow hr₀.le hr.le]
    field_simp [hr.ne', hr₀.ne', (Real.rpow_pos_of_pos hr n).ne']
  have hvalue : bornLandePotential A B n r₀ = -A / r₀ * (1 - 1 / n) := by
    rw [hscale r₀ hr₀, div_self hr₀.ne', Real.one_rpow]
    ring
  refine ⟨hr₀, hvalue, ?_⟩
  intro r hr hne
  have hx : 0 < r₀ / r := div_pos hr₀ hr
  have hxne : r₀ / r - 1 ≠ 0 := by
    intro he
    apply hne
    have hratio : r₀ / r = 1 := by linarith
    simpa using ((div_eq_iff hr.ne').mp hratio).symm
  have ht := one_add_mul_self_lt_rpow_one_add (s := r₀ / r - 1)
    (by linarith) hxne hn
  rw [show 1 + (r₀ / r - 1) = r₀ / r by ring] at ht
  have hscaled := (div_lt_div_iff_of_pos_right hn0).mpr ht
  rw [hscale r₀ hr₀, hscale r hr, div_self hr₀.ne', Real.one_rpow]
  apply mul_lt_mul_of_pos_left _ (div_pos hA hr₀)
  have htangent : (1 + n * (r₀ / r - 1)) / n = 1 / n + r₀ / r - 1 := by
    field_simp [hn0.ne']
    ring
  rw [htangent] at hscaled
  linarith

/-- Kapustinskii's empirical molar dissociation-energy estimate, with the charge product
taken in absolute value. The fitted length `d` has the same units as the radii. -/
noncomputable def kapustinskiiDissociation (K d : ℝ) (ν : ℕ) (zPlus zMinus rPlus rMinus : ℝ) : ℝ :=
  K * ((ν : ℝ) * |zPlus * zMinus|) / (rPlus + rMinus) * (1 - d / (rPlus + rMinus))

/-- Applying the per-ion rock-salt Madelung scaling to the Born–Mayer dissociation
expression at the sum of the radii gives Kapustinskii's formula. The estimate
is positive for radii whose sum exceeds the positive fitted length. Here `C`
is the molar Coulomb prefactor and `m` is the assumed coefficient per ion. -/
theorem kapustinskii_from_rock_salt_scaling (C d M m : ℝ) (ν : ℕ)
    (zPlus zMinus rPlus rMinus : ℝ) (hCount : 0 < ν) (hScaled : M / (ν : ℝ) = m)
    (hC : 0 < C) (hMadelung : 0 < m) (hPlus : 0 < zPlus) (hMinus : zMinus < 0)
    (hd : 0 < d) (hRadii : d < rPlus + rMinus) :
    C * M * |zPlus * zMinus| / (rPlus + rMinus) * (1 - d / (rPlus + rMinus)) =
      kapustinskiiDissociation (C * m) d ν zPlus zMinus rPlus rMinus ∧
    0 < kapustinskiiDissociation (C * m) d ν zPlus zMinus rPlus rMinus := by
  have hCountReal : (0 : ℝ) < (ν : ℝ) := by exact_mod_cast hCount
  have hSum : 0 < rPlus + rMinus := hd.trans hRadii
  have hCorrection : 0 < 1 - d / (rPlus + rMinus) := sub_pos.mpr ((div_lt_one hSum).mpr hRadii)
  have hCharge : 0 < |zPlus * zMinus| := abs_pos.mpr (mul_ne_zero hPlus.ne' hMinus.ne)
  constructor
  · rw [(div_eq_iff hCountReal.ne').mp hScaled, kapustinskiiDissociation]
    ring
  · unfold kapustinskiiDissociation
    positivity

end Coelestis.Inorganic
