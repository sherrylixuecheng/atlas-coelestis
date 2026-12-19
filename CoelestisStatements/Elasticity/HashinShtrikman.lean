import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# EA-16 · Hashin–Shtrikman bulk-modulus bounds, two isotropic phases (statement)

**Theory.** For a two-phase composite of isotropic phases with bulk moduli `K₁, K₂`, shear
moduli `G₁, G₂` and volume fractions `f₁ + f₂ = 1`, the Hashin–Shtrikman bulk bounds are
`K_HS⁻ = K₁ + f₂ / (1 / (K₂ − K₁) + 3 f₁ / (3K₁ + 4G₁))` and `K_HS⁺`, the same expression with
phases 1 and 2 interchanged (the standard reciprocal form). This file proves
the algebraic facts about these closed forms: Reuss ≤ K_HS⁻ ≤ K_HS⁺ ≤ Voigt, all four coincide
at `f₂ = 0` (value `K₁`) and `f₂ = 1` (value `K₂`), and `K_HS⁻ = K_HS⁺` when `G₁ = G₂`.

**Form of the definition.** The reciprocal form divides by `K₂ − K₁`, which Lean evaluates as
`1 / 0 = 0` when `K₁ = K₂`. We therefore define the division-safe equivalent
`K_HS⁻ = K₁ + f₂ (K₂ − K₁)(3K₁ + 4G₁) / (3K₁ + 4G₁ + 3 f₁ (K₂ − K₁))` (and the 1 ↔ 2 swap for
`K_HS⁺`); its denominator equals `4G₁ + 3(f₂K₁ + f₁K₂) > 0`. `hsBulkLower_eq_of_ne` and
`hsBulkUpper_eq_of_ne` show that it agrees with the reciprocal form whenever `K₁ ≠ K₂`.

**Setting and assumptions.** Real numbers `0 < K₁, K₂`, `0 < G₁, G₂`, `0 ≤ f₁, f₂`,
`f₁ + f₂ = 1`, and `G₁ ≤ G₂` for the ordering. The ordering does not need `K₁ ≤ K₂`: the
differences are `4G₁f₁f₂(K₁−K₂)²/…`, `12(G₂−G₁)f₁f₂(K₁−K₂)²/…` and `3f₁f₂(K₁−K₂)²/…`, all
nonnegative. Physically the formulas are the Hashin–Shtrikman bounds when the phases are
well ordered (`K₁ ≤ K₂` and `G₁ ≤ G₂`); the theorems state the weaker hypotheses they use.

**Not covered here.** The variational (Hashin–Shtrikman) derivation, i.e. that these closed
forms bound the effective bulk modulus of every isotropic two-phase microstructure; the
shear-modulus bounds; non-well-ordered phases; more than two phases; anisotropic phases.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/Elasticity/HashinShtrikman.lean` under the same names.
-/

namespace Coelestis.Elasticity

/-- Voigt (arithmetic) average `f₁ K₁ + f₂ K₂` of two bulk moduli. -/
def twoPhaseVoigtBulk (f₁ f₂ K₁ K₂ : ℝ) : ℝ :=
  f₁ * K₁ + f₂ * K₂

/-- Reuss (harmonic) average `1 / (f₁ / K₁ + f₂ / K₂)` of two bulk moduli. -/
noncomputable def twoPhaseReussBulk (f₁ f₂ K₁ K₂ : ℝ) : ℝ :=
  1 / (f₁ / K₁ + f₂ / K₂)

/-- Hashin–Shtrikman lower bulk bound, in the division-safe form
`K₁ + f₂ (K₂ − K₁)(3K₁ + 4G₁) / (3K₁ + 4G₁ + 3 f₁ (K₂ − K₁))`. -/
noncomputable def hsBulkLower (f₁ f₂ K₁ K₂ G₁ : ℝ) : ℝ :=
  K₁ + f₂ * (K₂ - K₁) * (3 * K₁ + 4 * G₁) / (3 * K₁ + 4 * G₁ + 3 * f₁ * (K₂ - K₁))

/-- Hashin–Shtrikman upper bulk bound: `hsBulkLower` with phases 1 and 2 interchanged. -/
noncomputable def hsBulkUpper (f₁ f₂ K₁ K₂ G₂ : ℝ) : ℝ :=
  K₂ + f₁ * (K₁ - K₂) * (3 * K₂ + 4 * G₂) / (3 * K₂ + 4 * G₂ + 3 * f₂ * (K₁ - K₂))

/-- For `K₁ ≠ K₂`, `hsBulkLower` agrees with the reciprocal form
`K₁ + f₂ / (1 / (K₂ − K₁) + 3 f₁ / (3K₁ + 4G₁))`. -/
theorem hsBulkLower_eq_of_ne (f₁ f₂ K₁ K₂ G₁ : ℝ)
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hG₁ : 0 < G₁)
    (hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂) (hf : f₁ + f₂ = 1) (hK : K₁ ≠ K₂) :
    hsBulkLower f₁ f₂ K₁ K₂ G₁ =
      K₁ + f₂ / (1 / (K₂ - K₁) + 3 * f₁ / (3 * K₁ + 4 * G₁)) := by
  sorry

/-- **Hashin–Shtrikman bulk bounds lie between Reuss and Voigt.** For positive moduli,
volume fractions summing to one and `G₁ ≤ G₂`, Reuss ≤ HS lower ≤ HS upper ≤ Voigt. -/
theorem hashinShtrikman_bulk_bounds (f₁ f₂ K₁ K₂ G₁ G₂ : ℝ)
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hG₁ : 0 < G₁) (hG₂ : 0 < G₂) (hG : G₁ ≤ G₂)
    (hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂) (hf : f₁ + f₂ = 1) :
    twoPhaseReussBulk f₁ f₂ K₁ K₂ ≤ hsBulkLower f₁ f₂ K₁ K₂ G₁ ∧
      hsBulkLower f₁ f₂ K₁ K₂ G₁ ≤ hsBulkUpper f₁ f₂ K₁ K₂ G₂ ∧
      hsBulkUpper f₁ f₂ K₁ K₂ G₂ ≤ twoPhaseVoigtBulk f₁ f₂ K₁ K₂ := by
  sorry

/-- For `K₁ ≠ K₂`, `hsBulkUpper` agrees with the reciprocal form
`K₂ + f₁ / (1 / (K₁ − K₂) + 3 f₂ / (3K₂ + 4G₂))`. -/
theorem hsBulkUpper_eq_of_ne (f₁ f₂ K₁ K₂ G₂ : ℝ)
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hG₂ : 0 < G₂)
    (hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂) (hf : f₁ + f₂ = 1) (hK : K₁ ≠ K₂) :
    hsBulkUpper f₁ f₂ K₁ K₂ G₂ =
      K₂ + f₁ / (1 / (K₁ - K₂) + 3 * f₂ / (3 * K₂ + 4 * G₂)) := by
  sorry

/-- With only phase 1 present (`f₂ = 0`), all four estimates equal `K₁`. -/
theorem hsBulk_bounds_eq_of_f₂_eq_zero (f₁ f₂ K₁ K₂ G₁ G₂ : ℝ)
    (hK₂ : 0 < K₂) (hG₂ : 0 < G₂) (hf : f₁ + f₂ = 1) (hf₂ : f₂ = 0) :
    twoPhaseReussBulk f₁ f₂ K₁ K₂ = K₁ ∧ hsBulkLower f₁ f₂ K₁ K₂ G₁ = K₁ ∧
      hsBulkUpper f₁ f₂ K₁ K₂ G₂ = K₁ ∧ twoPhaseVoigtBulk f₁ f₂ K₁ K₂ = K₁ := by
  sorry

/-- With only phase 2 present (`f₂ = 1`), all four estimates equal `K₂`. -/
theorem hsBulk_bounds_eq_of_f₂_eq_one (f₁ f₂ K₁ K₂ G₁ G₂ : ℝ)
    (hK₁ : 0 < K₁) (hG₁ : 0 < G₁) (hf : f₁ + f₂ = 1) (hf₂ : f₂ = 1) :
    twoPhaseReussBulk f₁ f₂ K₁ K₂ = K₂ ∧ hsBulkLower f₁ f₂ K₁ K₂ G₁ = K₂ ∧
      hsBulkUpper f₁ f₂ K₁ K₂ G₂ = K₂ ∧ twoPhaseVoigtBulk f₁ f₂ K₁ K₂ = K₂ := by
  sorry

/-- Equal shear moduli `G₁ = G₂` make the two Hashin–Shtrikman bulk bounds coincide. -/
theorem hsBulkLower_eq_hsBulkUpper_of_shear_eq (f₁ f₂ K₁ K₂ G₁ G₂ : ℝ)
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hG₁ : 0 < G₁)
    (hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂) (hf : f₁ + f₂ = 1) (hG : G₁ = G₂) :
    hsBulkLower f₁ f₂ K₁ K₂ G₁ = hsBulkUpper f₁ f₂ K₁ K₂ G₂ := by
  sorry

end Coelestis.Elasticity
