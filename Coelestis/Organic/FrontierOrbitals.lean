import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# OR-01 · Frontier molecular orbital theory at the Hückel level: the two-orbital problem (proof)

Proofs of the statements in `CoelestisStatements/Organic/FrontierOrbitals.lean`, under the same
names. Catalogue id OR-01.

**Proof sketch.** Write `m = (α₁ + α₂)/2`, `d = (α₁ − α₂)/2` and `s = √(d² + β²)`. Then
`det (H − E·1) = (α₁ − E)(α₂ − E) − β² = (E − m)² − s² = (E − E₋)(E − E₊)`, which vanishes exactly
at the two roots. Since `s ≥ |d|`, `E₋ = m − s ≤ m − |d| = min α₁ α₂` and dually for `E₊`. For
`α₁ < α₂` with `Δ = α₂ − α₁` the stabilization is `x = s − Δ/2 ≥ 0` and `x (x + Δ) = s² − Δ²/4 = β²`.
Hence `x Δ ≤ β²` (upper bound), and substituting `β² = x² + xΔ` gives
`β²Δ² − β⁴ − xΔ³ = −x⁴ − 2Δx³ ≤ 0` (lower bound). The four-electron identity is `E₋ + E₊ = 2m`.
-/

namespace Coelestis.Organic

/-- Two-orbital Hückel matrix: Coulomb integrals `α₁`, `α₂` on the diagonal and resonance integral
`β` off the diagonal, in an orthogonal basis. -/
def fmoHamiltonian (α₁ α₂ β : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![α₁, β; β, α₂]

/-- Lower (bonding) root `E₋ = (α₁ + α₂)/2 − √(((α₁ − α₂)/2)² + β²)`. -/
noncomputable def fmoLower (α₁ α₂ β : ℝ) : ℝ :=
  (α₁ + α₂) / 2 - Real.sqrt (((α₁ - α₂) / 2) ^ 2 + β ^ 2)

/-- Upper (antibonding) root `E₊ = (α₁ + α₂)/2 + √(((α₁ − α₂)/2)² + β²)`. -/
noncomputable def fmoUpper (α₁ α₂ β : ℝ) : ℝ :=
  (α₁ + α₂) / 2 + Real.sqrt (((α₁ - α₂) / 2) ^ 2 + β ^ 2)

private theorem sq_sqrt_gap (α₁ α₂ β : ℝ) :
    Real.sqrt (((α₁ - α₂) / 2) ^ 2 + β ^ 2) ^ 2 = ((α₁ - α₂) / 2) ^ 2 + β ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- **Secular equation.** `det (H − E·1) = 0` holds exactly at the two roots `E₋`, `E₊`. -/
theorem fmo_secular_iff (α₁ α₂ β E : ℝ) :
    (fmoHamiltonian α₁ α₂ β - E • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 ↔
      E = fmoLower α₁ α₂ β ∨ E = fmoUpper α₁ α₂ β := by
  have hs := sq_sqrt_gap α₁ α₂ β
  have hdet : (fmoHamiltonian α₁ α₂ β - E • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det =
      (E - fmoLower α₁ α₂ β) * (E - fmoUpper α₁ α₂ β) := by
    simp [Matrix.det_fin_two, fmoHamiltonian, fmoLower, fmoUpper]
    linear_combination hs
  rw [hdet, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- **Stabilization is nonnegative.** The lower level lies at or below both Coulomb integrals. -/
theorem fmo_lower_le_min (α₁ α₂ β : ℝ) : fmoLower α₁ α₂ β ≤ min α₁ α₂ := by
  have hs := sq_sqrt_gap α₁ α₂ β
  have h0 := Real.sqrt_nonneg (((α₁ - α₂) / 2) ^ 2 + β ^ 2)
  have habs : |α₁ - α₂| / 2 ≤ Real.sqrt (((α₁ - α₂) / 2) ^ 2 + β ^ 2) := by
    apply Real.le_sqrt_of_sq_le
    rw [div_pow, sq_abs]; nlinarith [sq_nonneg β]
  unfold fmoLower
  rcases le_total α₁ α₂ with h | h
  · rw [min_eq_left h, abs_of_nonpos (by linarith)] at *; linarith
  · rw [min_eq_right h, abs_of_nonneg (by linarith)] at *; linarith

/-- The upper level lies at or above both Coulomb integrals. -/
theorem fmo_max_le_upper (α₁ α₂ β : ℝ) : max α₁ α₂ ≤ fmoUpper α₁ α₂ β := by
  have habs : |α₁ - α₂| / 2 ≤ Real.sqrt (((α₁ - α₂) / 2) ^ 2 + β ^ 2) := by
    apply Real.le_sqrt_of_sq_le
    rw [div_pow, sq_abs]; nlinarith [sq_nonneg β]
  unfold fmoUpper
  rcases le_total α₁ α₂ with h | h
  · rw [max_eq_right h, abs_of_nonpos (by linarith)] at *; linarith
  · rw [max_eq_left h, abs_of_nonneg (by linarith)] at *; linarith

/-- **Second-order estimate with error bound.** For `α₁ < α₂` (orbital 1 lower) the
stabilization `α₁ − E₋` lies between `β²/Δ − β⁴/Δ³` and `β²/Δ`, where `Δ = α₂ − α₁`. -/
theorem fmo_stabilization_bounds (α₁ α₂ β : ℝ) (hGap : α₁ < α₂) :
    β ^ 2 / (α₂ - α₁) - β ^ 4 / (α₂ - α₁) ^ 3 ≤ α₁ - fmoLower α₁ α₂ β ∧
      α₁ - fmoLower α₁ α₂ β ≤ β ^ 2 / (α₂ - α₁) := by
  set Δ := α₂ - α₁ with hΔ
  have hΔpos : 0 < Δ := by linarith
  set s := Real.sqrt (((α₁ - α₂) / 2) ^ 2 + β ^ 2) with hsdef
  have hs : s ^ 2 = Δ ^ 2 / 4 + β ^ 2 := by
    rw [hsdef, sq_sqrt_gap]; ring
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsd : Δ / 2 ≤ s := by nlinarith [sq_nonneg β]
  have hstab : α₁ - fmoLower α₁ α₂ β = s - Δ / 2 := by
    unfold fmoLower; rw [← hsdef]; ring
  rw [hstab]
  -- (s - Δ/2)(s + Δ/2) = β²
  have hprod : (s - Δ / 2) * (s + Δ / 2) = β ^ 2 := by nlinarith
  have hx : 0 ≤ s - Δ / 2 := by linarith
  constructor
  · rw [div_sub_div _ _ hΔpos.ne' (by positivity), div_le_iff₀ (by positivity)]
    have key : β ^ 2 * Δ ^ 3 - Δ * β ^ 4 - (s - Δ / 2) * (Δ * Δ ^ 3) =
        -Δ * ((s - Δ / 2) ^ 4 + 2 * Δ * (s - Δ / 2) ^ 3) := by
      linear_combination (-(Δ ^ 3 - Δ * (β ^ 2 + (s - Δ / 2) * (s + Δ / 2)))) * hprod
    have : 0 ≤ Δ * ((s - Δ / 2) ^ 4 + 2 * Δ * (s - Δ / 2) ^ 3) := by positivity
    linarith
  · rw [le_div_iff₀ hΔpos]
    nlinarith

/-- **Two electrons.** Moving two electrons from the lower unperturbed orbital into `E₋` gives a
nonnegative net stabilization `2 min α₁ α₂ − 2E₋`. -/
theorem fmo_twoElectron_stabilization (α₁ α₂ β : ℝ) :
    0 ≤ 2 * min α₁ α₂ - 2 * fmoLower α₁ α₂ β := by
  linarith [fmo_lower_le_min α₁ α₂ β]

/-- **Four electrons.** With both levels doubly occupied the orbital energy equals that of the
noninteracting pair (orthogonal basis; no overlap repulsion). -/
theorem fmo_fourElectron_noNet (α₁ α₂ β : ℝ) :
    2 * fmoLower α₁ α₂ β + 2 * fmoUpper α₁ α₂ β = 2 * α₁ + 2 * α₂ := by
  unfold fmoLower fmoUpper; ring

/-- The two roots sum to the trace of the Hückel matrix. -/
theorem fmo_trace (α₁ α₂ β : ℝ) :
    fmoLower α₁ α₂ β + fmoUpper α₁ α₂ β = (fmoHamiltonian α₁ α₂ β).trace := by
  simp [fmoLower, fmoUpper, fmoHamiltonian, Matrix.trace_fin_two]

end Coelestis.Organic
