import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# MK-45 · Jackson–Hunt eutectic spacing: minimum-undercooling selection

In directional solidification of a binary eutectic with lamellar spacing `λ` at growth velocity
`V`, the Jackson–Hunt analysis gives the interface undercooling as the sum of a solutal term,
proportional to `V λ` (lateral diffusion between the lamellae), and a capillary term,
proportional to `1/λ` (curvature of the interfaces):

  `ΔT(λ) = K₁ V λ + K₂ / λ`,

with material constants `K₁, K₂ > 0`. Under the extremum (minimum-undercooling) hypothesis the
operating spacing is the minimizer of `ΔT`. This file proves that `ΔT` has exactly one minimizer
on `λ > 0`, characterised by `λ² V = K₂ / K₁` (equivalently, the stationarity condition
`dΔT/dλ = 0`), so `λ = √(K₂ / (K₁ V))`, and that the minimum undercooling is
`ΔT_min = 2 √(K₁ K₂ V)`; hence `ΔT_min² / V = 4 K₁ K₂` and `ΔT_min λ = 2 K₂`.

**Results.**
* `deriv_eutecticUndercooling_eq_zero_iff`: for `λ > 0`, `dΔT/dλ = 0 ⟺ λ² V = K₂ / K₁`.
* `eutecticUndercooling_isMin_iff`: for `λ > 0`, `λ` minimizes `ΔT` over `λ > 0` iff
  `λ² V = K₂ / K₁`.
* `eutecticSpacing_isMin`: `√(K₂ / (K₁ V))` is positive and minimizes `ΔT`.
* `existsUnique_eutecticSpacing`: exactly one positive spacing minimizes `ΔT`.
* `eutecticUndercooling_minSpacing`: `ΔT(√(K₂ / (K₁ V))) = 2 √(K₁ K₂ V)`.

**Version.** The two-term undercooling law is taken as given, with constant positive `K₁`, `K₂`
and growth velocity `V > 0`; the minimum-undercooling (extremum) criterion is the selection rule.

**Not covered:** the derivation of `K₁` and `K₂` from the Fourier-series solution of the
diffusion field ahead of the front and from the Gibbs–Thomson relation (lamellar or rod geometry,
volume fractions, contact angles, liquidus slopes); off-eutectic compositions; the stability
range of spacings and the actual spacing selection beyond the extremum hypothesis; rapid
solidification corrections.

Proof sketch: `ΔT'(λ) = K₁ V − K₂ / λ²`, which vanishes iff `λ² V = K₂ / K₁`. By AM–GM,
`K₁ V λ + K₂ / λ ≥ 2 √(K₁ K₂ V)` with equality iff `K₁ V λ = K₂ / λ`, i.e. `λ² V = K₂ / K₁`.

Catalogue id: not yet assigned (direction 55, Microstructure). Statement drafted and proof
written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Microstructure

/-- Jackson–Hunt undercooling `ΔT(λ) = K₁ V λ + K₂ / λ` at lamellar spacing `lam`. -/
noncomputable def eutecticUndercooling (K₁ K₂ V lam : ℝ) : ℝ :=
  K₁ * V * lam + K₂ / lam

/-- Minimum-undercooling spacing `λ_ext = √(K₂ / (K₁ V))`. -/
noncomputable def eutecticSpacing (K₁ K₂ V : ℝ) : ℝ :=
  Real.sqrt (K₂ / (K₁ * V))

/-- If `s > 0` satisfies `s² V = K₂ / K₁`, then `ΔT(μ) − ΔT(s) = K₁ V (μ − s)² / μ` for `μ > 0`. -/
private lemma undercooling_sub_eq {K₁ K₂ V s mu : ℝ} (hK₁ : 0 < K₁) (hs : 0 < s) (hmu : 0 < mu)
    (hCond : s ^ 2 * V = K₂ / K₁) :
    eutecticUndercooling K₁ K₂ V mu - eutecticUndercooling K₁ K₂ V s =
      K₁ * V * (mu - s) ^ 2 / mu := by
  rw [eq_div_iff hK₁.ne'] at hCond
  have hK : K₂ = K₁ * V * s ^ 2 := by linear_combination -hCond
  have hm : mu * mu⁻¹ = 1 := mul_inv_cancel₀ hmu.ne'
  have hl : s * s⁻¹ = 1 := mul_inv_cancel₀ hs.ne'
  unfold eutecticUndercooling
  simp only [div_eq_mul_inv]
  linear_combination (mu⁻¹ - s⁻¹) * hK + K₁ * V * (2 * s - mu) * hm - K₁ * V * s * hl

/-- The spacing `√(K₂ / (K₁ V))` is positive and satisfies `λ² V = K₂ / K₁`. -/
private lemma eutecticSpacing_spec {K₁ K₂ V : ℝ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hV : 0 < V) :
    0 < eutecticSpacing K₁ K₂ V ∧ eutecticSpacing K₁ K₂ V ^ 2 * V = K₂ / K₁ := by
  have hy : 0 < K₂ / (K₁ * V) := div_pos hK₂ (mul_pos hK₁ hV)
  refine ⟨Real.sqrt_pos.mpr hy, ?_⟩
  rw [eutecticSpacing, Real.sq_sqrt hy.le, div_mul_eq_mul_div, mul_div_mul_right _ _ hV.ne']

/-- For positive spacing, the undercooling is stationary iff `λ² V = K₂ / K₁`. -/
theorem deriv_eutecticUndercooling_eq_zero_iff {K₁ K₂ V lam : ℝ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂)
    (hV : 0 < V) (hLam : 0 < lam) :
    deriv (eutecticUndercooling K₁ K₂ V) lam = 0 ↔ lam ^ 2 * V = K₂ / K₁ := by
  have hd : HasDerivAt (eutecticUndercooling K₁ K₂ V) (K₁ * V * 1 + K₂ * -(lam ^ 2)⁻¹) lam := by
    have h := HasDerivAt.add ((hasDerivAt_id lam).const_mul (K₁ * V))
      ((hasDerivAt_inv hLam.ne').const_mul K₂)
    have hfun : eutecticUndercooling K₁ K₂ V =
        (fun y => K₁ * V * id y) + fun y => K₂ * y⁻¹ := by
      funext y
      simp only [eutecticUndercooling, Pi.add_apply, id, div_eq_mul_inv]
    rw [hfun]
    exact h
  have hl2 : 0 < lam ^ 2 := pow_pos hLam 2
  have hinv : lam ^ 2 * (lam ^ 2)⁻¹ = 1 := mul_inv_cancel₀ hl2.ne'
  have hkey : (K₁ * V * 1 + K₂ * -(lam ^ 2)⁻¹) * lam ^ 2 = K₁ * (lam ^ 2 * V) - K₂ := by
    linear_combination (-K₂) * hinv
  rw [hd.deriv, eq_div_iff hK₁.ne']
  constructor
  · intro h
    have h0 : K₁ * (lam ^ 2 * V) - K₂ = 0 := by rw [← hkey, h, zero_mul]
    linear_combination h0
  · intro h
    have h0 : (K₁ * V * 1 + K₂ * -(lam ^ 2)⁻¹) * lam ^ 2 = 0 := by
      rw [hkey]
      linear_combination h
    exact (mul_eq_zero.mp h0).resolve_right hl2.ne'

/-- A positive spacing minimizes the undercooling over all positive spacings iff
`λ² V = K₂ / K₁`. -/
theorem eutecticUndercooling_isMin_iff {K₁ K₂ V lam : ℝ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂)
    (hV : 0 < V) (hLam : 0 < lam) :
    (∀ mu : ℝ, 0 < mu → eutecticUndercooling K₁ K₂ V lam ≤ eutecticUndercooling K₁ K₂ V mu) ↔
      lam ^ 2 * V = K₂ / K₁ := by
  have hK₁V : 0 < K₁ * V := mul_pos hK₁ hV
  constructor
  · intro hMin
    obtain ⟨hs, hsCond⟩ := eutecticSpacing_spec hK₁ hK₂ hV
    have hle := hMin _ hs
    have hsub := undercooling_sub_eq hK₁ hs hLam hsCond
    have hnn : 0 ≤ K₁ * V * (lam - eutecticSpacing K₁ K₂ V) ^ 2 / lam :=
      div_nonneg (mul_nonneg hK₁V.le (sq_nonneg _)) hLam.le
    have h0 : K₁ * V * (lam - eutecticSpacing K₁ K₂ V) ^ 2 / lam = 0 := by linarith
    rw [div_eq_zero_iff, or_iff_left hLam.ne'] at h0
    have hsq := (mul_eq_zero.mp h0).resolve_left hK₁V.ne'
    have hEq : lam = eutecticSpacing K₁ K₂ V :=
      sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp hsq)
    rw [hEq]
    exact hsCond
  · intro hCond mu hmu
    have hsub := undercooling_sub_eq hK₁ hLam hmu hCond
    have hnn : 0 ≤ K₁ * V * (mu - lam) ^ 2 / mu :=
      div_nonneg (mul_nonneg hK₁V.le (sq_nonneg _)) hmu.le
    linarith

/-- The spacing `√(K₂ / (K₁ V))` is positive and minimizes the undercooling over all positive
spacings. -/
theorem eutecticSpacing_isMin {K₁ K₂ V : ℝ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hV : 0 < V) :
    0 < eutecticSpacing K₁ K₂ V ∧ ∀ mu : ℝ, 0 < mu →
      eutecticUndercooling K₁ K₂ V (eutecticSpacing K₁ K₂ V) ≤ eutecticUndercooling K₁ K₂ V mu := by
  obtain ⟨hs, hsCond⟩ := eutecticSpacing_spec hK₁ hK₂ hV
  exact ⟨hs, (eutecticUndercooling_isMin_iff hK₁ hK₂ hV hs).mpr hsCond⟩

/-- Exactly one positive spacing minimizes the Jackson–Hunt undercooling. -/
theorem existsUnique_eutecticSpacing {K₁ K₂ V : ℝ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hV : 0 < V) :
    ∃! lam : ℝ, 0 < lam ∧
      ∀ mu : ℝ, 0 < mu → eutecticUndercooling K₁ K₂ V lam ≤ eutecticUndercooling K₁ K₂ V mu := by
  obtain ⟨hs, hsCond⟩ := eutecticSpacing_spec hK₁ hK₂ hV
  refine ⟨eutecticSpacing K₁ K₂ V, eutecticSpacing_isMin hK₁ hK₂ hV, ?_⟩
  rintro y ⟨hy, hyMin⟩
  have hyCond := (eutecticUndercooling_isMin_iff hK₁ hK₂ hV hy).mp hyMin
  have hsq : y ^ 2 = eutecticSpacing K₁ K₂ V ^ 2 :=
    mul_right_cancel₀ hV.ne' (hyCond.trans hsCond.symm)
  exact (pow_left_inj₀ hy.le hs.le two_ne_zero).mp hsq

/-- The minimum undercooling is `2 √(K₁ K₂ V)`. -/
theorem eutecticUndercooling_minSpacing {K₁ K₂ V : ℝ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂)
    (hV : 0 < V) :
    eutecticUndercooling K₁ K₂ V (eutecticSpacing K₁ K₂ V) = 2 * Real.sqrt (K₁ * K₂ * V) := by
  obtain ⟨hs, hsCond⟩ := eutecticSpacing_spec hK₁ hK₂ hV
  have hK₁V : 0 < K₁ * V := mul_pos hK₁ hV
  have hs2 : eutecticSpacing K₁ K₂ V ^ 2 = K₂ / (K₁ * V) :=
    Real.sq_sqrt (div_pos hK₂ hK₁V).le
  rw [eq_div_iff hK₁.ne'] at hsCond
  have hK : K₂ = K₁ * V * eutecticSpacing K₁ K₂ V ^ 2 := by linear_combination -hsCond
  have hl : eutecticSpacing K₁ K₂ V * (eutecticSpacing K₁ K₂ V)⁻¹ = 1 :=
    mul_inv_cancel₀ hs.ne'
  have hinv : (K₁ * V) * (K₁ * V)⁻¹ = 1 := mul_inv_cancel₀ hK₁V.ne'
  have hprod : K₁ * K₂ * V = (K₁ * V * eutecticSpacing K₁ K₂ V) ^ 2 := by
    rw [mul_pow, hs2, div_eq_mul_inv]
    linear_combination (-(K₁ * V * K₂)) * hinv
  rw [hprod, Real.sqrt_sq (mul_nonneg hK₁V.le hs.le)]
  unfold eutecticUndercooling
  rw [div_eq_mul_inv]
  linear_combination (eutecticSpacing K₁ K₂ V)⁻¹ * hK + K₁ * V * eutecticSpacing K₁ K₂ V * hl

end Coelestis.Microstructure
