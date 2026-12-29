import SphericalHarmonics.L2Decomposition
import Coelestis.Microstructure.MullinsSekerkaHarmonicFlowSector

/-!
# MK-12 · Bounded forward spectral evolution at fixed radius

For the one-sided linearized growth law of Mullins and Sekerka
(1963), `mullins1963morphological`, doi:10.1063/1.1702607, positive
capillarity bounds the growth exponents above uniformly in the
harmonic degree. We use an elementary quadratic majorant and the
orthogonal Hilbert decomposition of the actual sphere sectors.
For each nonnegative time the exponential multipliers act on the
square-summable sector coefficients, giving bounded linear maps
on the entire sphere `L²`. Their composition adds time, and the
restriction to every shape sector is the physical mode multiplier.

Degrees zero and one are fixed in this extension of the shape
evolution to ambient `L²`. The result is a frozen-radius forward
linear evolution. The sector decomposition comes from Apache-2.0
`gleason-theorem-lean`, pinned to upstream commit
`6d574e041bcde06c43b7010caa56bbb87f8cb342`.

Local proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open SphericalHarmonics
open scoped NNReal

namespace Coelestis.Microstructure

/-- A nonnegative uniform upper bound on the growth exponents. -/
noncomputable def mullinsSekerkaSpectralBound (Δ Γ R M : ℝ) : ℝ :=
  (M / R ^ 3) * ((Δ * R) ^ 2 / (4 * Γ))

/-- The shape exponent, extended by zero on degrees zero and one. -/
noncomputable def mullinsSekerkaSpectralRate (Δ Γ R M : ℝ) (degree : ℕ) : ℝ :=
  if 2 ≤ degree then mullinsSekerkaModeGrowth (degree - 1) Δ Γ R M else 0

/-- Positive capillarity bounds the growth exponent of every degree
above by the same finite constant. -/
theorem mullinsSekerka_spectral_growth_upper_bound (m : ℕ) (Δ Γ R M : ℝ)
    (hΓ : 0 < Γ) (hR : 0 < R) (hM : 0 ≤ M) :
    mullinsSekerkaModeGrowth m Δ Γ R M ≤ mullinsSekerkaSpectralBound Δ Γ R M := by
  have hFactor : (m : ℝ) ≤ mullinsSekerkaModeFactor m := by
    unfold mullinsSekerkaModeFactor
    nlinarith [sq_nonneg (m : ℝ)]
  have hTerm := mul_le_mul_of_nonneg_left hFactor (show 0 ≤ Γ * (m : ℝ) by positivity)
  have hMajorant : (m : ℝ) * (Δ * R - Γ * mullinsSekerkaModeFactor m) ≤
      Δ * R * (m : ℝ) - Γ * (m : ℝ) ^ 2 := by nlinarith only [hTerm]
  have hSquare : Δ * R * (m : ℝ) - Γ * (m : ℝ) ^ 2 ≤ (Δ * R) ^ 2 / (4 * Γ) := by
    apply (le_div_iff₀ (by positivity : 0 < 4 * Γ)).mpr
    nlinarith only [sq_nonneg (2 * Γ * (m : ℝ) - Δ * R)]
  rw [mullinsSekerkaModeGrowth_factor m Δ Γ R M hR, mullinsSekerkaSpectralBound]
  calc
    _ = (M / R ^ 3) * ((m : ℝ) * (Δ * R - Γ * mullinsSekerkaModeFactor m)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hMajorant.trans hSquare) (by positivity)

private noncomputable abbrev SpectralCoefficients := lp (fun n : ℕ => ↥(sectorL2 n)) 2

private theorem diagonal_pointwise_bound (a : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (ha : ∀ i, |a i| ≤ C) (x : SpectralCoefficients) (i : ℕ) :
    ‖a i • x i‖ ≤ ‖(C • x : SpectralCoefficients) i‖ := by
  change ‖a i • x i‖ ≤ ‖C • x i‖
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hC]
  exact mul_le_mul_of_nonneg_right (ha i) (norm_nonneg _)

private noncomputable def diagonalMap (a : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (ha : ∀ i, |a i| ≤ C) : SpectralCoefficients →ₗ[ℝ] SpectralCoefficients where
  toFun x := ⟨fun i => a i • x i, (lp.memℓp (C • x)).mono' (diagonal_pointwise_bound a C hC ha x)⟩
  map_add' x y := by
    apply lp.ext
    funext i
    exact smul_add _ _ _
  map_smul' c x := by
    apply lp.ext
    funext i
    change a i • (c • x i) = c • (a i • x i)
    exact smul_comm (a i) c (x i)

private theorem diagonal_norm_le (a : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (ha : ∀ i, |a i| ≤ C) (x : SpectralCoefficients) : ‖diagonalMap a C hC ha x‖ ≤ C * ‖x‖ := by
  have h := lp.norm_mono (p := 2) (by norm_num)
    (x := diagonalMap a C hC ha x) (y := C • x) (diagonal_pointwise_bound a C hC ha x)
  simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hC] using h

private noncomputable def diagonalOperator (a : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (ha : ∀ i, |a i| ≤ C) : SpectralCoefficients →L[ℝ] SpectralCoefficients :=
  (diagonalMap a C hC ha).mkContinuous C (diagonal_norm_le a C hC ha)

set_option maxHeartbeats 1200000 in

/-- The actual fixed-radius sector multipliers define bounded linear
forward evolution on the sphere's Hilbert sum. -/
theorem mullinsSekerka_forward_spectral_semigroup (Δ Γ R M : ℝ)
    (hΓ : 0 < Γ) (hR : 0 < R) (hM : 0 ≤ M) :
    let J := sectorL2_isHilbertSum.linearIsometryEquiv
    ∃ T : ℝ≥0 → L2S2 →L[ℝ] L2S2,
      T 0 = ContinuousLinearMap.id ℝ L2S2 ∧
      (∀ s t, T (s + t) = (T s).comp (T t)) ∧
      (∀ t, ‖T t‖ ≤ Real.exp ((t : ℝ) * mullinsSekerkaSpectralBound Δ Γ R M)) ∧
      (∀ t x degree, J (T t x) degree =
        Real.exp ((t : ℝ) * mullinsSekerkaSpectralRate Δ Γ R M degree) • J x degree) ∧
      (∀ (t : ℝ≥0) (m : ℕ), 0 < m → ∀ u : sectorL2 (m + 1),
        T t (u : L2S2) = Real.exp ((t : ℝ) * mullinsSekerkaModeGrowth m Δ Γ R M) • (u : L2S2)) := by
  let J := sectorL2_isHilbertSum.linearIsometryEquiv
  let B := mullinsSekerkaSpectralBound Δ Γ R M
  let rate := mullinsSekerkaSpectralRate Δ Γ R M
  let a (t : ℝ≥0) (i : ℕ) := Real.exp ((t : ℝ) * rate i)
  let C (t : ℝ≥0) := Real.exp ((t : ℝ) * B)
  have hB : 0 ≤ B := by unfold B mullinsSekerkaSpectralBound; positivity
  have hRate (i : ℕ) : rate i ≤ B := by
    unfold rate mullinsSekerkaSpectralRate
    split
    · exact mullinsSekerka_spectral_growth_upper_bound (i - 1) Δ Γ R M hΓ hR hM
    · exact hB
  have hC (t : ℝ≥0) : 0 ≤ C t := (Real.exp_pos _).le
  have hA (t : ℝ≥0) (i : ℕ) : |a t i| ≤ C t := by
    rw [abs_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hRate i) t.coe_nonneg)
  let diag (t : ℝ≥0) := diagonalOperator (a t) (C t) (hC t) (hA t)
  let T (t : ℝ≥0) : L2S2 →L[ℝ] L2S2 :=
    J.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((diag t).comp J.toContinuousLinearEquiv.toContinuousLinearMap)
  have hDef (t : ℝ≥0) (x : L2S2) : T t x = J.symm (diag t (J x)) := rfl
  have hCoord (t : ℝ≥0) (x : L2S2) (i : ℕ) : J (T t x) i = a t i • J x i := by
    rw [hDef, J.apply_symm_apply]
    rfl
  refine ⟨T, ?_, ?_, ?_, hCoord, ?_⟩
  · apply ContinuousLinearMap.ext
    intro x
    apply J.injective
    apply lp.ext
    funext i
    change J (T 0 x) i = J x i
    rw [hCoord]
    simp [a]
  · intro s t
    apply ContinuousLinearMap.ext
    intro x
    apply J.injective
    apply lp.ext
    funext i
    change J (T (s + t) x) i = J (T s (T t x)) i
    rw [hCoord, hCoord s, hCoord t, smul_smul]
    simp only [a, NNReal.coe_add, add_mul, Real.exp_add]
  · intro t
    apply ContinuousLinearMap.opNorm_le_bound (T t) (hC t)
    intro x
    rw [hDef, J.symm.norm_map, ← J.norm_map x]
    exact diagonal_norm_le (a t) (C t) (hC t) (hA t) (J x)
  · intro t m hm u
    have hInput : J (u : L2S2) = lp.single 2 (m + 1) u := by
      apply J.symm.injective
      rw [J.symm_apply_apply]
      exact (sectorL2_isHilbertSum.linearIsometryEquiv_symm_apply_single u).symm
    have hRateAt : rate (m + 1) = mullinsSekerkaModeGrowth m Δ Γ R M := by
      simp [rate, mullinsSekerkaSpectralRate, show 2 ≤ m + 1 by omega]
    apply J.injective
    rw [J.map_smul]
    apply lp.ext
    funext i
    rw [hCoord, hInput]
    by_cases hi : i = m + 1
    · subst i
      simp only [a, hRateAt, lp.coeFn_smul, Pi.smul_apply]
    · simp only [lp.coeFn_smul, Pi.smul_apply, lp.single_apply_ne _ _ _ hi, smul_zero]

end Coelestis.Microstructure
