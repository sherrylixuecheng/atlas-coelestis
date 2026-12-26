import Coelestis.GeneralRelativity.CompleteNullCongruenceArea
import Mathlib.Tactic

/-!
# Area comparison for null generators regular on a finite affine interval (GR-48)

GR-48 needs regularity for every future affine parameter. If the expansion is regular on
`[0, Λ)` only, the focusing bound gives `θ(t) ≥ -m / (Λ - t)`, hence
`J(0) (Λ - t)^m ≤ J(t) Λ^m`. Letting `Λ → ∞` recovers monotone area. The ingoing cone of a round
sphere, `J = (1 - s)²`, attains equality and has decreasing area.

Setting: scalar Raychaudhuri inequality, transport law and nonnegative density are hypotheses.
The screen dimension is a positive natural number `m`.
Proof sketch: apply focusing from `t`; then `J / (Λ - s)^m` is nondecreasing.
Catalogue id: GR-48. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

open Set MeasureTheory

namespace Coelestis.GeneralRelativity

/-- Lower bound for the expansion of a generator regular on `[0, Λ)`. -/
theorem null_expansion_ge_of_regular_before {θ θ' : ℝ → ℝ} {m Λ : ℝ} (hm : 0 < m)
    (hExpansion : ∀ s ∈ Ico 0 Λ, HasDerivAt θ (θ' s) s)
    (hRaychaudhuri : ∀ s ∈ Ico 0 Λ, θ' s ≤ -(θ s ^ 2) / m)
    {t : ℝ} (ht : t ∈ Ico 0 Λ) : -(m / (Λ - t)) ≤ θ t := by
  by_contra! hLow
  have hL : 0 < Λ - t := sub_pos.mpr ht.2
  have hNegative : θ t < 0 := hLow.trans (neg_neg_of_pos (div_pos hm hL))
  have hShift (s : ℝ) (hs : s ∈ Ico 0 (Λ - t)) : s + t ∈ Ico 0 Λ :=
    ⟨add_nonneg hs.1 ht.1, by linarith [hs.2]⟩
  have hBound := Lightlike.focusing (L := Λ - t)
    (Θ := fun s => θ (s + t)) (Θ' := fun s => θ' (s + t)) hm
    (fun s hs => by
      simpa [Function.comp_def] using
        (hExpansion (s + t) (hShift s hs)).comp s ((hasDerivAt_id s).add_const t))
    (fun s hs => hRaychaudhuri (s + t) (hShift s hs))
    (by simpa using hNegative)
  simp only [zero_add] at hBound
  have hAbs : 0 < |θ t| := abs_pos.mpr hNegative.ne
  rw [le_div_iff₀ hAbs, abs_of_neg hNegative] at hBound
  have hStrict : m / (Λ - t) < -θ t := by linarith
  rw [div_lt_iff₀ hL] at hStrict
  linarith

/-- Area density bound on a generator regular on `[0, Λ)`. -/
theorem null_density_ge_of_regular_before {J θ θ' : ℝ → ℝ} {m : ℕ} {Λ : ℝ} (hm : 0 < m)
    (hExpansion : ∀ s ∈ Ico 0 Λ, HasDerivAt θ (θ' s) s)
    (hRaychaudhuri : ∀ s ∈ Ico 0 Λ, θ' s ≤ -(θ s ^ 2) / m)
    {t : ℝ} (ht : t ∈ Ico 0 Λ)
    (hDensity : ContinuousOn J (Icc 0 t))
    (hNonnegative : ∀ s ∈ Ioo 0 t, 0 ≤ J s)
    (hTransport : ∀ s ∈ Ioo 0 t, HasDerivAt J (θ s * J s) s) :
    J 0 * (Λ - t) ^ m ≤ J t * Λ ^ m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hGap (s : ℝ) (hs : s ∈ Icc 0 t) : 0 < Λ - s := by linarith [hs.2, ht.2]
  have hMono : MonotoneOn (fun s => J s / (Λ - s) ^ (k + 1)) (Icc 0 t) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun s => (θ s * J s * (Λ - s) ^ (k + 1) -
        J s * (((k + 1 : ℕ) : ℝ) * (Λ - s) ^ k * (-1))) / ((Λ - s) ^ (k + 1)) ^ 2)
      (convex_Icc 0 t)
    · apply hDensity.div
      · exact ((continuous_const.sub continuous_id).pow (k + 1)).continuousOn
      · exact fun s hs => (pow_pos (hGap s hs) _).ne'
    · rw [interior_Icc]
      intro s hs
      have hs' : s ∈ Icc 0 t := ⟨hs.1.le, hs.2.le⟩
      have hPower : HasDerivAt (fun x => (Λ - x) ^ (k + 1))
          (((k + 1 : ℕ) : ℝ) * (Λ - s) ^ k * (-1)) s := by
        simpa using ((hasDerivAt_id' s).const_sub Λ).fun_pow (k + 1)
      exact ((hTransport s hs).fun_div hPower (pow_pos (hGap s hs') _).ne').hasDerivWithinAt
    · rw [interior_Icc]
      intro s hs
      have hs' : s ∈ Icc 0 t := ⟨hs.1.le, hs.2.le⟩
      have hPos := hGap s hs'
      have hTheta := null_expansion_ge_of_regular_before (m := ((k + 1 : ℕ) : ℝ))
        (Nat.cast_pos.mpr hm) hExpansion hRaychaudhuri (t := s) ⟨hs.1.le, by linarith⟩
      have hFactor : 0 ≤ θ s * (Λ - s) + ((k + 1 : ℕ) : ℝ) := by
        rw [← neg_div, div_le_iff₀ hPos] at hTheta
        linarith
      apply div_nonneg _ (sq_nonneg _)
      have hProduct : θ s * J s * (Λ - s) ^ (k + 1) -
          J s * (((k + 1 : ℕ) : ℝ) * (Λ - s) ^ k * (-1)) =
          J s * (Λ - s) ^ k * (θ s * (Λ - s) + ((k + 1 : ℕ) : ℝ)) := by ring
      rw [hProduct]
      exact mul_nonneg (mul_nonneg (hNonnegative s hs) (pow_pos hPos k).le) hFactor
  have h := hMono ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1
  simp only [sub_zero] at h
  have hLambda : 0 < Λ := ht.1.trans_lt ht.2
  rwa [div_le_div_iff₀ (pow_pos hLambda _) (pow_pos (sub_pos.mpr ht.2) _)] at h

/-- Areas of two cuts of a congruence whose generators are regular on `[0, Λ)`. -/
theorem null_cut_area_ge_of_regular_before
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (J θ θ' : X → ℝ → ℝ) {m : ℕ} {Λ t : ℝ} (hm : 0 < m) (ht : t ∈ Ico 0 Λ)
    (hExpansion : ∀ x, ∀ s ∈ Ico 0 Λ, HasDerivAt (θ x) (θ' x s) s)
    (hRaychaudhuri : ∀ x, ∀ s ∈ Ico 0 Λ, θ' x s ≤ -(θ x s ^ 2) / m)
    (hDensity : ∀ x, ContinuousOn (J x) (Icc 0 t))
    (hNonnegative : ∀ x, ∀ s ∈ Ioo 0 t, 0 ≤ J x s)
    (hTransport : ∀ x, ∀ s ∈ Ioo 0 t, HasDerivAt (J x) (θ x s * J x s) s)
    (hFirstArea : Integrable (fun x => J x 0) μ)
    (hLaterArea : Integrable (fun x => J x t) μ) :
    (∫ x, J x 0 ∂μ) * (Λ - t) ^ m ≤ (∫ x, J x t ∂μ) * Λ ^ m := by
  rw [← integral_mul_const, ← integral_mul_const]
  exact integral_mono (hFirstArea.mul_const _) (hLaterArea.mul_const _) fun x =>
    null_density_ge_of_regular_before hm (hExpansion x) (hRaychaudhuri x) ht
      (hDensity x) (hNonnegative x) (hTransport x)

/-- The ingoing cone of the unit sphere: regular on `[0, 1)`, all local hypotheses hold with
`m = 2`, the density decreases, and the finite-interval bound is an equality. -/
theorem round_cone_density_decreases :
    (∀ s ∈ Ico (0 : ℝ) 1, HasDerivAt (fun x : ℝ => -2 / (1 - x)) (-2 / (1 - s) ^ 2) s) ∧
    (∀ s ∈ Ico (0 : ℝ) 1, -2 / (1 - s) ^ 2 ≤ -((-2 / (1 - s)) ^ 2) / 2) ∧
    (∀ s ∈ Ico (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ => (1 - x) ^ 2) (-2 / (1 - s) * (1 - s) ^ 2) s) ∧
    (∀ t ∈ Ioo (0 : ℝ) 1, (1 - t) ^ 2 < (1 - 0 : ℝ) ^ 2) ∧
    (∀ t : ℝ, (1 - 0 : ℝ) ^ 2 * (1 - t) ^ 2 = (1 - t) ^ 2 * 1 ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    have hDenom : (1 : ℝ) - s ≠ 0 := (sub_pos.mpr hs.2).ne'
    refine ((hasDerivAt_const s (-2 : ℝ)).fun_div
      ((hasDerivAt_id' s).const_sub 1) hDenom).congr_deriv ?_
    ring
  · intro s _
    apply le_of_eq
    rw [div_pow]
    ring
  · intro s hs
    have hDenom : (1 : ℝ) - s ≠ 0 := (sub_pos.mpr hs.2).ne'
    refine (((hasDerivAt_id' s).const_sub 1).fun_pow 2).congr_deriv ?_
    norm_num
    field_simp
  · intro t ht
    nlinarith [ht.1, ht.2]
  · intro t
    ring

end Coelestis.GeneralRelativity
