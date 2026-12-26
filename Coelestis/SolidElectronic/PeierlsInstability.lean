import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-!
# SS-05 · Energy balance of a dimerized half-filled chain

With hoppings `t (1 ± δ)` the occupied level at half wave number `x` is
`-2 t √(cos² x + δ² sin² x)`. Two facts about its energy gain are proved.

* A finite ring that contains the level `cos x = 0` (an even number of cells) gains at least
  `4 t |δ|`, which beats any elastic cost `K δ²` for small `δ`.
* If no level has `cos x = 0` (an odd number of cells) the gain is at most quadratic, so a stiff
  enough lattice keeps `δ = 0` as its only minimum. Hence not every half-filled ring dimerizes.

`peierls_integrand_lower` is the pointwise bound whose integral over `[δ, 1]` gives the
`δ² log (1/δ)` gain of the infinite chain; that integration is in the note.

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.SolidElectronic

/-- Occupied-level magnitude in units of `2 t`, from the cosine and sine of the half wave number. -/
noncomputable def dimerLevel (c s δ : ℝ) : ℝ := √(c ^ 2 + δ ^ 2 * s ^ 2)

/-- Energy of a ring with levels indexed by `ι`: spin-doubled electrons plus elastic cost. -/
noncomputable def dimerRingEnergy {ι : Type*} [Fintype ι] (c s : ι → ℝ) (t K δ : ℝ) : ℝ :=
  -(4 * t) * ∑ j, dimerLevel (c j) (s j) δ + K * δ ^ 2

private lemma dimerLevel_zero (c s : ℝ) : dimerLevel c s 0 = |c| := by
  rw [dimerLevel, zero_pow two_ne_zero, zero_mul, add_zero, Real.sqrt_sq_eq_abs]

private lemma abs_le_dimerLevel (c s δ : ℝ) : |c| ≤ dimerLevel c s δ :=
  Real.abs_le_sqrt (by nlinarith [mul_nonneg (sq_nonneg δ) (sq_nonneg s)])

/-- A level at the gap centre makes the undimerized ring unstable for every stiffness. -/
theorem dimerRing_unstable {ι : Type*} [Fintype ι] {c s : ι → ℝ} {t K δ : ℝ} (ht : 0 < t)
    (j₀ : ι) (hc : c j₀ = 0) (hs : s j₀ ^ 2 = 1) (hδ : 0 < δ) (hSmall : K * δ < 4 * t) :
    dimerRingEnergy c s t K δ < dimerRingEnergy c s t K 0 := by
  classical
  have hLevel : dimerLevel (c j₀) (s j₀) δ = δ := by
    rw [dimerLevel, hc, hs, zero_pow two_ne_zero, zero_add, mul_one, Real.sqrt_sq hδ.le]
  have hZero : dimerLevel (c j₀) (s j₀) 0 = 0 := by rw [dimerLevel_zero, hc, abs_zero]
  have hGain : (∑ j, dimerLevel (c j) (s j) 0) + δ ≤ ∑ j, dimerLevel (c j) (s j) δ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
      ← Finset.add_sum_erase _ (fun j => dimerLevel (c j) (s j) δ) (Finset.mem_univ j₀),
      hLevel, hZero]
    have hRest : ∑ j ∈ Finset.univ.erase j₀, dimerLevel (c j) (s j) 0 ≤
        ∑ j ∈ Finset.univ.erase j₀, dimerLevel (c j) (s j) δ :=
      Finset.sum_le_sum fun j _ => by rw [dimerLevel_zero]; exact abs_le_dimerLevel _ _ _
    linarith
  have hElastic : K * δ ^ 2 < 4 * t * δ := by nlinarith
  have hElectron := mul_le_mul_of_nonneg_left hGain (by linarith : 0 ≤ 4 * t)
  unfold dimerRingEnergy
  nlinarith

private lemma dimerLevel_le {c : ℝ} (s δ : ℝ) (hc : c ≠ 0) :
    dimerLevel c s δ ≤ |c| + δ ^ 2 * (s ^ 2 / (2 * |c|)) := by
  have hPos : 0 < |c| := abs_pos.mpr hc
  have hExtra : 0 ≤ δ ^ 2 * (s ^ 2 / (2 * |c|)) := by positivity
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hCross : 2 * |c| * (δ ^ 2 * (s ^ 2 / (2 * |c|))) = δ ^ 2 * s ^ 2 := by
    field_simp
  nlinarith [sq_abs c, sq_nonneg (δ ^ 2 * (s ^ 2 / (2 * |c|)))]

/-- If every level is away from the gap centre and the lattice is stiff enough, the undimerized
ring is the strict minimum. -/
theorem dimerRing_stable {ι : Type*} [Fintype ι] {c s : ι → ℝ} {t K δ : ℝ} (ht : 0 < t)
    (hc : ∀ j, c j ≠ 0) (hStiff : 2 * t * ∑ j, s j ^ 2 / |c j| < K) (hδ : δ ≠ 0) :
    dimerRingEnergy c s t K 0 < dimerRingEnergy c s t K δ := by
  have hSq : 0 < δ ^ 2 := by positivity
  have hUpper : ∑ j, dimerLevel (c j) (s j) δ ≤
      (∑ j, |c j|) + δ ^ 2 * (2⁻¹ * ∑ j, s j ^ 2 / |c j|) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => (dimerLevel_le (s j) δ (hc j)).trans_eq ?_
    have hPos : |c j| ≠ 0 := abs_ne_zero.mpr (hc j)
    field_simp
  have hElectron := mul_le_mul_of_nonneg_left hUpper (by linarith : 0 ≤ 4 * t)
  have hCost := mul_lt_mul_of_pos_left hStiff hSq
  unfold dimerRingEnergy
  simp_rw [dimerLevel_zero]
  nlinarith

/-- Pointwise lower bound for the gain of the infinite chain: on `δ ≤ x ≤ 1` the integrand
`√(sin² x + δ² cos² x) - sin x` is at least `δ² cos² 1 / (3 x)`. -/
theorem peierls_integrand_lower {δ x : ℝ} (hδ : 0 < δ) (hx : δ ≤ x) (hx1 : x ≤ 1) :
    δ ^ 2 * Real.cos 1 ^ 2 / (3 * x) ≤
      √(Real.sin x ^ 2 + δ ^ 2 * Real.cos x ^ 2) - Real.sin x := by
  have hxPos : 0 < x := hδ.trans_le hx
  have hSinLe : Real.sin x ≤ x := Real.sin_le hxPos.le
  have hSinNonneg : 0 ≤ Real.sin x :=
    Real.sin_nonneg_of_nonneg_of_le_pi hxPos.le (by linarith [Real.pi_gt_three])
  have hCosOne : 0 < Real.cos 1 := Real.cos_one_pos
  have hCos : Real.cos 1 ≤ Real.cos x :=
    Real.cos_le_cos_of_nonneg_of_le_pi hxPos.le (by linarith [Real.pi_gt_three]) hx1
  have hCosSq : Real.cos 1 ^ 2 ≤ Real.cos x ^ 2 := pow_le_pow_left₀ hCosOne.le hCos 2
  have hCosOneSq : Real.cos 1 ^ 2 ≤ 1 := by
    nlinarith [Real.sin_sq_add_cos_sq 1, sq_nonneg (Real.sin 1)]
  set g : ℝ := δ ^ 2 * Real.cos 1 ^ 2 / (3 * x) with hg
  have hgNonneg : 0 ≤ g := by positivity
  have hgMul : g * (3 * x) = δ ^ 2 * Real.cos 1 ^ 2 := by
    rw [hg]; field_simp
  have hδSq : δ ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hδ.le hx 2
  have hgLe : g ≤ x := by
    have : g * (3 * x) ≤ x * (3 * x) := by
      rw [hgMul]
      nlinarith [mul_le_mul_of_nonneg_left hCosOneSq (sq_nonneg δ), sq_nonneg x]
    exact le_of_mul_le_mul_right this (by linarith)
  have hSquare : (Real.sin x + g) ^ 2 ≤ Real.sin x ^ 2 + δ ^ 2 * Real.cos x ^ 2 := by
    have h1 : 2 * Real.sin x * g ≤ 2 * x * g := by nlinarith
    have h2 : g ^ 2 ≤ x * g := by nlinarith
    have h3 : δ ^ 2 * Real.cos 1 ^ 2 ≤ δ ^ 2 * Real.cos x ^ 2 :=
      mul_le_mul_of_nonneg_left hCosSq (sq_nonneg δ)
    nlinarith
  linarith [Real.le_sqrt_of_sq_le hSquare]

end Coelestis.SolidElectronic
