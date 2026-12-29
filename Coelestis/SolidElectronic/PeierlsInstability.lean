import Mathlib.Analysis.Real.Pi.Bounds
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

Proof by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.SolidElectronic

/-- Occupied-level magnitude in units of `2 t`, from the cosine and sine of the half wave number. -/
noncomputable def dimerLevel (c s δ : ℝ) : ℝ := √(c ^ 2 + δ ^ 2 * s ^ 2)

/-- Energy of a ring with levels indexed by `ι`: spin-doubled electrons plus elastic cost. -/
noncomputable def dimerRingEnergy {ι : Type*} [Fintype ι] (c s : ι → ℝ) (t K δ : ℝ) : ℝ :=
  -(4 * t) * ∑ j, dimerLevel (c j) (s j) δ + K * δ ^ 2

/-- A level at the gap centre makes the undimerized ring unstable for every stiffness. -/
theorem dimerRing_unstable {ι : Type*} [Fintype ι] {c s : ι → ℝ} {t K δ : ℝ} (ht : 0 < t)
    (j₀ : ι) (hc : c j₀ = 0) (hs : s j₀ ^ 2 = 1) (hδ : 0 < δ) (hSmall : K * δ < 4 * t) :
    dimerRingEnergy c s t K δ < dimerRingEnergy c s t K 0 := by
  classical
  let gain (j : ι) := dimerLevel (c j) (s j) δ - dimerLevel (c j) (s j) 0
  have hg (j : ι) : 0 ≤ gain j := by
    apply sub_nonneg.mpr
    unfold dimerLevel
    apply Real.sqrt_le_sqrt
    simp only [zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero]
    exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg δ) (sq_nonneg (s j)))
  have hz : gain j₀ = δ := by
    simp [gain, dimerLevel, hc, hs, Real.sqrt_sq_eq_abs, abs_of_pos hδ]
  have hSum : δ ≤ ∑ j, gain j := by
    simpa only [hz] using Finset.single_le_sum (fun j _ => hg j) (Finset.mem_univ j₀)
  have hGain : 4 * t * δ ≤ 4 * t * (∑ j, gain j) :=
    mul_le_mul_of_nonneg_left hSum (by positivity)
  have hCost := mul_lt_mul_of_pos_right hSmall hδ
  simp only [gain, Finset.sum_sub_distrib] at hGain
  unfold dimerRingEnergy
  nlinarith only [hGain, hCost]

/-- If every level is away from the gap centre and the lattice is stiff enough, the undimerized
ring is the strict minimum. -/
theorem dimerRing_stable {ι : Type*} [Fintype ι] {c s : ι → ℝ} {t K δ : ℝ} (ht : 0 < t)
    (hc : ∀ j, c j ≠ 0) (hStiff : 2 * t * ∑ j, s j ^ 2 / |c j| < K) (hδ : δ ≠ 0) :
    dimerRingEnergy c s t K 0 < dimerRingEnergy c s t K δ := by
  let gain (j : ι) := dimerLevel (c j) (s j) δ - dimerLevel (c j) (s j) 0
  have hPoint (j : ι) : gain j ≤ (δ ^ 2 / 2) * (s j ^ 2 / |c j|) := by
    let a := |c j|
    let b := δ ^ 2 * s j ^ 2
    have ha : 0 < a := abs_pos.mpr (hc j)
    have hb : 0 ≤ b := by dsimp [b]; positivity
    have hS : 0 ≤ a + b / (2 * a) := add_nonneg ha.le (div_nonneg hb (by positivity))
    have hSquare : a ^ 2 + b ≤ (a + b / (2 * a)) ^ 2 := by
      have h := sq_nonneg (b / (2 * a))
      have hCancel : 2 * a * (b / (2 * a)) = b := by field_simp [ha.ne']
      nlinarith only [h, hCancel]
    have hRoot : √(a ^ 2 + b) ≤ a + b / (2 * a) := by
      simpa [Real.sqrt_sq_eq_abs, abs_of_nonneg hS] using Real.sqrt_le_sqrt hSquare
    unfold gain dimerLevel
    simp only [zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero, Real.sqrt_sq_eq_abs]
    have hAbsSq : a ^ 2 = c j ^ 2 := sq_abs _
    rw [hAbsSq] at hRoot
    calc
      _ ≤ b / (2 * a) := sub_le_iff_le_add.mpr (by simpa [add_comm, a, b] using hRoot)
      _ = _ := by dsimp [a, b]; ring
  have hSum := Finset.sum_le_sum (s := (Finset.univ : Finset ι)) (fun j _ => hPoint j)
  rw [← Finset.mul_sum] at hSum
  have hGain := mul_le_mul_of_nonneg_left hSum (show 0 ≤ 4 * t by positivity)
  have hCost := mul_lt_mul_of_pos_right hStiff (sq_pos_of_ne_zero hδ)
  simp only [gain, Finset.sum_sub_distrib] at hGain
  unfold dimerRingEnergy
  nlinarith only [hGain, hCost]

/-- Pointwise lower bound for the gain of the infinite chain: on `δ ≤ x ≤ 1` the integrand
`√(sin² x + δ² cos² x) - sin x` is at least `δ² cos² 1 / (3 x)`. -/
theorem peierls_integrand_lower {δ x : ℝ} (hδ : 0 < δ) (hx : δ ≤ x) (hx1 : x ≤ 1) :
    δ ^ 2 * Real.cos 1 ^ 2 / (3 * x) ≤
      √(Real.sin x ^ 2 + δ ^ 2 * Real.cos x ^ 2) - Real.sin x := by
  have hx0 := hδ.trans_le hx
  have hOnePi : (1 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hSin0 : 0 ≤ Real.sin x :=
    Real.sin_nonneg_of_nonneg_of_le_pi hx0.le (by linarith)
  have hSin : Real.sin x ≤ x := Real.sin_le hx0.le
  have hCos0 : 0 ≤ Real.cos 1 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hOnePi⟩).le
  have hCos : Real.cos 1 ≤ Real.cos x :=
    Real.cos_le_cos_of_nonneg_of_le_pi hx0.le (by linarith) hx1
  let b := δ ^ 2 * Real.cos x ^ 2
  let r := √(Real.sin x ^ 2 + b)
  have hb : 0 ≤ b := mul_nonneg (sq_nonneg δ) (sq_nonneg _)
  have hr2 : r ^ 2 = Real.sin x ^ 2 + b := Real.sq_sqrt (by positivity)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hCosSq : Real.cos x ^ 2 ≤ 1 := by
    linarith [Real.sin_sq_add_cos_sq x, sq_nonneg (Real.sin x)]
  have hbnd : b ≤ x ^ 2 := by
    calc
      b ≤ δ ^ 2 * 1 := mul_le_mul_of_nonneg_left hCosSq (sq_nonneg _)
      _ ≤ _ := by rw [mul_one]; gcongr
  have hr : r ≤ 2 * x := by
    apply (sq_le_sq₀ hr0 (by positivity)).mp
    rw [hr2]
    have hs : Real.sin x ^ 2 ≤ x ^ 2 := by gcongr
    nlinarith only [hs, hbnd, sq_nonneg x]
  have hGain : 0 ≤ r - Real.sin x := by
    apply sub_nonneg.mpr
    apply (sq_le_sq₀ hSin0 hr0).mp
    rw [hr2]
    linarith
  have hCore : b = (r - Real.sin x) * (r + Real.sin x) := by
    nlinarith only [hr2]
  have hBottom : δ ^ 2 * Real.cos 1 ^ 2 ≤ b := by
    dsimp [b]
    gcongr
  apply (div_le_iff₀ (show 0 < 3 * x by positivity)).mpr
  change _ ≤ (r - Real.sin x) * (3 * x)
  rw [hCore] at hBottom
  exact hBottom.trans (mul_le_mul_of_nonneg_left (by linarith) hGain)

end Coelestis.SolidElectronic
