import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.Matrix.Notation
import CoelestisShared.RealElementary

/-!
# SR-11 · Thomas–Wigner rotation from two perpendicular boosts (proof)

Proofs of the statements in `CoelestisStatements/SpecialRelativity/ThomasWigner.lean`, under the
same names. Catalogue id SR-11 (propositions SR-11.1 … SR-11.3).

**Proof sketch.** Every Lorentz factor satisfies `γ > 0` and `γ² (1 - w²) = 1`; each matrix identity
is checked entry by entry, clearing denominators with `field_simp` and closing the polynomial
identity with `linear_combination` of these relations.
* *Composite velocity:* `1 - v₁² - v₂²/γ₁² = (1 - v₁²)(1 - v₂²)`, so the square root factorises and
  the Lorentz factor of `(v₁, v₂ / γ₁)` is `γ₁ γ₂`.
* *Decomposition:* `c = (γ₁ + γ₂)/(1 + γ₁γ₂)` and `s = γ₁γ₂v₁v₂/(1 + γ₁γ₂)` satisfy `c² + s² = 1`
  (because `γᵢ²vᵢ² = γᵢ² - 1`), so an angle with that cosine and sine exists (`± arccos c`); then
  the nine entries of `B(v₂ŷ) B(v₁x̂)` and `R(θ) B(v₁, v₂/γ₁)` agree.
* *Uniqueness:* the time row of `R(θ) B(w)` is the time row of `B(w)`, `(γ_w, -γ_w w)`; comparing
  with the time row `(γ₁γ₂, -γ₁γ₂v₁, -γ₂v₂)` of the product gives `w = (v₁, v₂/γ₁)`. Since
  `B(w) B(-w) = 1`, `R(θ)` equals the rotation of the decomposition, so `cos θ` and `sin θ` agree.
* *Trivial rotation:* `R(θ) = 1` forces `sin θ = 0`, i.e. `v₁ v₂ = 0`; conversely `v₁ v₂ = 0` gives
  `sin θ = 0`, and `cos θ > 0` then gives `cos θ = 1`.
-/

namespace Coelestis.SpecialRelativity

open Matrix

/-- Lorentz factor of the plane velocity `(wx, wy)` (units `c = 1`):
`γ = 1 / √(1 - (wx² + wy²))`. -/
noncomputable def planeGamma (wx wy : ℝ) : ℝ := 1 / Real.sqrt (1 - (wx ^ 2 + wy ^ 2))

/-- Boost with velocity `v` along `x` in 1+2 dimensions, coordinates `(t, x, y)`, with the
passive sign convention `t' = γ (t - v x)`, `x' = γ (x - v t)`, `y' = y`. -/
noncomputable def planeBoostX (v : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![planeGamma v 0, -planeGamma v 0 * v, 0;
     -planeGamma v 0 * v, planeGamma v 0, 0;
     0, 0, 1]

/-- Boost with velocity `v` along `y` in 1+2 dimensions, coordinates `(t, x, y)`:
`t' = γ (t - v y)`, `x' = x`, `y' = γ (y - v t)`. -/
noncomputable def planeBoostY (v : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![planeGamma 0 v, 0, -planeGamma 0 v * v;
     0, 1, 0;
     -planeGamma 0 v * v, 0, planeGamma 0 v]

/-- Pure boost (rotation-free, symmetric) with plane velocity `w = (wx, wy)` and
`γ = planeGamma wx wy`: time row and column `(γ, -γ w)`, spatial block
`δᵢⱼ + γ² wᵢ wⱼ / (1 + γ)`. Since
`γ² w² = γ² - 1`, this is the usual `δᵢⱼ + (γ - 1) wᵢ wⱼ / w²`, written without dividing by `w²`. -/
noncomputable def planeBoost (wx wy : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![planeGamma wx wy, -planeGamma wx wy * wx, -planeGamma wx wy * wy;
     -planeGamma wx wy * wx, 1 + planeGamma wx wy ^ 2 * wx ^ 2 / (1 + planeGamma wx wy),
       planeGamma wx wy ^ 2 * wx * wy / (1 + planeGamma wx wy);
     -planeGamma wx wy * wy, planeGamma wx wy ^ 2 * wx * wy / (1 + planeGamma wx wy),
       1 + planeGamma wx wy ^ 2 * wy ^ 2 / (1 + planeGamma wx wy)]

/-- Spatial rotation by the angle `θ` in the `(x, y)` plane, acting trivially on `t`. -/
noncomputable def planeRotation (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0;
     0, Real.cos θ, -Real.sin θ;
     0, Real.sin θ, Real.cos θ]

/-- The Minkowski metric `diag(1, -1, -1)` in 1+2 dimensions. -/
def minkowski3 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, -1, -1]

lemma thomasWigner_gamma_facts {wx wy : ℝ} (hw : wx ^ 2 + wy ^ 2 < 1) :
    0 < planeGamma wx wy ∧ planeGamma wx wy ^ 2 * (1 - (wx ^ 2 + wy ^ 2)) = 1 := by
  have hpos : 0 < 1 - (wx ^ 2 + wy ^ 2) := by linarith
  have hs := Real.sqrt_pos.mpr hpos
  refine ⟨by unfold planeGamma; positivity, ?_⟩
  unfold planeGamma
  rw [div_pow, Real.sq_sqrt hpos.le]
  field_simp

/-- **SR-11 · The pure boost is a Lorentz transformation.** For `|w| < 1`,
`B(w)ᵀ η B(w) = η`. -/
theorem planeBoost_isLorentz {wx wy : ℝ} (hw : wx ^ 2 + wy ^ 2 < 1) :
    (planeBoost wx wy)ᵀ * minkowski3 * planeBoost wx wy = minkowski3 := by
  obtain ⟨hg, hrel⟩ := thomasWigner_gamma_facts hw
  set g := planeGamma wx wy with hgdef
  have hg1 : (1 + g) ≠ 0 := by positivity
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [planeBoost, minkowski3, Matrix.mul_apply, Fin.sum_univ_three, ← hgdef] <;>
    field_simp
  · linear_combination (1) * hrel
  · linear_combination (-g*wx) * hrel
  · linear_combination (-g*wy) * hrel
  · linear_combination (-g*wx) * hrel
  · linear_combination (g^2*wx^2) * hrel
  · linear_combination (g^2*wx*wy) * hrel
  · linear_combination (-g*wy) * hrel
  · linear_combination (g^2*wx*wy) * hrel
  · linear_combination (g^2*wy^2) * hrel

/-- **SR-11 · Axis boosts are pure boosts.** For `|v| < 1`, the pure boost with velocity `v x̂` is
`planeBoostX v` and the one with velocity `v ŷ` is `planeBoostY v`. -/
theorem planeBoost_axes {v : ℝ} (hv : |v| < 1) :
    planeBoost v 0 = planeBoostX v ∧ planeBoost 0 v = planeBoostY v := by
  have hv2 := CoelestisShared.RealElementary.sq_lt_one_of_abs_lt hv
  obtain ⟨ha, hrela⟩ := thomasWigner_gamma_facts (wx := v) (wy := 0) (by simpa using hv2)
  obtain ⟨hb, hrelb⟩ := thomasWigner_gamma_facts (wx := 0) (wy := v) (by simpa using hv2)
  set a := planeGamma v 0 with hadef
  set b := planeGamma 0 v with hbdef
  have ha1 : (1 + a) ≠ 0 := by positivity
  have hb1 : (1 + b) ≠ 0 := by positivity
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [planeBoost, planeBoostX, ← hadef]; field_simp
    linear_combination (-1) * hrela
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [planeBoost, planeBoostY, ← hbdef]; field_simp
    linear_combination (-1) * hrelb

private theorem planeBoost_mul_neg {wx wy : ℝ} (hw : wx ^ 2 + wy ^ 2 < 1) :
    planeBoost wx wy * planeBoost (-wx) (-wy) = 1 := by
  obtain ⟨hg, hrel⟩ := thomasWigner_gamma_facts hw
  have hneg : planeGamma (-wx) (-wy) = planeGamma wx wy := by simp [planeGamma]
  set g := planeGamma wx wy with hgdef
  have hg1 : (1 + g) ≠ 0 := by positivity
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [planeBoost, Matrix.mul_apply, Fin.sum_univ_three, hneg, ← hgdef] <;>
    field_simp
  · linear_combination (1) * hrel
  · linear_combination (g*wx) * hrel
  · linear_combination (g*wy) * hrel
  · linear_combination (-g*wx) * hrel
  · linear_combination (-g^2*wx^2) * hrel
  · linear_combination (-g^2*wx*wy) * hrel
  · linear_combination (-g*wy) * hrel
  · linear_combination (-g^2*wx*wy) * hrel
  · linear_combination (-g^2*wy^2) * hrel

private theorem exists_angle {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) :
    ∃ θ : ℝ, Real.cos θ = c ∧ Real.sin θ = s := by
  have hc : c ^ 2 ≤ 1 := by nlinarith
  have hc1 : -1 ≤ c ∧ c ≤ 1 := abs_le.mp (abs_le_one_iff_mul_self_le_one.mpr (by nlinarith))
  have hsq : Real.sqrt (1 - c ^ 2) = |s| := by
    rw [show 1 - c ^ 2 = s ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  rcases le_total 0 s with hs | hs
  · exact ⟨Real.arccos c, Real.cos_arccos hc1.1 hc1.2,
      by rw [Real.sin_arccos, hsq, abs_of_nonneg hs]⟩
  · exact ⟨-Real.arccos c, by rw [Real.cos_neg, Real.cos_arccos hc1.1 hc1.2],
      by rw [Real.sin_neg, Real.sin_arccos, hsq, abs_of_nonpos hs, neg_neg]⟩

/-- **SR-11 · Composite velocity.** For `|v₁|, |v₂| < 1`, the velocity `w = (v₁, v₂ / γ₁)` of the
pure-boost factor is below light speed, and its Lorentz factor is `γ₁ γ₂`. -/
theorem thomasWigner_composite_velocity {v₁ v₂ : ℝ} (hv₁ : |v₁| < 1) (hv₂ : |v₂| < 1) :
    v₁ ^ 2 + (v₂ / planeGamma v₁ 0) ^ 2 < 1 ∧
      planeGamma v₁ (v₂ / planeGamma v₁ 0) = planeGamma v₁ 0 * planeGamma 0 v₂ := by
  have h1 := CoelestisShared.RealElementary.sq_lt_one_of_abs_lt hv₁
  have h2 := CoelestisShared.RealElementary.sq_lt_one_of_abs_lt hv₂
  obtain ⟨ha, hrela⟩ := thomasWigner_gamma_facts (wx := v₁) (wy := 0) (by simpa using h1)
  set a := planeGamma v₁ 0 with hadef
  have key : 1 - (v₁ ^ 2 + (v₂ / a) ^ 2) = (1 - (v₁ ^ 2 + 0 ^ 2)) * (1 - (0 ^ 2 + v₂ ^ 2)) := by
    field_simp
    linear_combination (v₂^2) * hrela
  have hpos1 : 0 < 1 - (v₁ ^ 2 + 0 ^ 2) := by simp; linarith
  have hpos2 : 0 < 1 - (0 ^ 2 + v₂ ^ 2) := by simp; linarith
  refine ⟨by nlinarith [mul_pos hpos1 hpos2], ?_⟩
  show 1 / Real.sqrt (1 - (v₁ ^ 2 + (v₂ / a) ^ 2)) = a * planeGamma 0 v₂
  rw [key, Real.sqrt_mul hpos1.le, hadef, planeGamma, planeGamma]
  field_simp

/-- **SR-11.1 · Thomas–Wigner decomposition of two perpendicular boosts.** For `|v₁|, |v₂| < 1`,
the boost `v₁` along `x` followed by the boost `v₂` along `y` is a pure boost with velocity
`(v₁, v₂ / γ₁)` followed by a spatial rotation through `θ`, where
`cos θ = (γ₁ + γ₂) / (1 + γ₁ γ₂)` and `sin θ = γ₁ γ₂ v₁ v₂ / (1 + γ₁ γ₂)`. -/
theorem thomasWigner_decomposition {v₁ v₂ : ℝ} (hv₁ : |v₁| < 1) (hv₂ : |v₂| < 1) :
    ∃ θ : ℝ,
      Real.cos θ = (planeGamma v₁ 0 + planeGamma 0 v₂) / (1 + planeGamma v₁ 0 * planeGamma 0 v₂) ∧
      Real.sin θ =
        planeGamma v₁ 0 * planeGamma 0 v₂ * v₁ * v₂ / (1 + planeGamma v₁ 0 * planeGamma 0 v₂) ∧
      planeBoostY v₂ * planeBoostX v₁ = planeRotation θ * planeBoost v₁ (v₂ / planeGamma v₁ 0) := by
  have hcomp := (thomasWigner_composite_velocity hv₁ hv₂).2
  obtain ⟨ha, hrela⟩ := thomasWigner_gamma_facts (wx := v₁) (wy := 0) (by simpa using CoelestisShared.RealElementary.sq_lt_one_of_abs_lt hv₁)
  obtain ⟨hb, hrelb⟩ := thomasWigner_gamma_facts (wx := 0) (wy := v₂) (by simpa using CoelestisShared.RealElementary.sq_lt_one_of_abs_lt hv₂)
  set a := planeGamma v₁ 0 with hadef
  set b := planeGamma 0 v₂ with hbdef
  simp only [zero_pow two_ne_zero, add_zero, zero_add] at hrela hrelb
  have hab1 : 1 + a * b ≠ 0 := by positivity
  obtain ⟨θ, hcos, hsin⟩ := exists_angle (c := (a + b) / (1 + a * b))
    (s := a * b * v₁ * v₂ / (1 + a * b)) (by
      field_simp
      linear_combination (-b^2*v₂^2) * hrela + (1 - a^2) * hrelb)
  refine ⟨θ, hcos, hsin, ?_⟩
  have ha0 : a ≠ 0 := ha.ne'
  have hab0 : 1 + a * b ≠ 0 := hab1
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [planeBoost, planeBoostX, planeBoostY, planeRotation, Matrix.mul_apply,
      Fin.sum_univ_three, hcomp, hcos, hsin, ← hadef, ← hbdef] <;>
    field_simp
  · linear_combination (v₁) * hrelb
  · linear_combination (-b^2*(-a + b*v₂^2 - b)) * hrela + (-b*(a - 1)*(a + 1)) * hrelb
  · linear_combination (-a*b*v₁*v₂) * hrelb
  · linear_combination (-b*v₂) * hrela
  · linear_combination (b^2*v₁*v₂) * hrela
  · linear_combination (b^3*v₂^2) * hrela + (a*(a*b + 1)) * hrelb

/-- **SR-11.2 · Uniqueness of the decomposition.** If the same product of perpendicular boosts is
written as `R(θ) B(w)` with any angle `θ` and any velocity `|w| < 1`, then `w = (v₁, v₂ / γ₁)` and
`θ` has the cosine and sine of SR-11.1. -/
theorem thomasWigner_unique {v₁ v₂ wx wy θ : ℝ} (hv₁ : |v₁| < 1) (hv₂ : |v₂| < 1)
    (hw : wx ^ 2 + wy ^ 2 < 1)
    (hdecomp : planeBoostY v₂ * planeBoostX v₁ = planeRotation θ * planeBoost wx wy) :
    wx = v₁ ∧ wy = v₂ / planeGamma v₁ 0 ∧
      Real.cos θ = (planeGamma v₁ 0 + planeGamma 0 v₂) / (1 + planeGamma v₁ 0 * planeGamma 0 v₂) ∧
      Real.sin θ =
        planeGamma v₁ 0 * planeGamma 0 v₂ * v₁ * v₂ / (1 + planeGamma v₁ 0 * planeGamma 0 v₂) := by
  obtain ⟨θ', hcos, hsin, hdecomp'⟩ := thomasWigner_decomposition hv₁ hv₂
  obtain ⟨ha, -⟩ := thomasWigner_gamma_facts (wx := v₁) (wy := 0) (by simpa using CoelestisShared.RealElementary.sq_lt_one_of_abs_lt hv₁)
  obtain ⟨hg, -⟩ := thomasWigner_gamma_facts hw
  have e00 := congrFun (congrFun hdecomp 0) 0
  have e01 := congrFun (congrFun hdecomp 0) 1
  have e02 := congrFun (congrFun hdecomp 0) 2
  simp [planeBoost, planeBoostX, planeBoostY, planeRotation, Matrix.mul_apply,
    Fin.sum_univ_three] at e00 e01 e02
  obtain ⟨hb, -⟩ := thomasWigner_gamma_facts (wx := 0) (wy := v₂) (by simpa using CoelestisShared.RealElementary.sq_lt_one_of_abs_lt hv₂)
  have hab := (mul_pos hb ha).ne'
  have hwx : wx = v₁ := by
    apply mul_left_cancel₀ hab
    linear_combination -e01 + wx * e00
  have hwy : wy = v₂ / planeGamma v₁ 0 := by
    rw [eq_div_iff ha.ne']
    apply mul_left_cancel₀ hb.ne'
    linear_combination -e02 + wy * e00
  have hinv := planeBoost_mul_neg hw
  rw [hwx, hwy] at hinv hdecomp
  have hrot : planeRotation θ = planeRotation θ' := by
    calc planeRotation θ
        = planeRotation θ * planeBoost v₁ (v₂ / planeGamma v₁ 0) *
            planeBoost (-v₁) (-(v₂ / planeGamma v₁ 0)) := by
          rw [Matrix.mul_assoc, hinv, Matrix.mul_one]
      _ = planeRotation θ' * planeBoost v₁ (v₂ / planeGamma v₁ 0) *
            planeBoost (-v₁) (-(v₂ / planeGamma v₁ 0)) := by rw [← hdecomp, hdecomp']
      _ = planeRotation θ' := by rw [Matrix.mul_assoc, hinv, Matrix.mul_one]
  have r11 := congrFun (congrFun hrot 1) 1
  have r21 := congrFun (congrFun hrot 2) 1
  simp [planeRotation] at r11 r21
  exact ⟨hwx, hwy, r11.trans hcos, r21.trans hsin⟩

/-- **SR-11.3 · No rotation exactly for collinear boosts.** In any such decomposition the
Thomas–Wigner rotation is the identity if and only if `v₁ v₂ = 0`. -/
theorem thomasWigner_rotation_eq_one_iff {v₁ v₂ wx wy θ : ℝ} (hv₁ : |v₁| < 1) (hv₂ : |v₂| < 1)
    (hw : wx ^ 2 + wy ^ 2 < 1)
    (hdecomp : planeBoostY v₂ * planeBoostX v₁ = planeRotation θ * planeBoost wx wy) :
    planeRotation θ = 1 ↔ v₁ * v₂ = 0 := by
  obtain ⟨-, -, hcos, hsin⟩ := thomasWigner_unique hv₁ hv₂ hw hdecomp
  obtain ⟨ha, -⟩ := thomasWigner_gamma_facts (wx := v₁) (wy := 0) (by simpa using CoelestisShared.RealElementary.sq_lt_one_of_abs_lt hv₁)
  obtain ⟨hb, -⟩ := thomasWigner_gamma_facts (wx := 0) (wy := v₂) (by simpa using CoelestisShared.RealElementary.sq_lt_one_of_abs_lt hv₂)
  have hab : 0 < 1 + planeGamma v₁ 0 * planeGamma 0 v₂ := by positivity
  constructor
  · intro h1
    have r21 := congrFun (congrFun h1 2) 1
    simp [planeRotation] at r21
    rw [r21, eq_comm, div_eq_zero_iff, or_iff_left hab.ne', mul_assoc,
      mul_eq_zero, or_iff_right (mul_pos ha hb).ne'] at hsin
    exact hsin
  · intro h0
    have hs : Real.sin θ = 0 := by
      rw [hsin, mul_assoc, h0, mul_zero, zero_div]
    have hc : Real.cos θ = 1 := by
      have hsq := Real.sin_sq_add_cos_sq θ
      rw [hs] at hsq
      have hcpos : 0 < Real.cos θ := by rw [hcos]; positivity
      nlinarith
    ext i j; fin_cases i <;> fin_cases j <;> simp [planeRotation, hs, hc]

end Coelestis.SpecialRelativity
