import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Order.Field

/-!
# MK-47 · Cahn solute drag: maximum drag force and the critical mobility product

**Theory.** Cahn (1962) interpolated the impurity-drag force on a moving grain boundary between
the low-velocity (linear) and high-velocity (`1/v`) limits as

  `P(v) = α v / (1 + β² v²)`,

with a low-velocity drag coefficient `α > 0` and a constant `β > 0`. The drag is maximal at
`v = 1/β`, with maximum value `α / (2β)`, and this maximiser is unique
(`soluteDrag_le`, `soluteDrag_eq_max_iff`).

With an intrinsic boundary mobility `M > 0`, the driving force needed to move the boundary at
velocity `v` is `F(v) = v / M + P(v)`. This force–velocity relation is strictly increasing on
`v ≥ 0` iff `α M ≤ 8` (`drivingForce_strictMonoOn_iff`). For `α M > 8` it is not monotone and
some driving force is balanced by two different velocities (`drivingForce_multivalued`): the
velocity is a multivalued function of the force and the boundary can jump between a slow
(solute-loaded) and a fast (breakaway) branch.

**Setting and assumptions.** Steady state, one boundary, the drag law is Cahn's interpolation
formula taken as given (not derived from the solute diffusion profile); `α, β, M > 0` are
explicit hypotheses.

**Version.** Cahn's interpolation formula `αv/(1 + β²v²)` with an additive intrinsic drag `v/M`.

**Not covered.** The derivation of `α` and `β` from the solute–boundary interaction energy and
the transboundary diffusivity, Lücke–Detert and Lücke–Stüwe models, the exact (non-interpolated)
Cahn drag integral, hysteresis dynamics and stability of the branches, and the solute-dependence
of the critical temperature.

**Proof sketch.** `1 + β²v² − 2βv = (βv − 1)²`. For the monotonicity criterion, with `a = βv₀`,
`b = βv₁`, the sign of `F(v₁) − F(v₀)` is that of `(1 + a²)(1 + b²) + α M (1 − ab)`, and
`(1 + a²)(1 + b²) + 8 (1 − ab) = (ab − 3)² + (a − b)²`. For `α M > 8` take `a = √3` and
`b = √3 + (α M − 8)/4`; the intermediate value theorem then gives a second velocity.

Catalogue id: unassigned (new). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Microstructure

/-- Cahn's solute-drag force `P(v) = α v / (1 + β² v²)`. -/
noncomputable def soluteDrag (α β v : ℝ) : ℝ := α * v / (1 + β ^ 2 * v ^ 2)

/-- Driving force `F(v) = v / M + P(v)` that moves a boundary of intrinsic mobility `M` at
velocity `v` against solute drag. -/
noncomputable def drivingForce (M α β v : ℝ) : ℝ := v / M + soluteDrag α β v

/-- The solute drag never exceeds `α / (2β)`. -/
theorem soluteDrag_le {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (v : ℝ) :
    soluteDrag α β v ≤ α / (2 * β) := by
  have hden : 0 < 1 + β ^ 2 * v ^ 2 := by positivity
  rw [soluteDrag, div_le_div_iff₀ hden (by positivity)]
  nlinarith [mul_nonneg hα (sq_nonneg (β * v - 1))]

/-- The maximum `α / (2β)` is attained at `v = 1/β`. -/
theorem soluteDrag_inv {α β : ℝ} (hβ : 0 < β) : soluteDrag α β (1 / β) = α / (2 * β) := by
  have : β ≠ 0 := hβ.ne'
  rw [soluteDrag]
  field_simp
  ring

/-- **Unique maximiser.** For `α > 0` the drag equals its maximum `α / (2β)` only at `v = 1/β`. -/
theorem soluteDrag_eq_max_iff {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (v : ℝ) :
    soluteDrag α β v = α / (2 * β) ↔ v = 1 / β := by
  constructor
  · intro h
    have hden : 0 < 1 + β ^ 2 * v ^ 2 := by positivity
    rw [soluteDrag, div_eq_div_iff hden.ne' (by positivity)] at h
    have h2 : α * (β * v - 1) ^ 2 = 0 := by linarith
    have h3 : β * v - 1 = 0 := by
      rcases mul_eq_zero.mp h2 with h4 | h4
      · exact absurd h4 hα.ne'
      · exact pow_eq_zero_iff (two_ne_zero) |>.mp h4
    field_simp
    linarith
  · rintro rfl; exact soluteDrag_inv hβ

/-- `1/β` maximises the drag over all velocities. -/
theorem soluteDrag_isMaxOn {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) :
    IsMaxOn (soluteDrag α β) Set.univ (1 / β) := fun v _ => by
  show soluteDrag α β v ≤ soluteDrag α β (1 / β)
  rw [soluteDrag_inv hβ]
  exact soluteDrag_le hα hβ v

private lemma drivingForce_sub {M α β : ℝ} (hM : M ≠ 0) (v₀ v₁ : ℝ) :
    drivingForce M α β v₁ - drivingForce M α β v₀ =
      (v₁ - v₀) * ((1 + β ^ 2 * v₀ ^ 2) * (1 + β ^ 2 * v₁ ^ 2) + α * M * (1 - β ^ 2 * v₀ * v₁)) /
        (M * ((1 + β ^ 2 * v₀ ^ 2) * (1 + β ^ 2 * v₁ ^ 2))) := by
  have h0 : 1 + β ^ 2 * v₀ ^ 2 ≠ 0 := by positivity
  have h1 : 1 + β ^ 2 * v₁ ^ 2 ≠ 0 := by positivity
  rw [eq_div_iff (by positivity)]
  simp only [drivingForce, soluteDrag]
  field_simp
  ring

/-- For `α M > 8` there are velocities `0 < v₀ < v₁` with `F(v₁) < F(v₀)`. -/
private lemma drivingForce_decrease {M α β : ℝ} (hM : 0 < M) (hβ : 0 < β) (hcrit : 8 < α * M) :
    ∃ v₀ v₁ : ℝ, 0 < v₀ ∧ v₀ < v₁ ∧ drivingForce M α β v₁ < drivingForce M α β v₀ := by
  set d := (α * M - 8) / 4 with hd
  have hdpos : 0 < d := by rw [hd]; linarith
  have s3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have s3pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨Real.sqrt 3 / β, (Real.sqrt 3 + d) / β, by positivity, ?_, ?_⟩
  · exact div_lt_div_of_pos_right (by linarith) hβ
  · rw [← sub_neg, drivingForce_sub hM.ne']
    apply div_neg_of_neg_of_pos _ (by positivity)
    apply mul_neg_of_pos_of_neg
    · rw [← sub_div]; exact div_pos (by linarith) hβ
    · have e1 : β ^ 2 * (Real.sqrt 3 / β) ^ 2 = 3 := by field_simp; rw [s3]
      have e2 : β ^ 2 * ((Real.sqrt 3 + d) / β) ^ 2 = (Real.sqrt 3 + d) ^ 2 := by field_simp
      have e3 : β ^ 2 * (Real.sqrt 3 / β) * ((Real.sqrt 3 + d) / β) = 3 + Real.sqrt 3 * d := by
        field_simp; rw [mul_add, ← pow_two, s3]
      rw [e1, e2, e3]
      have hK : α * M = 4 * d + 8 := by rw [hd]; ring
      rw [hK]
      nlinarith [mul_pos s3pos hdpos, mul_pos hdpos hdpos]

/-- **Critical mobility product.** The force–velocity relation `F(v) = v/M + P(v)` is strictly
increasing on `v ≥ 0` iff `α M ≤ 8`. -/
theorem drivingForce_strictMonoOn_iff {M α β : ℝ} (hM : 0 < M) (hα : 0 ≤ α) (hβ : 0 < β) :
    StrictMonoOn (drivingForce M α β) (Set.Ici 0) ↔ α * M ≤ 8 := by
  constructor
  · intro hmono
    by_contra hcrit
    push Not at hcrit
    obtain ⟨v₀, v₁, h0, h01, hlt⟩ := drivingForce_decrease (α := α) hM hβ hcrit
    have := hmono (Set.mem_Ici.mpr h0.le) (Set.mem_Ici.mpr (h0.trans h01).le) h01
    linarith
  · intro hcrit v₀ h0 v₁ h1 h01
    rw [Set.mem_Ici] at h0 h1
    rw [← sub_pos, drivingForce_sub hM.ne']
    apply div_pos _ (by positivity)
    apply mul_pos (by linarith)
    set a := β * v₀
    set b := β * v₁
    have hab : a < b := mul_lt_mul_of_pos_left h01 hβ
    have e : (1 + β ^ 2 * v₀ ^ 2) * (1 + β ^ 2 * v₁ ^ 2) + α * M * (1 - β ^ 2 * v₀ * v₁) =
        (1 + a ^ 2) * (1 + b ^ 2) + α * M * (1 - a * b) := by simp only [a, b]; ring
    rw [e]
    have ha : 0 ≤ a := mul_nonneg hβ.le h0
    have hb : 0 ≤ b := mul_nonneg hβ.le h1
    have hαM : 0 ≤ α * M := mul_nonneg hα hM.le
    rcases le_or_gt (a * b) 1 with hs | hs
    · nlinarith [mul_nonneg hαM (sub_nonneg.mpr hs), sq_nonneg a, sq_nonneg b,
        mul_nonneg (sq_nonneg a) (sq_nonneg b)]
    · have key : 0 < (1 + a ^ 2) * (1 + b ^ 2) + 8 * (1 - a * b) := by
        have : (1 + a ^ 2) * (1 + b ^ 2) + 8 * (1 - a * b) = (a * b - 3) ^ 2 + (a - b) ^ 2 := by
          ring
        rw [this]
        have : 0 < (a - b) ^ 2 := by nlinarith
        nlinarith [sq_nonneg (a * b - 3)]
      nlinarith [mul_le_mul_of_nonneg_right hcrit (le_of_lt (sub_pos.mpr hs))]

/-- **Multivalued velocity.** For `α M > 8` some driving force `F` is balanced by two different
positive velocities. -/
theorem drivingForce_multivalued {M α β : ℝ} (hM : 0 < M) (hα : 0 ≤ α) (hβ : 0 < β)
    (hcrit : 8 < α * M) :
    ∃ F v₀ v₂ : ℝ, 0 < v₀ ∧ v₀ < v₂ ∧ drivingForce M α β v₀ = F ∧ drivingForce M α β v₂ = F := by
  obtain ⟨v₀, v₁, h0, h01, hlt⟩ := drivingForce_decrease (α := α) hM hβ hcrit
  have hcont : Continuous (drivingForce M α β) := by
    have e : drivingForce M α β = fun v => v / M + α * v / (1 + β ^ 2 * v ^ 2) := rfl
    rw [e]
    exact (continuous_id.div_const M).add ((continuous_const.mul continuous_id).div
      (continuous_const.add (continuous_const.mul (continuous_id.pow 2)))
      fun v => (by positivity : (0 : ℝ) < 1 + β ^ 2 * v ^ 2).ne')
  have hP : ∀ v, 0 ≤ v → 0 ≤ soluteDrag α β v := fun v hv => by
    unfold soluteDrag; positivity
  set V := M * drivingForce M α β v₀ + v₁
  have hF0 : 0 ≤ drivingForce M α β v₀ := by
    unfold drivingForce; have := hP v₀ h0.le; positivity
  have hV1 : v₁ ≤ V := by
    have : 0 ≤ M * drivingForce M α β v₀ := mul_nonneg hM.le hF0
    simp only [V]; linarith
  have hFV : drivingForce M α β v₀ ≤ drivingForce M α β V := by
    have hV0 : 0 ≤ V := le_trans (h0.trans h01).le hV1
    have hPV := hP V hV0
    have hVM : V / M = drivingForce M α β v₀ + v₁ / M := by
      simp only [V]; field_simp
    have : 0 ≤ v₁ / M := div_nonneg (h0.trans h01).le hM.le
    show drivingForce M α β v₀ ≤ V / M + soluteDrag α β V
    linarith
  obtain ⟨v₂, hv₂, hFv₂⟩ := intermediate_value_Icc hV1 hcont.continuousOn
    ⟨hlt.le, hFV⟩
  exact ⟨_, v₀, v₂, h0, h01.trans_le hv₂.1, rfl, hFv₂⟩

end Coelestis.Microstructure
