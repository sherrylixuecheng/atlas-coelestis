import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
# Isotropy about two centres gives homogeneity (AC-09)

The Robertson–Walker statements in the catalogue assume the full Killing algebra. For a scalar
field on a flat spatial slice, homogeneity need not be assumed: a function that depends only on
the distance to `p` and only on the distance to `q ≠ p` is constant, once the space contains a
direction orthogonal to `q - p` (dimension at least two). No continuity is used.
Neither input can be dropped: isotropy about one centre allows any function of the distance, and
in dimension one `cos (π x)` is symmetric about `0` and `1`.

Setting: a real inner product space; isotropy about a point is invariance on its spheres.
Proof sketch: spheres about `p` of radii `ρ` and `ρ'` with `|ρ - ρ'| ≤ 2 ‖q - p‖` contain points at
the same distance from `q`; radii are then joined in finitely many steps.
Not covered: metrics (as opposed to scalars), curved slices, and the spacetime theorem.
Catalogue id: AC-09. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

open scoped InnerProductSpace

namespace Coelestis.Astrophysics

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem norm_sq_combination {e w : E} (he : ‖e‖ = 1) (hw : ‖w‖ = 1)
    (hOrth : ⟪e, w⟫_ℝ = 0) (α β : ℝ) : ‖α • e + β • w‖ ^ 2 = α ^ 2 + β ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, he, hw, real_inner_smul_left,
    real_inner_smul_right, hOrth, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs]
  ring

private theorem radial_step {f : E → X} {p e w : E} {d : ℝ} (hd : 0 < d)
    (he : ‖e‖ = 1) (hw : ‖w‖ = 1) (hOrth : ⟪e, w⟫_ℝ = 0)
    (hFirst : ∀ x y, ‖x - p‖ = ‖y - p‖ → f x = f y)
    (hSecond : ∀ x y, ‖x - (p + d • e)‖ = ‖y - (p + d • e)‖ → f x = f y)
    {ρ ρ' : ℝ} (hρ : 0 ≤ ρ) (hOrder : ρ ≤ ρ') (hClose : ρ' - ρ ≤ 2 * d) :
    f (p + ρ • w) = f (p + ρ' • w) := by
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (ρ' - ρ) / (2 * d) := ⟨_, rfl⟩
  have hTwo : 0 < 2 * d := by linarith
  have ht0 : 0 ≤ t := by
    rw [ht]
    exact div_nonneg (by linarith) hTwo.le
  have ht1 : t ≤ 1 := by
    rw [ht, div_le_one hTwo]
    exact hClose
  have hGap : ρ' - ρ = 2 * d * t := by
    rw [ht]
    field_simp
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = √(1 - t ^ 2) := ⟨_, rfl⟩
  have hcSq : c ^ 2 = 1 - t ^ 2 := by
    rw [hc]
    exact Real.sq_sqrt (by nlinarith)
  have hRadius (σ s : ℝ) (hσ : 0 ≤ σ) (hs : s ^ 2 = t ^ 2) :
      ‖(p + ((σ * s) • e + (σ * c) • w)) - p‖ = ‖(p + σ • w) - p‖ := by
    rw [add_sub_cancel_left, add_sub_cancel_left, norm_smul, hw, mul_one, Real.norm_eq_abs,
      abs_of_nonneg hσ]
    have hSq : ‖(σ * s) • e + (σ * c) • w‖ ^ 2 = σ ^ 2 := by
      rw [norm_sq_combination he hw hOrth]
      calc (σ * s) ^ 2 + (σ * c) ^ 2 = σ ^ 2 * (s ^ 2 + c ^ 2) := by ring
        _ = σ ^ 2 := by rw [hs, hcSq]; ring
    exact (pow_left_inj₀ (norm_nonneg _) hσ two_ne_zero).mp hSq
  have hDistance (σ s : ℝ) :
      ‖(p + ((σ * s) • e + (σ * c) • w)) - (p + d • e)‖ ^ 2 =
        (σ * s - d) ^ 2 + (σ * c) ^ 2 := by
    have hVector : (p + ((σ * s) • e + (σ * c) • w)) - (p + d • e) =
        (σ * s - d) • e + (σ * c) • w := by
      rw [sub_smul]
      abel
    rw [hVector, norm_sq_combination he hw hOrth]
  have hSame : ‖(p + ((ρ * (-t)) • e + (ρ * c) • w)) - (p + d • e)‖ =
      ‖(p + ((ρ' * t) • e + (ρ' * c) • w)) - (p + d • e)‖ := by
    apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp
    rw [hDistance, hDistance]
    have h₁ : (ρ * (-t) - d) ^ 2 + (ρ * c) ^ 2 = ρ ^ 2 + 2 * d * t * ρ + d ^ 2 := by
      calc _ = ρ ^ 2 * (t ^ 2 + c ^ 2) + 2 * d * t * ρ + d ^ 2 := by ring
        _ = _ := by rw [hcSq]; ring
    have h₂ : (ρ' * t - d) ^ 2 + (ρ' * c) ^ 2 = ρ' ^ 2 - 2 * d * t * ρ' + d ^ 2 := by
      calc _ = ρ' ^ 2 * (t ^ 2 + c ^ 2) - 2 * d * t * ρ' + d ^ 2 := by ring
        _ = _ := by rw [hcSq]; ring
    rw [h₁, h₂, ← hGap]
    ring
  calc f (p + ρ • w) = f (p + ((ρ * (-t)) • e + (ρ * c) • w)) :=
        (hFirst _ _ (hRadius ρ (-t) hρ (by ring))).symm
    _ = f (p + ((ρ' * t) • e + (ρ' * c) • w)) := hSecond _ _ hSame
    _ = f (p + ρ' • w) := hFirst _ _ (hRadius ρ' t (hρ.trans hOrder) rfl)

/-- A function radial about two distinct points is constant if some unit vector is orthogonal
to the line through them. -/
theorem constant_of_radial_about_two_points {f : E → X} {p q w : E} (hCentres : p ≠ q)
    (hUnit : ‖w‖ = 1) (hOrth : ⟪q - p, w⟫_ℝ = 0)
    (hFirst : ∀ x y, ‖x - p‖ = ‖y - p‖ → f x = f y)
    (hSecond : ∀ x y, ‖x - q‖ = ‖y - q‖ → f x = f y) (x y : E) : f x = f y := by
  obtain ⟨d, hdDef⟩ : ∃ d : ℝ, d = ‖q - p‖ := ⟨_, rfl⟩
  have hd : 0 < d := by
    rw [hdDef]
    exact norm_pos_iff.mpr (sub_ne_zero.mpr hCentres.symm)
  have he : ‖(d⁻¹ : ℝ) • (q - p)‖ = 1 := by
    rw [norm_smul, ← hdDef, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd)]
    exact inv_mul_cancel₀ hd.ne'
  have heOrth : ⟪(d⁻¹ : ℝ) • (q - p), w⟫_ℝ = 0 := by
    rw [real_inner_smul_left, hOrth, mul_zero]
  have hq : p + d • ((d⁻¹ : ℝ) • (q - p)) = q := by
    rw [smul_smul, mul_inv_cancel₀ hd.ne', one_smul]
    abel
  have hSecond' : ∀ a b, ‖a - (p + d • ((d⁻¹ : ℝ) • (q - p)))‖ =
      ‖b - (p + d • ((d⁻¹ : ℝ) • (q - p)))‖ → f a = f b := by
    rw [hq]
    exact hSecond
  have hCentre (z : E) : f z = f (p + (0 : ℝ) • w) := by
    obtain ⟨N, hN⟩ := exists_nat_gt (‖z - p‖ / (2 * d))
    have hTwo : 0 < 2 * d := by linarith
    have hNPos : (0 : ℝ) < N := (div_nonneg (norm_nonneg _) hTwo.le).trans_lt hN
    obtain ⟨δ, hδDef⟩ : ∃ δ : ℝ, δ = ‖z - p‖ / N := ⟨_, rfl⟩
    have hδ : 0 ≤ δ := by
      rw [hδDef]
      exact div_nonneg (norm_nonneg _) hNPos.le
    have hδClose : δ ≤ 2 * d := by
      rw [hδDef, div_le_iff₀ hNPos]
      rw [div_lt_iff₀ hTwo] at hN
      linarith
    have hChain (k : ℕ) : f (p + ((k : ℝ) * δ) • w) = f (p + (0 : ℝ) • w) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [← ih]
        refine (radial_step hd he hUnit heOrth hFirst hSecond'
          (mul_nonneg (Nat.cast_nonneg k) hδ) ?_ ?_).symm
        · push_cast
          linarith
        · push_cast
          linarith
    have hTotal : (N : ℝ) * δ = ‖z - p‖ := by
      rw [hδDef]
      field_simp
    rw [← hChain N, hTotal]
    apply hFirst
    rw [add_sub_cancel_left, norm_smul, hUnit, mul_one, norm_norm]
  rw [hCentre x, hCentre y]

/-- On a line the conclusion fails: `cos (π x)` is symmetric about `0` and about `1`. -/
theorem two_centres_insufficient_on_line :
    ∃ f : ℝ → ℝ, (∀ x y, ‖x - 0‖ = ‖y - 0‖ → f x = f y) ∧
      (∀ x y, ‖x - 1‖ = ‖y - 1‖ → f x = f y) ∧ f 0 ≠ f 1 := by
  refine ⟨fun x => Real.cos (Real.pi * x), ?_, ?_, ?_⟩
  · intro x y h
    simp only [sub_zero, Real.norm_eq_abs] at h
    rcases abs_eq_abs.mp h with h | h
    · rw [h]
    · change Real.cos (Real.pi * x) = Real.cos (Real.pi * y)
      rw [h, mul_neg, Real.cos_neg]
  · intro x y h
    simp only [Real.norm_eq_abs] at h
    change Real.cos (Real.pi * x) = Real.cos (Real.pi * y)
    rcases abs_eq_abs.mp h with h | h
    · rw [show x = y by linarith]
    · rw [show Real.pi * x = 2 * Real.pi - Real.pi * y by
        rw [show x = 2 - y by linarith]; ring, Real.cos_two_pi_sub]
  · norm_num

end Coelestis.Astrophysics
