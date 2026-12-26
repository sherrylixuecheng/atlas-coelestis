import OMAISommerfeldTransport
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# MR-08 · The Sommerfeld Lorenz number fails for `Σ(E) = E²` at `μ = 0`

Theory: kinetic integrals `K_k = ∫ Σ(E) (E - μ)^k (-∂f/∂E) dE` with the Fermi window of
`OMAISommerfeldTransport`.

Result: for the transport distribution `Σ(E) = E²` with `μ = 0`, which is smooth, nonnegative and of
polynomial growth but vanishes at `μ`, one has `K₁ = 0` and
`K₂ K₀⁻¹ > (π²/3) (k_B T)²` at every `T > 0`. Hence `κ/(σT)` is strictly above the Sommerfeld value
at every temperature and the low-temperature limit cannot hold without `Σ(μ) > 0`.

Proof idea: `K₀ = (k_B T)² M₂`, `K₂ = (k_B T)⁴ M₄` with window moments `M₂ = π²/3`, `M₀ = 1`, and
`M₄ - M₂² = ∫ (x² - π²/3)² w dx > 0`. The exact value `M₄ = 7π⁴/15` is not needed.
Integrability uses `x⁴ w(x) ≤ 744/(1 + x²)`.
Catalogue id: MR-08. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

open MeasureTheory OMAI.PhyslibBridge.Sommerfeld

namespace Coelestis.MaterialsResponse

private theorem fermiWindow_pos (x : ℝ) : 0 < fermiWindow x := by
  unfold fermiWindow
  positivity

private theorem fermiWindow_continuous : Continuous fermiWindow := by
  unfold fermiWindow
  exact Real.continuous_exp.div (by fun_prop) fun x => by positivity

private theorem fourth_moment_bound_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    x ^ 4 * fermiWindow x * (1 + x ^ 2) ≤ 744 := by
  have hExp := Real.exp_pos x
  have h₄ : x ^ 4 ≤ 24 * Real.exp x := by
    have h := Real.pow_div_factorial_le_exp hx 4
    norm_num [Nat.factorial] at h
    linarith
  have h₆ : x ^ 6 ≤ 720 * Real.exp x := by
    have h := Real.pow_div_factorial_le_exp hx 6
    norm_num [Nat.factorial] at h
    linarith
  have hWindow : fermiWindow x * Real.exp x ≤ 1 := by
    unfold fermiWindow
    rw [div_mul_eq_mul_div, div_le_one (by positivity)]
    nlinarith
  calc x ^ 4 * fermiWindow x * (1 + x ^ 2) = fermiWindow x * (x ^ 4 + x ^ 6) := by ring
    _ ≤ fermiWindow x * (744 * Real.exp x) :=
        mul_le_mul_of_nonneg_left (by linarith) (fermiWindow_pos x).le
    _ = 744 * (fermiWindow x * Real.exp x) := by ring
    _ ≤ 744 := by linarith

private theorem fourth_moment_bound (x : ℝ) :
    x ^ 4 * fermiWindow x ≤ 744 * (1 + x ^ 2)⁻¹ := by
  have hDen : 0 < 1 + x ^ 2 := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ hDen]
  rcases le_total 0 x with hx | hx
  · exact fourth_moment_bound_of_nonneg hx
  · have h := fourth_moment_bound_of_nonneg (x := -x) (by linarith)
    rw [fermiWindow_neg, Even.neg_pow (by decide : Even 4), neg_sq] at h
    exact h

/-- The fourth moment of the Fermi window is finite. -/
theorem integrable_fourth_mul_fermiWindow :
    Integrable (fun x : ℝ => x ^ 4 * fermiWindow x) := by
  apply (integrable_inv_one_add_sq.const_mul 744).mono'
    (((continuous_id.pow 4).mul fermiWindow_continuous).aestronglyMeasurable)
  apply ae_of_all
  intro x
  have hNonneg : 0 ≤ x ^ 4 * fermiWindow x := mul_nonneg (by positivity) (fermiWindow_pos x).le
  change ‖x ^ 4 * fermiWindow x‖ ≤ 744 * (1 + x ^ 2)⁻¹
  rw [Real.norm_eq_abs, abs_of_nonneg hNonneg]
  exact fourth_moment_bound x

/-- The window has variance: `(π²/3)² < ∫ x⁴ w(x) dx`. -/
theorem sq_second_moment_lt_fourth_moment :
    (Real.pi ^ 2 / 3) ^ 2 < ∫ x : ℝ, x ^ 4 * fermiWindow x := by
  have hInt₀ : Integrable fermiWindow := by
    apply Integrable.of_integral_ne_zero
    rw [integral_fermiWindow]
    exact one_ne_zero
  have hInt₂ : Integrable (fun x : ℝ => x ^ 2 * fermiWindow x) := by
    apply Integrable.of_integral_ne_zero
    rw [integral_sq_mul_fermiWindow]
    positivity
  have hInt₄ := integrable_fourth_mul_fermiWindow
  have hExpand : ∀ x : ℝ, (x ^ 2 - Real.pi ^ 2 / 3) ^ 2 * fermiWindow x =
      x ^ 4 * fermiWindow x - 2 * (Real.pi ^ 2 / 3) * (x ^ 2 * fermiWindow x) +
        (Real.pi ^ 2 / 3) ^ 2 * fermiWindow x := fun x => by ring
  have hIntSq : Integrable (fun x : ℝ => (x ^ 2 - Real.pi ^ 2 / 3) ^ 2 * fermiWindow x) := by
    simp_rw [hExpand]
    exact (hInt₄.sub (hInt₂.const_mul _)).add (hInt₀.const_mul _)
  have hPos : 0 < ∫ x : ℝ, (x ^ 2 - Real.pi ^ 2 / 3) ^ 2 * fermiWindow x := by
    apply integral_pos_of_integrable_nonneg_ne_zero (x := 0) _ hIntSq
      (fun x => mul_nonneg (sq_nonneg _) (fermiWindow_pos x).le)
    · have hπ := Real.pi_pos
      have : 0 < ((0 : ℝ) ^ 2 - Real.pi ^ 2 / 3) ^ 2 * fermiWindow 0 := by
        apply mul_pos _ (fermiWindow_pos 0)
        rw [show ((0 : ℝ) ^ 2 - Real.pi ^ 2 / 3) ^ 2 = (Real.pi ^ 2 / 3) ^ 2 by ring]
        positivity
      exact this.ne'
    · exact (by fun_prop : Continuous fun x : ℝ => (x ^ 2 - Real.pi ^ 2 / 3) ^ 2).mul
        fermiWindow_continuous
  have hValue : (∫ x : ℝ, (x ^ 2 - Real.pi ^ 2 / 3) ^ 2 * fermiWindow x) =
      (∫ x : ℝ, x ^ 4 * fermiWindow x) - (Real.pi ^ 2 / 3) ^ 2 := by
    simp_rw [hExpand]
    rw [integral_add (hInt₄.sub (hInt₂.const_mul _)) (hInt₀.const_mul _),
      integral_sub hInt₄ (hInt₂.const_mul _), integral_const_mul, integral_const_mul,
      integral_sq_mul_fermiWindow, integral_fermiWindow]
    ring
  rw [hValue] at hPos
  linarith

/-- Kinetic integral of the quadratic transport distribution `Σ(E) = E²` at `μ = 0`. -/
noncomputable def quadraticKineticIntegral (kT : ℝ) (k : ℕ) : ℝ :=
  ∫ E : ℝ, E ^ 2 * E ^ k * (fermiWindow (E / kT) / kT)

/-- Scaling: `K_k = (k_B T)^{k+2} ∫ x^{k+2} w(x) dx`. -/
theorem quadraticKineticIntegral_eq {kT : ℝ} (hkT : 0 < kT) (k : ℕ) :
    quadraticKineticIntegral kT k = kT ^ (k + 2) * ∫ x : ℝ, x ^ (k + 2) * fermiWindow x := by
  have hNe : kT ≠ 0 := hkT.ne'
  have hPoint : ∀ E : ℝ, E ^ 2 * E ^ k * (fermiWindow (E / kT) / kT) =
      (kT ^ (k + 2) / kT) * ((E / kT) ^ (k + 2) * fermiWindow (E / kT)) := fun E => by
    rw [div_pow, ← pow_add, add_comm 2 k]
    field_simp
  unfold quadraticKineticIntegral
  simp_rw [hPoint]
  rw [integral_const_mul, Measure.integral_comp_div (fun x => x ^ (k + 2) * fermiWindow x),
    abs_of_pos hkT, smul_eq_mul]
  field_simp

/-- **Counterexample.** For `Σ(E) = E²`, `μ = 0`: `K₀ > 0`, `K₁ = 0` and
`K₂/K₀ > (π²/3)(k_B T)²` at every temperature. -/
theorem quadraticTransport_lorenz_gt {kT : ℝ} (hkT : 0 < kT) :
    0 < quadraticKineticIntegral kT 0 ∧ quadraticKineticIntegral kT 1 = 0 ∧
      Real.pi ^ 2 / 3 * kT ^ 2 <
        (quadraticKineticIntegral kT 2 -
          quadraticKineticIntegral kT 1 ^ 2 / quadraticKineticIntegral kT 0) /
            quadraticKineticIntegral kT 0 := by
  have hZero : quadraticKineticIntegral kT 0 = kT ^ 2 * (Real.pi ^ 2 / 3) := by
    rw [quadraticKineticIntegral_eq hkT 0]
    change kT ^ 2 * (∫ x : ℝ, x ^ 2 * fermiWindow x) = _
    rw [integral_sq_mul_fermiWindow]
  have hOne : quadraticKineticIntegral kT 1 = 0 := by
    rw [quadraticKineticIntegral_eq hkT 1]
    change kT ^ 3 * (∫ x : ℝ, x ^ 3 * fermiWindow x) = 0
    have h := integral_neg_eq_self (fun x : ℝ => x ^ 3 * fermiWindow x) volume
    simp only [fermiWindow_neg, Odd.neg_pow (by decide : Odd 3), neg_mul, integral_neg] at h
    have hVanish : (∫ x : ℝ, x ^ 3 * fermiWindow x) = 0 := by linarith
    rw [hVanish, mul_zero]
  have hTwo : quadraticKineticIntegral kT 2 = kT ^ 4 * ∫ x : ℝ, x ^ 4 * fermiWindow x :=
    quadraticKineticIntegral_eq hkT 2
  have hπ := Real.pi_pos
  have hK₀ : 0 < quadraticKineticIntegral kT 0 := by
    rw [hZero]
    positivity
  refine ⟨hK₀, hOne, ?_⟩
  rw [lt_div_iff₀ hK₀, hOne, hTwo, hZero, zero_pow two_ne_zero, zero_div, sub_zero]
  have hMoment := mul_lt_mul_of_pos_left sq_second_moment_lt_fourth_moment (pow_pos hkT 4)
  calc Real.pi ^ 2 / 3 * kT ^ 2 * (kT ^ 2 * (Real.pi ^ 2 / 3)) =
      kT ^ 4 * (Real.pi ^ 2 / 3) ^ 2 := by ring
    _ < _ := hMoment

end Coelestis.MaterialsResponse
