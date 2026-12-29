import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic

/-!
# EC-09 · Marcus–Hush–Chidsey rates with an energy-dependent density of states

**Theory.** In thermal units `x` is the electron energy from the Fermi level, `lam` the
reorganisation energy, `η` the cathodic overpotential and `ρ x` the density of states times
coupling. Reduction uses the occupied fraction `1/(1+eˣ)` and the Marcus factor with barrier
`(x - lam + η)²/(4 lam)`. Oxidation uses the empty fraction `eˣ/(1+eˣ)` and the reverse barrier
`(x + lam + η)²/(4 lam)`.

**Results.** Detailed balance holds for every `ρ`, with no parity condition. The shortcut
"oxidation is the reduction formula at `-η`" (used in EC-25 for constant `ρ`) replaces `ρ` by its
reflection. It fails for `ρ x = 1 + eˣ`, whose reduction rate does not depend on `η`.
With different prefactors the balance point moves to `log (Aox / Ared)`.

**Proof sketch.** The ratio of the two integrands is `exp η` pointwise; the reflection identity
is the substitution `x ↦ -x`; the counterexample is a Gaussian integral.

**Not covered.** The microscopic origin of the integrands, multi-step mechanisms.
Catalogue id: EC-09 (extension). Proof by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.Electrochemistry

open Real MeasureTheory

/-- Reduction integral with density of states `ρ`. -/
noncomputable def mhcReductionDOS (ρ : ℝ → ℝ) (lam η : ℝ) : ℝ :=
  ∫ x : ℝ, ρ x * (exp (-(x - lam + η) ^ 2 / (4 * lam)) / (1 + exp x))

/-- Oxidation integral with the same density of states `ρ`. -/
noncomputable def mhcOxidationDOS (ρ : ℝ → ℝ) (lam η : ℝ) : ℝ :=
  ∫ x : ℝ, ρ x * (exp (-(x + lam + η) ^ 2 / (4 * lam)) * (exp x / (1 + exp x)))

/-- Detailed balance for an arbitrary density of states. -/
theorem mhcDOS_detailed_balance (ρ : ℝ → ℝ) {lam : ℝ} (hLam : 0 < lam) (η : ℝ) :
    mhcReductionDOS ρ lam η = exp η * mhcOxidationDOS ρ lam η := by
  unfold mhcReductionDOS mhcOxidationDOS
  rw [← MeasureTheory.integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  have h : -(x - lam + η) ^ 2 / (4 * lam) = η + -(x + lam + η) ^ 2 / (4 * lam) + x := by
    field_simp [hLam.ne'] <;> ring
  rw [h, Real.exp_add, Real.exp_add]
  ring

/-- Oxidation is the reduction formula at `-η` with the reflected density of states. -/
theorem mhcDOS_oxidation_reflection (ρ : ℝ → ℝ) (lam η : ℝ) :
    mhcOxidationDOS ρ lam η = mhcReductionDOS (fun x => ρ (-x)) lam (-η) := by
  unfold mhcOxidationDOS mhcReductionDOS
  let f (x : ℝ) := ρ x * (exp (-(x + lam + η) ^ 2 / (4 * lam)) * (exp x / (1 + exp x)))
  change (∫ x, f x) = _
  rw [← integral_neg_eq_self f volume]
  apply integral_congr_ae
  filter_upwards [] with x
  change f (-x) = _
  have hSquare : (-x + lam + η) ^ 2 = (x - lam + -η) ^ 2 := by ring
  have hExp : exp (-x) / (1 + exp (-x)) = 1 / (1 + exp x) := by
    have hx := exp_pos x
    rw [Real.exp_neg]
    field_simp [hx.ne', (add_pos zero_lt_one hx).ne'] <;> ring
  rw [show f (-x) = ρ (-x) * (exp (-(-x + lam + η) ^ 2 / (4 * lam)) *
      (exp (-x) / (1 + exp (-x)))) from rfl, hSquare, hExp]
  ring

/-- Different prefactors only shift the overpotential of zero net current. -/
theorem mhcDOS_balance_point (ρ : ℝ → ℝ) {lam Ared Aox : ℝ} (hLam : 0 < lam)
    (hRed : 0 < Ared) (hOx : 0 < Aox) (η : ℝ) (hRate : mhcOxidationDOS ρ lam η ≠ 0) :
    Ared * mhcReductionDOS ρ lam η = Aox * mhcOxidationDOS ρ lam η ↔ η = log (Aox / Ared) := by
  rw [mhcDOS_detailed_balance ρ hLam η, ← mul_assoc, mul_left_inj' hRate]
  have hTarget : 0 < Aox / Ared := div_pos hOx hRed
  constructor
  · intro h
    apply Real.exp_injective
    rw [Real.exp_log hTarget]
    exact (eq_div_iff hRed.ne').mpr (by simpa [mul_comm] using h)
  · intro h
    rw [h, Real.exp_log hTarget]
    field_simp [hRed.ne']

/-- For `ρ x = 1 + eˣ` the Fermi factor cancels and the reduction rate is a constant. -/
theorem mhcReductionDOS_one_add_exp {lam : ℝ} (hLam : 0 < lam) (η : ℝ) :
    mhcReductionDOS (fun x => 1 + exp x) lam η = √(4 * π * lam) := by
  let f (x : ℝ) := exp (-(1 / (4 * lam)) * x ^ 2)
  have hEq (x : ℝ) : (1 + exp x) * (exp (-(x - lam + η) ^ 2 / (4 * lam)) / (1 + exp x)) =
      f (x + (η - lam)) := by
    have hNe := (add_pos zero_lt_one (exp_pos x)).ne'
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hNe]
    unfold f
    congr 1
    ring
  unfold mhcReductionDOS
  simp_rw [hEq]
  rw [integral_add_right_eq_self f (η - lam)]
  unfold f
  rw [integral_gaussian]
  congr 1
  field_simp [hLam.ne'] <;> ring

/-- The `η ↦ -η` shortcut for the oxidation rate fails for a general density of states. -/
theorem mhcDOS_shortcut_fails :
    ¬ ∀ ρ : ℝ → ℝ, (∀ x, 0 < ρ x) → ∀ lam η : ℝ, 0 < lam →
      mhcReductionDOS ρ lam η = exp η * mhcReductionDOS ρ lam (-η) := by
  intro h
  have hBad := h (fun x => 1 + exp x) (fun x => add_pos zero_lt_one (exp_pos _)) 1 1 (by norm_num)
  rw [mhcReductionDOS_one_add_exp (by norm_num), mhcReductionDOS_one_add_exp (by norm_num)] at hBad
  have hStrict := mul_lt_mul_of_pos_right
    (Real.one_lt_exp_iff.mpr (show (0 : ℝ) < 1 by norm_num))
    (Real.sqrt_pos.mpr (show 0 < 4 * π * 1 by positivity))
  exact (ne_of_lt (by simpa only [one_mul] using hStrict)) hBad

end Coelestis.Electrochemistry
