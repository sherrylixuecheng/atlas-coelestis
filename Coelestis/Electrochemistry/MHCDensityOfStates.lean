import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Basic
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
Catalogue id: EC-09 (extension). Draft author: Claude Opus 5.6. Unbuilt.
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
  rw [← integral_const_mul]
  congr 1
  funext x
  have hExp : exp (-(x - lam + η) ^ 2 / (4 * lam)) =
      exp η * (exp (-(x + lam + η) ^ 2 / (4 * lam)) * exp x) := by
    rw [← exp_add, ← exp_add]
    congr 1
    have hLam0 : lam ≠ 0 := hLam.ne'
    field_simp
    ring
  rw [hExp]
  ring

/-- Oxidation is the reduction formula at `-η` with the reflected density of states. -/
theorem mhcDOS_oxidation_reflection (ρ : ℝ → ℝ) (lam η : ℝ) :
    mhcOxidationDOS ρ lam η = mhcReductionDOS (fun x => ρ (-x)) lam (-η) := by
  unfold mhcReductionDOS mhcOxidationDOS
  rw [← integral_neg_eq_self
    (fun x : ℝ => ρ x * (exp (-(x + lam + η) ^ 2 / (4 * lam)) * (exp x / (1 + exp x))))]
  congr 1
  funext x
  have hSq : -(-x + lam + η) ^ 2 / (4 * lam) = -(x - lam + -η) ^ 2 / (4 * lam) := by
    congr 1
    ring
  have hFermi : exp (-x) / (1 + exp (-x)) = 1 / (1 + exp x) := by
    have hPos : 0 < exp x := exp_pos x
    have hDen : (1 : ℝ) + exp x ≠ 0 := by positivity
    have hDen' : (1 : ℝ) + (exp x)⁻¹ ≠ 0 := by positivity
    rw [exp_neg, div_eq_div_iff hDen' hDen]
    field_simp
    ring
  show ρ (-x) * (exp (-(-x + lam + η) ^ 2 / (4 * lam)) * (exp (-x) / (1 + exp (-x)))) =
    ρ (-x) * (exp (-(x - lam + -η) ^ 2 / (4 * lam)) / (1 + exp x))
  rw [hSq, hFermi]
  ring

/-- Different prefactors only shift the overpotential of zero net current. -/
theorem mhcDOS_balance_point (ρ : ℝ → ℝ) {lam Ared Aox : ℝ} (hLam : 0 < lam)
    (hRed : 0 < Ared) (hOx : 0 < Aox) (η : ℝ) (hRate : mhcOxidationDOS ρ lam η ≠ 0) :
    Ared * mhcReductionDOS ρ lam η = Aox * mhcOxidationDOS ρ lam η ↔ η = log (Aox / Ared) := by
  rw [mhcDOS_detailed_balance ρ hLam η, ← mul_assoc]
  constructor
  · intro h
    have h1 : Ared * exp η = Aox := mul_right_cancel₀ hRate h
    have h2 : Aox / Ared = exp η := by
      rw [← h1]
      field_simp
    rw [h2, log_exp]
  · intro h
    rw [h, exp_log (div_pos hOx hRed), mul_div_cancel₀ _ hRed.ne']

/-- For `ρ x = 1 + eˣ` the Fermi factor cancels and the reduction rate is a constant. -/
theorem mhcReductionDOS_one_add_exp {lam : ℝ} (hLam : 0 < lam) (η : ℝ) :
    mhcReductionDOS (fun x => 1 + exp x) lam η = √(4 * π * lam) := by
  unfold mhcReductionDOS
  have hFun : (fun x : ℝ => (1 + exp x) *
      (exp (-(x - lam + η) ^ 2 / (4 * lam)) / (1 + exp x))) =
      fun x : ℝ => (fun y : ℝ => exp (-(1 / (4 * lam)) * y ^ 2)) (x + (η - lam)) := by
    funext x
    have hDen : (1 : ℝ) + exp x ≠ 0 := by positivity
    rw [mul_div_cancel₀ _ hDen]
    show exp (-(x - lam + η) ^ 2 / (4 * lam)) =
      exp (-(1 / (4 * lam)) * (x + (η - lam)) ^ 2)
    congr 1
    ring
  rw [hFun, integral_add_right_eq_self (fun y : ℝ => exp (-(1 / (4 * lam)) * y ^ 2)) (η - lam),
    integral_gaussian]
  congr 1
  field_simp

/-- The `η ↦ -η` shortcut for the oxidation rate fails for a general density of states. -/
theorem mhcDOS_shortcut_fails :
    ¬ ∀ ρ : ℝ → ℝ, (∀ x, 0 < ρ x) → ∀ lam η : ℝ, 0 < lam →
      mhcReductionDOS ρ lam η = exp η * mhcReductionDOS ρ lam (-η) := by
  intro h
  have h1 := h (fun x => 1 + exp x) (fun x => by positivity) 1 1 one_pos
  rw [mhcReductionDOS_one_add_exp one_pos, mhcReductionDOS_one_add_exp one_pos] at h1
  have hS : 0 < √(4 * π * 1) := sqrt_pos.mpr (by positivity)
  have hE : 1 < exp (1 : ℝ) := one_lt_exp_iff.mpr one_pos
  nlinarith

end Coelestis.Electrochemistry
