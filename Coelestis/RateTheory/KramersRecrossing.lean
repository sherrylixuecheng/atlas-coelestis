import Coelestis.RateTheory.KramersEscape
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# RT-05 (counterexample draft) · Transition-state theory is exact in Kramers' model only without
friction

**Theory and setting.** The Kramers spatial-diffusion model of RT-08: barrier frequency `ω_b > 0`,
friction `γ ≥ 0`, transmission factor `κ = λ/ω_b` with `λ = √((γ/2)² + ω_b²) − γ/2`
(`kramersReactiveFrequency`), and thermal one-way rate `kramersThermalRate`.

**Result.** `κ < 1` if and only if `γ > 0`, and then the escape rate lies strictly below the thermal
one-way rate. So the statement “the transition-state rate is exact” fails for every positive
friction
in this model, and holds at `γ = 0`.

**Proof sketch.** `λ` is the positive root of `λ (λ + γ) = ω_b²`. If `γ > 0` then `λ² < ω_b²`. If
`γ = 0` then `λ = ω_b`.

**Scope.** `κ` is the model transmission factor by definition; its derivation from the Langevin
dynamics is not part of this file.

Catalogue id: RT-05. Proof by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.RateTheory

/-- The Kramers transmission factor is below one exactly when the friction is positive. -/
theorem kramersTransmission_lt_one_iff (ωBarrier γ : ℝ) (hBarrier : 0 < ωBarrier)
    (hFriction : 0 ≤ γ) :
    kramersReactiveFrequency ωBarrier γ / ωBarrier < 1 ↔ 0 < γ := by
  let reactive := kramersReactiveFrequency ωBarrier γ
  have hRoot : 0 < reactive ∧ reactive * (reactive + γ) = ωBarrier ^ 2 :=
    (kramersReactiveFrequency_iff ωBarrier γ reactive hBarrier hFriction).mpr rfl
  change reactive / ωBarrier < 1 ↔ 0 < γ
  rw [div_lt_one hBarrier]
  constructor
  · intro h
    by_contra! hγ
    have hz : γ = 0 := le_antisymm hγ hFriction
    rw [hz, add_zero] at hRoot
    have hp := mul_pos (sub_pos.mpr h) (add_pos hBarrier hRoot.1)
    nlinarith only [hp, hRoot.2]
  · intro hγ
    by_contra! h
    have hp := mul_pos hRoot.1 hγ
    have hq := mul_nonneg (sub_nonneg.mpr h) (add_pos hRoot.1 hBarrier).le
    nlinarith only [hp, hq, hRoot.2]

/-- With positive friction the Kramers escape rate is strictly below the thermal one-way rate. -/
theorem kramersEscapeRate_lt_thermal (ωWell ωBarrier γ β ΔU : ℝ) (hWell : 0 < ωWell)
    (hBarrier : 0 < ωBarrier) (hFriction : 0 < γ) :
    kramersEscapeRate ωWell ωBarrier γ β ΔU < kramersThermalRate ωWell β ΔU := by
  have hFactor :=
    (kramersTransmission_lt_one_iff ωBarrier γ hBarrier hFriction.le).mpr hFriction
  have hThermal : 0 < kramersThermalRate ωWell β ΔU :=
    mul_pos (div_pos hWell (mul_pos (by norm_num) Real.pi_pos)) (Real.exp_pos _)
  unfold kramersEscapeRate
  simpa using mul_lt_mul_of_pos_right hFactor hThermal

end Coelestis.RateTheory
