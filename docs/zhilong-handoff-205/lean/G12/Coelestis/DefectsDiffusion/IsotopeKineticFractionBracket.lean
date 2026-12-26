import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# DD-15 · The secant kinetic factor lies between the two kinetic-energy fractions

Theory: isotope effect of diffusion with an attached host mass. The jump frequency of an isotope
of mass `m` moving together with an effective host mass `M > 0` is `w = (m + M)^{-1/2}`, whose
kinetic-energy fraction is `m/(m + M)`. The finite-difference factor
`ΔK = (w_α/w_β - 1)/(√(m_β/m_α) - 1)` is the quantity called `ΔK` in `IsotopeEffect`.

Result: for `m_α < m_β` the factor lies strictly between `m_α/(m_α+M)` and `m_β/(m_β+M)`. It is
therefore never equal to the fraction of either isotope at a finite mass difference.

Proof idea: with `ρ² = m_β/m_α` and `s² = (m_β+M)/(m_α+M)` one has `1 < s < ρ` and
`(s²-1)(m_α+M) = (ρ²-1) m_α`; both inequalities reduce to the sign of `ρ - s`.
Catalogue id: DD-15. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.DefectsDiffusion

/-- Jump frequency (unit prefactor) of mass `m` moving with host mass `M`. -/
noncomputable def coupledJumpRate (M m : ℝ) : ℝ := 1 / Real.sqrt (m + M)

/-- Finite-difference kinetic factor `(w_α/w_β - 1)/(√(m_β/m_α) - 1)`. -/
noncomputable def secantKineticFactor (M mα mβ : ℝ) : ℝ :=
  (coupledJumpRate M mα / coupledJumpRate M mβ - 1) / (Real.sqrt (mβ / mα) - 1)

/-- The rate ratio is `√((m_β + M)/(m_α + M))`. -/
theorem coupledJumpRate_ratio {M mα mβ : ℝ} (hM : 0 < M) (hα : 0 < mα) (hβ : 0 < mβ) :
    coupledJumpRate M mα / coupledJumpRate M mβ = Real.sqrt ((mβ + M) / (mα + M)) := by
  have h₁ : Real.sqrt (mα + M) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have h₂ : Real.sqrt (mβ + M) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  unfold coupledJumpRate
  rw [Real.sqrt_div (by linarith : (0 : ℝ) ≤ mβ + M)]
  field_simp

/-- The secant factor is strictly between the two kinetic-energy fractions. -/
theorem secantKineticFactor_mem_Ioo {M mα mβ : ℝ} (hM : 0 < M) (hα : 0 < mα) (hlt : mα < mβ) :
    mα / (mα + M) < secantKineticFactor M mα mβ ∧
      secantKineticFactor M mα mβ < mβ / (mβ + M) := by
  have hβ : 0 < mβ := hα.trans hlt
  have hA : 0 < mα + M := by linarith
  have hB : 0 < mβ + M := by linarith
  unfold secantKineticFactor
  rw [coupledJumpRate_ratio hM hα hβ]
  have hρSq : Real.sqrt (mβ / mα) ^ 2 * mα = mβ := by
    rw [Real.sq_sqrt (div_pos hβ hα).le, div_mul_cancel₀ _ hα.ne']
  have hsSq : Real.sqrt ((mβ + M) / (mα + M)) ^ 2 * (mα + M) = mβ + M := by
    rw [Real.sq_sqrt (div_pos hB hA).le, div_mul_cancel₀ _ hA.ne']
  have hρ0 : 0 ≤ Real.sqrt (mβ / mα) := Real.sqrt_nonneg _
  have hs0 : 0 ≤ Real.sqrt ((mβ + M) / (mα + M)) := Real.sqrt_nonneg _
  have hsρ : Real.sqrt ((mβ + M) / (mα + M)) < Real.sqrt (mβ / mα) := by
    apply Real.sqrt_lt_sqrt (div_pos hB hA).le
    rw [div_lt_div_iff₀ hA hα]
    nlinarith [mul_pos hM (sub_pos.mpr hlt)]
  have hs1 : 1 < Real.sqrt ((mβ + M) / (mα + M)) := by
    rw [Real.lt_sqrt zero_le_one, one_pow, one_lt_div hA]
    linarith
  generalize Real.sqrt (mβ / mα) = ρ at *
  generalize Real.sqrt ((mβ + M) / (mα + M)) = s at *
  have hρ1 : 0 < ρ - 1 := by linarith
  have hKey : (s - 1) * (mα + M) * (s + 1) = mα * (ρ - 1) * (ρ + 1) := by
    linear_combination hsSq - hρSq
  constructor
  · rw [div_lt_div_iff₀ hA hρ1]
    have hMul : mα * (ρ - 1) * (s + 1) < (s - 1) * (mα + M) * (s + 1) := by
      rw [hKey]
      exact mul_lt_mul_of_pos_left (by linarith) (mul_pos hα hρ1)
    exact lt_of_mul_lt_mul_right hMul (by linarith)
  · rw [div_lt_div_iff₀ hρ1 hB]
    have hDiff : mβ * (ρ - 1) * (s + 1) - (s - 1) * (mβ + M) * (s + 1) =
        mα * (ρ - 1) * ((ρ - s) * (ρ * s + ρ + s)) := by
      calc mβ * (ρ - 1) * (s + 1) - (s - 1) * (mβ + M) * (s + 1)
          = ρ ^ 2 * mα * (ρ - 1) * (s + 1) - s ^ 2 * ((s - 1) * (mα + M) * (s + 1)) := by
            rw [← hsSq]
            rw [show mβ * (ρ - 1) * (s + 1) = ρ ^ 2 * mα * (ρ - 1) * (s + 1) by rw [hρSq]]
            ring
        _ = ρ ^ 2 * mα * (ρ - 1) * (s + 1) - s ^ 2 * (mα * (ρ - 1) * (ρ + 1)) := by rw [hKey]
        _ = _ := by ring
    have hPos : 0 < mα * (ρ - 1) * ((ρ - s) * (ρ * s + ρ + s)) := by
      have h1 : 0 < ρ - s := by linarith
      have h2 : 0 < ρ * s + ρ + s := by nlinarith
      positivity
    have hMul : (s - 1) * (mβ + M) * (s + 1) < mβ * (ρ - 1) * (s + 1) := by linarith
    exact lt_of_mul_lt_mul_right hMul (by linarith)

/-- The secant factor equals neither isotope's kinetic-energy fraction. -/
theorem secantKineticFactor_ne {M mα mβ : ℝ} (hM : 0 < M) (hα : 0 < mα) (hlt : mα < mβ) :
    secantKineticFactor M mα mβ ≠ mα / (mα + M) ∧
      secantKineticFactor M mα mβ ≠ mβ / (mβ + M) :=
  ⟨(secantKineticFactor_mem_Ioo hM hα hlt).1.ne', (secantKineticFactor_mem_Ioo hM hα hlt).2.ne⟩

end Coelestis.DefectsDiffusion
