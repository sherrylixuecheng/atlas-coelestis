import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# EG-08 · Logarithmic CO₂ radiative-forcing law (proof)

Proofs of the statements in `CoelestisStatements/Environmental/LogCO2Forcing.lean`, under the same
names. The logarithmic law `ΔF = α ln (C / C₀)` (Myhre et al. 1998 fit) and the linear response
`ΔT = λ ΔF` are hypotheses; only their algebraic consequences are proved.

Proof sketch: `ln (k C / C₀) - ln (C / C₀) = ln k` (`Real.log_mul`, `Real.log_div` for positive
arguments); `ln (2ⁿ C₀ / C₀) = ln 2ⁿ = n ln 2` (`Real.log_pow`); multiply by `λ` for the warming.
Only Mathlib is used.

Catalogue id EG-08 (propositions EG-08.1–EG-08.3).
-/

namespace Coelestis.Environmental

/-- **EG-08.1 (equal ratios give equal forcing increments).** Under the logarithmic forcing law,
multiplying any positive mixing ratio `C` by a factor `k > 0` adds the forcing `α ln k`, independent
of the starting value `C`; in particular the increment from `C` to `k C` equals that from `C'` to
`k C'`. -/
theorem co2Forcing_ratio_increment {F : ℝ → ℝ} {α C₀ : ℝ} (hC₀ : 0 < C₀)
    (hLog : ∀ C, 0 < C → F C = α * Real.log (C / C₀))
    {k C C' : ℝ} (hk : 0 < k) (hC : 0 < C) (hC' : 0 < C') :
    F (k * C) - F C = α * Real.log k ∧ F (k * C) - F C = F (k * C') - F C' := by
  have key : ∀ x, 0 < x → F (k * x) - F x = α * Real.log k := by
    intro x hx
    rw [hLog _ (mul_pos hk hx), hLog _ hx, mul_div_assoc,
      Real.log_mul hk.ne' (div_pos hx hC₀).ne']
    ring
  exact ⟨key C hC, (key C hC).trans (key C' hC').symm⟩

/-- **EG-08.2 (forcing per doubling).** Under the logarithmic forcing law, every doubling of a positive
mixing ratio adds the forcing `α ln 2`, and `n` successive doublings of the reference mixing ratio
give the forcing `n α ln 2`. -/
theorem co2Forcing_doubling {F : ℝ → ℝ} {α C₀ : ℝ} (hC₀ : 0 < C₀)
    (hLog : ∀ C, 0 < C → F C = α * Real.log (C / C₀)) :
    (∀ C, 0 < C → F (2 * C) - F C = α * Real.log 2) ∧
      ∀ n : ℕ, F (2 ^ n * C₀) = n * (α * Real.log 2) := by
  refine ⟨fun C hC => ?_, fun n => ?_⟩
  · rw [hLog _ (mul_pos two_pos hC), hLog _ hC, mul_div_assoc,
      Real.log_mul two_ne_zero (div_pos hC hC₀).ne']
    ring
  · rw [hLog _ (mul_pos (pow_pos two_pos n) hC₀), mul_div_assoc, div_self hC₀.ne', mul_one,
      Real.log_pow]
    ring

/-- **EG-08.3 (constant warming per doubling).** If, besides the logarithmic forcing law, the
equilibrium temperature change responds linearly to forcing, `T C = λ F C`, then every doubling of a
positive mixing ratio warms by the same amount `λ α ln 2` (the equilibrium climate sensitivity), and
`n` doublings of the reference warm by `n λ α ln 2`: warming grows arithmetically while CO₂ grows
geometrically. -/
theorem co2Warming_per_doubling {F T : ℝ → ℝ} {α lam C₀ : ℝ} (hC₀ : 0 < C₀)
    (hLog : ∀ C, 0 < C → F C = α * Real.log (C / C₀))
    (hLin : ∀ C, 0 < C → T C = lam * F C) :
    (∀ C, 0 < C → T (2 * C) - T C = lam * (α * Real.log 2)) ∧
      ∀ n : ℕ, T (2 ^ n * C₀) = n * (lam * (α * Real.log 2)) := by
  obtain ⟨hDouble, hPow⟩ := co2Forcing_doubling hC₀ hLog
  refine ⟨fun C hC => ?_, fun n => ?_⟩
  · rw [hLin _ (mul_pos two_pos hC), hLin _ hC, ← mul_sub, hDouble C hC]
  · rw [hLin _ (mul_pos (pow_pos two_pos n) hC₀), hPow n]
    ring

end Coelestis.Environmental
