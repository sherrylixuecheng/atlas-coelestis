import Coelestis.ContinuumMechanics.RayleighBenardOnset
set_option autoImplicit false
namespace Coelestis.ContinuumMechanics
/-- Human reference: Rayleigh, Phil. Mag. 32 (1916), 529,
https://doi.org/10.1080/14786441608635602.  This is the stress-free,
linear normal-mode onset theorem proved under its explicit hypotheses. -/
theorem rayleigh_benard_parent_assembly (Pr Ra : ℝ) (hPr : 0 < Pr) :
    ((∃ k : ℝ, 0 < k ∧ ∃ (σ : ℂ) (w θ : ℝ → ℂ),
        RayleighBenardNondecayingMode k Pr Ra σ w θ) ↔ 27 * Real.pi ^ 4 / 4 ≤ Ra) ∧
    (∀ (k : ℝ) (σ : ℂ) (w θ : ℝ → ℂ), 0 < k →
        RayleighBenardNondecayingMode k Pr Ra σ w θ → σ.im = 0) ∧
    (27 * Real.pi ^ 4 / 4 ≤ Ra → ∃ σ : ℝ, 0 ≤ σ ∧ ∃ w θ : ℝ → ℂ,
        RayleighBenardNondecayingMode (Real.pi / Real.sqrt 2) Pr Ra (σ : ℂ) w θ) ∧
    ((∀ (k : ℝ) (n : ℕ), 0 < k → 1 ≤ n →
        27 * Real.pi ^ 4 / 4 ≤ (k ^ 2 + ((n : ℝ) * Real.pi) ^ 2) ^ 3 / k ^ 2) ∧
      ((Real.pi / Real.sqrt 2) ^ 2 + ((1 : ℝ) * Real.pi) ^ 2) ^ 3 /
        (Real.pi / Real.sqrt 2) ^ 2 = 27 * Real.pi ^ 4 / 4) :=
  rayleigh_benard_onset Pr Ra hPr
end Coelestis.ContinuumMechanics
