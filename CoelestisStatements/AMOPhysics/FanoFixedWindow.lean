import CoelestisStatements.AMOPhysics.FanoConditionalPV
import CoelestisStatements.AMOPhysics.FanoProfile

/-!
# AM-28 · Uniform error for a frozen finite-band Fano profile

For one real discrete level and one finite continuum, freeze the real
principal-value shift, positive half-width and asymmetry at a reference
energy in the window. The shift and width controls are relative to the
reference half-width. The asymmetry and reduced detuning controls are
dimensionless. The result gives pointwise boundary limits for the actual
driven solutions with a uniform error over the chosen window. The
regulator tends to zero at each observation energy.

The comparison uses the normalized outgoing amplitude. Both reduced
denominators have norm at least one, and the profile maximum bounds the
sum of the norms when passing from amplitude to intensity. Fano (1961),
Sec. 2, after Eq. (21), describes the constant-parameter approximation.

Catalogue: AM-28. Writer: GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Complex Filter MeasureTheory Set
open scoped Topology

namespace Coelestis.AMOPhysics

/-- A quantitative frozen-center approximation to the normalized absorption of
the finite-band driven solution. Here `σ` controls the shift, `ρ < 1` the width,
`η` the asymmetry, and `R` the frozen reduced detuning over the window. -/
theorem fano_conditional_pv_fixed_window (a b E d x₀ σ ρ η R : ℝ)
    (W : Set ℝ) (c τ Scc Sct : ℝ → ℝ)
    (hx₀ : x₀ ∈ W) (hband : W ⊆ Ioo a b) (hc : Continuous c) (hτ : Continuous τ)
    (hcW : ∀ x ∈ W, c x ≠ 0) (hτW : ∀ x ∈ W, τ x ≠ 0)
    (hscc : ∀ x ∈ W, fanoFiniteBandPV a b x (fun u => c u ^ 2) (Scc x))
    (hsct : ∀ x ∈ W, fanoFiniteBandPV a b x (fun u => c u * τ u) (Sct x))
    (hρ : ρ < 1)
    (hshift : ∀ x ∈ W, |Scc x - Scc x₀| ≤ σ * (Real.pi * c x₀ ^ 2))
    (hwidth : ∀ x ∈ W, |Real.pi * c x ^ 2 - Real.pi * c x₀ ^ 2| ≤ ρ * (Real.pi * c x₀ ^ 2))
    (hasym : ∀ x ∈ W, |(d + Sct x) / (Real.pi * c x * τ x) -
      (d + Sct x₀) / (Real.pi * c x₀ * τ x₀)| ≤ η)
    (hwindow : ∀ x ∈ W, |x - E - Scc x₀| ≤ R * (Real.pi * c x₀ ^ 2)) :
    let Γ₀ := Real.pi * c x₀ ^ 2
    let q₀ := (d + Sct x₀) / (Real.pi * c x₀ * τ x₀)
    let K := Real.sqrt (1 + q₀ ^ 2)
    let B := (2 * K + η) * (η + K * ((σ + ρ * R) / (1 - ρ)))
    ∃ (L : ℝ → ℝ) (A : ℝ → ℝ → ℂ) (ψ : ℝ → ℝ → ℝ → ℂ),
      ∀ x ∈ W,
        (∀ r : ℝ, 0 < r → Continuous (ψ x r) ∧
          ((x : ℂ) + (r : ℂ) * I - E) * A x r - (∫ u in a..b, (c u : ℂ) * ψ x r u) = d ∧
          ∀ u : ℝ, ((x : ℂ) + (r : ℂ) * I - u) * ψ x r u = (c u : ℂ) * A x r + τ u) ∧
        Tendsto (fun r => -(((d : ℂ) * A x r + ∫ u in a..b, (τ u : ℂ) * ψ x r u).im) /
          (Real.pi * τ x ^ 2)) (𝓝[>] 0) (𝓝 (L x)) ∧
        L x = fanoProfile ((d + Sct x) / (Real.pi * c x * τ x))
          ((x - E - Scc x) / (Real.pi * c x ^ 2)) ∧
        |L x - fanoProfile q₀ ((x - E - Scc x₀) / Γ₀)| ≤ B := by
  sorry

end Coelestis.AMOPhysics
