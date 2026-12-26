import CoelestisStatements.Electromagnetism.LorenzGaugePlaneWave

/-!
# Lorenz gauge for a null Fourier mode (EL-07)

Theory. Lorenz gauge condition `∂_μ A^μ = 0` in flat mostly-plus coordinates for a real mode
`A^i = a_i cos (k · x)`. EL-46 treats covectors with `k² ≠ 0`.

Main results.
* `lorenz_gauge_null_mode`: for `k² = 0`, `k ≠ 0` the gauge function
  `χ = -(k · a)/(2 |k|²_eucl) (Σ s_i k_i x_i) cos (k · x)`, with `s` the metric signs, brings the
  mode to Lorenz gauge. The amplitude grows linearly.
* `lorenz_gauge_null_mode_no_sinusoidal`: for `k² = 0`, `k · a ≠ 0` no gauge function
  `α sin (k · x) + β cos (k · x)` works. So the hypothesis `k² ≠ 0` of
  `lorenz_gauge_nonnul_mode` cannot be dropped for gauge functions of that form.
Together with EL-46 and the trivial case `k = 0`, every plane-wave mode has a Lorenz gauge.

Proof sketch. With `μ(x) = Σ s_i k_i x_i` one has `∂_i μ = s_i k_i`; the wave operator applied to
`μ cos (k · x)` gives `-2 |k|²_eucl sin (k · x)` when `k² = 0`. It annihilates `sin` and `cos`.

Not covered: superpositions and general potentials (EL-52), curved backgrounds.

Catalogue id: EL-07. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.Electromagnetism

open Finset

/-- **Null modes have a linearly growing Lorenz gauge.** -/
theorem lorenz_gauge_null_mode {n : ℕ} (k a : Fin n → ℝ) (hk : k ≠ 0)
    (hNull : (∑ i, lorenzSign i * k i ^ 2) = 0) :
    let phase := fun x : Fin n → ℝ => ∑ i, k i * x i
    let ramp := fun x : Fin n → ℝ => ∑ i, (lorenzSign i * k i) * x i
    let gauge := fun x => (-(∑ i, k i * a i) / (2 * ∑ i, k i ^ 2)) *
      (ramp x * Real.cos (phase x))
    let transformed := fun i x => a i * Real.cos (phase x) + lorenzSign i * lorenzPartial gauge x i
    ∀ x, ∑ i, lorenzPartial (transformed i) x i = 0 := by
  sorry

/-- **No sinusoidal gauge function works for a null, nontransverse mode.** -/
theorem lorenz_gauge_null_mode_no_sinusoidal {n : ℕ} (k a : Fin n → ℝ)
    (hNull : (∑ i, lorenzSign i * k i ^ 2) = 0) (hLong : (∑ i, k i * a i) ≠ 0) (α β : ℝ) :
    let phase := fun x : Fin n → ℝ => ∑ i, k i * x i
    let gauge := fun x => α * Real.sin (phase x) + β * Real.cos (phase x)
    let transformed := fun i x => a i * Real.cos (phase x) + lorenzSign i * lorenzPartial gauge x i
    ¬ ∀ x, ∑ i, lorenzPartial (transformed i) x i = 0 := by
  sorry

end Coelestis.Electromagnetism
