import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# EG-10 · Logarithmic CO₂ radiative-forcing law (statement)

**Theory.** Raising the atmospheric CO₂ mixing ratio from a reference value `C₀` to `C` changes the
net downward radiative flux at the tropopause by the *radiative forcing*
`ΔF = α ln (C / C₀)`.
Arrhenius (1896) proposed that warming grows in arithmetic progression when CO₂ grows in geometric
progression; Myhre, Highwood, Shine and Stordal (1998) fitted this logarithmic form to line-by-line
and band radiative-transfer calculations and obtained `α = 5.35 W m⁻²`. Consequences: equal
multiplicative increases of CO₂ give equal forcing increments, every doubling adds the same forcing
`α ln 2` (≈ 3.7 W m⁻²), and if the equilibrium temperature change responds linearly to forcing,
`ΔT = λ ΔF` (climate-sensitivity parameter `λ`, in K per W m⁻²), the warming per doubling is the
constant `λ α ln 2`.

**Which version.** The logarithmic law is **assumed, not derived**: it enters as the hypothesis
`hLog : ∀ C, 0 < C → F C = α * Real.log (C / C₀)` on the forcing function `F`, i.e. it is taken as the
empirical fit of Myhre et al. over the concentration range where that fit was made. The theorems
below derive only its algebraic consequences. The linear response `ΔT = λ ΔF` is likewise a hypothesis
(`hLin`). Nothing about radiative transfer is formalized.

**Setting.** `F : ℝ → ℝ` is the forcing (W m⁻²) relative to the reference mixing ratio `C₀ > 0`, as a
function of the mixing ratio `C`; only positive `C` matter. `α` and `λ` are arbitrary real constants
(no sign is assumed; physically both are positive). `T : ℝ → ℝ` is the equilibrium temperature change
relative to `C₀`.

**Not covered here.** The derivation of the logarithm from band saturation of the 15 μm CO₂ band
(saturated centre, growth from the wings); the failure of the logarithmic form at very low or very
high CO₂; the overlap with H₂O, CH₄ and N₂O bands and the more accurate fits of later work; the value
`α = 5.35 W m⁻²` itself (it appears only in the known-answer test); rapid adjustments, efficacy, and
time-dependent (transient) climate response; feedbacks that make `λ` depend on the state.

This file is a statement only: the proofs are `sorry` and it is never part of the default build. The
proofs live in `Coelestis/Environmental/LogCO2Forcing.lean` under the same names. Catalogue id EG-10
(propositions EG-10.1–EG-10.3).
-/

namespace Coelestis.Environmental

/-- **EG-10.1 (equal ratios give equal forcing increments).** Under the logarithmic forcing law,
multiplying any positive mixing ratio `C` by a factor `k > 0` adds the forcing `α ln k`, independent
of the starting value `C`; in particular the increment from `C` to `k C` equals that from `C'` to
`k C'`. -/
theorem co2Forcing_ratio_increment {F : ℝ → ℝ} {α C₀ : ℝ} (hC₀ : 0 < C₀)
    (hLog : ∀ C, 0 < C → F C = α * Real.log (C / C₀))
    {k C C' : ℝ} (hk : 0 < k) (hC : 0 < C) (hC' : 0 < C') :
    F (k * C) - F C = α * Real.log k ∧ F (k * C) - F C = F (k * C') - F C' := by
  sorry

/-- **EG-10.2 (forcing per doubling).** Under the logarithmic forcing law, every doubling of a positive
mixing ratio adds the forcing `α ln 2`, and `n` successive doublings of the reference mixing ratio
give the forcing `n α ln 2`. -/
theorem co2Forcing_doubling {F : ℝ → ℝ} {α C₀ : ℝ} (hC₀ : 0 < C₀)
    (hLog : ∀ C, 0 < C → F C = α * Real.log (C / C₀)) :
    (∀ C, 0 < C → F (2 * C) - F C = α * Real.log 2) ∧
      ∀ n : ℕ, F (2 ^ n * C₀) = n * (α * Real.log 2) := by
  sorry

/-- **EG-10.3 (constant warming per doubling).** If, besides the logarithmic forcing law, the
equilibrium temperature change responds linearly to forcing, `T C = λ F C`, then every doubling of a
positive mixing ratio warms by the same amount `λ α ln 2` (the equilibrium climate sensitivity), and
`n` doublings of the reference warm by `n λ α ln 2`: warming grows arithmetically while CO₂ grows
geometrically. -/
theorem co2Warming_per_doubling {F T : ℝ → ℝ} {α lam C₀ : ℝ} (hC₀ : 0 < C₀)
    (hLog : ∀ C, 0 < C → F C = α * Real.log (C / C₀))
    (hLin : ∀ C, 0 < C → T C = lam * F C) :
    (∀ C, 0 < C → T (2 * C) - T C = lam * (α * Real.log 2)) ∧
      ∀ n : ℕ, T (2 ^ n * C₀) = n * (lam * (α * Real.log 2)) := by
  sorry

end Coelestis.Environmental
