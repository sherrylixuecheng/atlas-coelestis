import ChemPaperLib.NuclearAndRadiochemistry.IsotopeAndStability

/-!
# EG-04 · Rayleigh distillation fractionation (statement)

**Theory.** A reservoir (a cloud losing rain, an evaporating water body, a melt crystallizing a
mineral) holds a light isotope, amount `N_l`, and a heavy isotope, amount `N_h`. Material leaves it
continuously, and at every instant the leaving material is in isotopic equilibrium with the whole
reservoir: its heavy-to-light ratio is `α` times the reservoir ratio `R = N_h / N_l`, with a constant
fractionation factor `α`. This is Rayleigh's law
`dN_h / dN_l = α · N_h / N_l`.
Its solution, with `f = N_l / N_l⁰` the fraction of the light isotope left and `R₀ = N_h⁰ / N_l⁰` the
initial ratio, is
* residual reservoir: `R = R₀ f ^ (α - 1)`;
* all product removed so far (accumulated, well mixed): `R_acc = R₀ (1 - f ^ α) / (1 - f)`.

**Setting.** Continuum (an ODE). The light-isotope amount `x = N_l` is used as the independent
variable, as in Rayleigh's law; it runs from the initial amount `L0` down towards `0`. The heavy amount
is a function `H : ℝ → ℝ` of `x`, with `H L0 = H0`. Rayleigh's law is the hypothesis
`HasDerivAt H (α * H x / x) x` for `0 < x < L0`, together with continuity of `H` on `(0, L0]`
(so that the initial value is attained). Nothing is assumed about the sign of `α` or of `H0`, and no
direction of time is needed: the law relates the two amounts, not the rate. The residual ratio is
written with `ChemPaperLib.NuclearAndRadiochemistry.IsotopeAndStability.rayleighR R0 α f = R0 * f ^ (α - 1)`
from the vendored FormalChem library (where `rayleighR_unique` solves the ratio ODE
`dR/df = (α - 1) R / f`; here the ratio law is derived from the isotope-amount law instead).

`f` is the fraction of the **light** isotope remaining. With this choice both formulas are exact. In
practice `f` is often read as the fraction of total material remaining; the two agree when the heavy
isotope is a trace.

**Not covered here.** `f` as the total-amount fraction (exact only to leading order in `R`); the
δ-notation approximation `δ - δ₀ ≈ (α - 1) · 1000 · ln f`; a fractionation factor that varies along
the process (changing temperature); open systems with inflow; kinetic (non-equilibrium) fractionation
models; the instantaneous product ratio `α R` is part of the hypothesis and not restated.

This file is a statement only: the proofs are `sorry` and it is never part of the default build. The
proofs live in `Coelestis/Environmental/RayleighDistillation.lean` under the same names. Catalogue id
EG-04 (propositions EG-04.1–EG-04.3).
-/

namespace Coelestis.Environmental

open Set
open ChemPaperLib.NuclearAndRadiochemistry.IsotopeAndStability (rayleighR)

/-- **The Rayleigh law has the explicit solution `N_h = N_h⁰ (N_l / N_l⁰) ^ α`.** For an initial light
amount `L0 > 0` and heavy amount `H0`, the function `x ↦ H0 * (x / L0) ^ α` satisfies
`dN_h / dN_l = α N_h / N_l` at every positive light amount `x`, and takes the value `H0` at `x = L0`. -/
theorem rayleigh_solution (α L0 H0 : ℝ) (hL0 : 0 < L0) :
    (∀ x ∈ Ioi (0 : ℝ),
      HasDerivAt (fun y => H0 * (y / L0) ^ α) (α * (H0 * (x / L0) ^ α) / x) x) ∧
    H0 * (L0 / L0) ^ α = H0 := by
  sorry

/-- **Residual reservoir: `R = R₀ f ^ (α - 1)`.** If the heavy amount `H` obeys Rayleigh's law
`dN_h / dN_l = α N_h / N_l` for light amounts `0 < x < L0`, is continuous on `(0, L0]` and starts at
`H L0 = H0`, then at every light amount `0 < x ≤ L0` the reservoir ratio is
`H x / x = (H0 / L0) * (x / L0) ^ (α - 1)`, i.e. `R = R₀ f ^ (α - 1)` with `f = x / L0`. -/
theorem rayleigh_residual_ratio {α L0 H0 : ℝ} {H : ℝ → ℝ}
    (hLaw : ∀ x ∈ Ioo 0 L0, HasDerivAt H (α * H x / x) x)
    (hCont : ContinuousOn H (Ioc 0 L0)) (hInit : H L0 = H0) :
    ∀ x ∈ Ioc 0 L0, H x / x = rayleighR (H0 / L0) α (x / L0) := by
  sorry

/-- **Accumulated product: `R_acc = R₀ (1 - f ^ α) / (1 - f)`.** Under the hypotheses of
`rayleigh_residual_ratio`, when the light amount has fallen to `0 < x < L0`, the material removed so
far (heavy `H0 - H x`, light `L0 - x`) has isotope ratio
`(H0 - H x) / (L0 - x) = (H0 / L0) * (1 - f ^ α) / (1 - f)` with `f = x / L0`. -/
theorem rayleigh_product_ratio {α L0 H0 : ℝ} {H : ℝ → ℝ}
    (hLaw : ∀ x ∈ Ioo 0 L0, HasDerivAt H (α * H x / x) x)
    (hCont : ContinuousOn H (Ioc 0 L0)) (hInit : H L0 = H0) :
    ∀ x ∈ Ioo 0 L0,
      (H0 - H x) / (L0 - x) = H0 / L0 * (1 - (x / L0) ^ α) / (1 - x / L0) := by
  sorry

end Coelestis.Environmental
