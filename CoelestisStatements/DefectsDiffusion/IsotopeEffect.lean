import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Isotope effect in tracer diffusion (DD-15)

Two isotopes `α` and `β` of one element diffuse as tracers by the same mechanism in the
same host. Their masses are `mα, mβ > 0` with `mα ≠ mβ`, and their jump frequencies are
`wα, wβ > 0`.

Assumptions, each an explicit hypothesis:

* **Diffusivity.** `Dᵢ = C · fᵢ · wᵢ` with one positive geometric and defect-concentration
  constant `C`, the same for both isotopes.
* **Correlation factor.** `fᵢ = H / (H + wᵢ)` with `H > 0` independent of the isotope. This is
  the form taken by the tracer correlation factor when only the tracer's own exchange
  frequency depends on its mass, as for a vacancy mechanism in which the other vacancy jump
  frequencies are fixed by the host (Schoen; Mullen).
* **Kinetic-energy fraction.** `ΔK` is defined by the linearised Mullen relation
  `wα / wβ - 1 = ΔK · (√(mβ / mα) - 1)`: only the fraction `ΔK` of the kinetic energy in the
  unstable mode is carried by the jumping atom, and only that fraction scales as `m^(-1/2)`.

Result. With these hypotheses the identity holds exactly, with the correlation factor of the
isotope in the numerator:

`(Dα / Dβ - 1) / (√(mβ / mα) - 1) = fα · ΔK`.

Proof sketch: `fᵢ wᵢ = H wᵢ / (H + wᵢ)`, so
`Dα / Dβ - 1 = H (wα - wβ) / (wβ (H + wα)) = fα (wα / wβ - 1)`; substitute the `ΔK`
relation and cancel the nonzero mass factor. Replacing `fα` by `fβ` gives only a first-order
approximation.

Not covered: the derivation of `fᵢ = H / (H + wᵢ)` from a specific lattice and mechanism, the
derivation of the `ΔK` relation from the Vineyard rate (DD-13), multi-atom (collective) jumps,
and quantum (zero-point) corrections.
-/

namespace Coelestis.DefectsDiffusion

set_option autoImplicit false

/-- DD-15.1. With `Dᵢ = C fᵢ wᵢ` and `fᵢ = H / (H + wᵢ)`, the fractional diffusivity difference is
the correlation factor of isotope `α` times the fractional jump-frequency difference. -/
theorem isotopeDiffusivityRatio_sub_one_eq (C H wα wβ fα fβ Dα Dβ : ℝ)
    (hC : 0 < C) (hH : 0 < H) (hwα : 0 < wα) (hwβ : 0 < wβ)
    (hfα : fα = H / (H + wα)) (hfβ : fβ = H / (H + wβ))
    (hDα : Dα = C * fα * wα) (hDβ : Dβ = C * fβ * wβ) :
    Dα / Dβ - 1 = fα * (wα / wβ - 1) := by
  sorry

/-- DD-15.2. Schoen–Mullen isotope effect: with the linearised kinetic-energy fraction `ΔK`, the
isotope effect divided by `√(mβ / mα) - 1` equals `fα · ΔK`. -/
theorem isotopeEffect_eq_correlationFactor_mul_kineticFraction
    (C H wα wβ fα fβ Dα Dβ mα mβ ΔK : ℝ)
    (hC : 0 < C) (hH : 0 < H) (hwα : 0 < wα) (hwβ : 0 < wβ)
    (hmα : 0 < mα) (hmβ : 0 < mβ) (hMassNe : mα ≠ mβ)
    (hfα : fα = H / (H + wα)) (hfβ : fβ = H / (H + wβ))
    (hDα : Dα = C * fα * wα) (hDβ : Dβ = C * fβ * wβ)
    (hΔK : wα / wβ - 1 = ΔK * (Real.sqrt (mβ / mα) - 1)) :
    (Dα / Dβ - 1) / (Real.sqrt (mβ / mα) - 1) = fα * ΔK := by
  sorry

end Coelestis.DefectsDiffusion
