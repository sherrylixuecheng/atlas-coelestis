import Mathlib
import CoelestisStatements.Plasma.GradShafranovLocal

/-!
# Grad–Shafranov equation from the Cartesian axisymmetric field (PL-29)

**Theory.** An axisymmetric magnetostatic equilibrium `J × B = ∇p`, `μ J = ∇ × B`, with
`B = ∇ψ × ∇φ + F(ψ) ∇φ`, satisfies the Grad–Shafranov equation
`Δ*ψ + F F′ + μ R² p′ = 0` with `Δ*ψ = ψ_RR − ψ_R / R + ψ_ZZ`.

**Setting and assumptions.** Cartesian space `ℝ³` away from the axis (`R = √(x₀² + x₁²) > 0`).
The flux `ψ(R, Z)` is a C² function of the meridional coordinates (`hψ`); the toroidal function
`F` and the pressure profile `p` are differentiable with derivatives `F′`, `p′` (`hF`, `hp`); the
permeability is positive. The field is defined on Cartesian space from `ψ` and `F`
(`axisymField`): `B = (−ψ_Z/R) e_R + (F(ψ)/R) e_φ + (ψ_R/R) e_Z`. Its curl and the pressure
gradient are taken with classical Cartesian partial derivatives (`partialDeriv3`, `partialCurl3`),
computed here by the chain rule through `R = √(x₀² + x₁²)`; nothing about them is supplied.

**Derived here.**
* `partialCurl3_axisymField`: `∇ × B = F′ B_pol − (Δ*ψ / R) e_φ` in Cartesian components.
* `gradShafranov_cartesian_iff`: at a regular flux point (`∇ψ ≠ 0`) the three Cartesian components
  of `μ⁻¹ (∇ × B) × B = ∇(p ∘ ψ)` hold iff the Grad–Shafranov equation holds there. This removes
  PL-29's supplied cylindrical field and curl jets.

**Not covered.** Global flux surfaces, the axis `R = 0`, critical points of `ψ`, the existence of
`F` and `p` as flux functions (PL-39), and the boundary-value problem.

Catalogue id: PL-29. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Filter Topology Set

namespace Coelestis.Plasma

/-- Cylindrical radius `√(x₀² + x₁²)` of a Cartesian point. -/
noncomputable def cylRadius (x : Fin 3 → ℝ) : ℝ := √(x 0 ^ 2 + x 1 ^ 2)

/-- Radial derivative `ψ_R` of a flux function of `(R, Z)`. -/
noncomputable def fluxDerivR (ψ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ := fderiv ℝ ψ q (1, 0)

/-- Vertical derivative `ψ_Z` of a flux function of `(R, Z)`. -/
noncomputable def fluxDerivZ (ψ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ := fderiv ℝ ψ q (0, 1)

/-- Classical partial derivative `∂ⱼ G (x)` along the `j`-th Cartesian axis. -/
noncomputable def partialDeriv3 (G : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) (j : Fin 3) : ℝ :=
  deriv (fun t => G (Function.update x j t)) (x j)

/-- Cartesian curl from classical partial derivatives. -/
noncomputable def partialCurl3 (B : (Fin 3 → ℝ) → Fin 3 → ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![partialDeriv3 (fun y => B y 2) x 1 - partialDeriv3 (fun y => B y 1) x 2,
    partialDeriv3 (fun y => B y 0) x 2 - partialDeriv3 (fun y => B y 2) x 0,
    partialDeriv3 (fun y => B y 1) x 0 - partialDeriv3 (fun y => B y 0) x 1]

/-- `x`-component `(−ψ_Z x₀ − F(ψ) x₁) / R²` of the axisymmetric field. -/
noncomputable def axisymFieldX (ψ : ℝ × ℝ → ℝ) (F : ℝ → ℝ) (y : Fin 3 → ℝ) : ℝ :=
  (-fluxDerivZ ψ (cylRadius y, y 2) * y 0 - F (ψ (cylRadius y, y 2)) * y 1) / cylRadius y ^ 2

/-- `y`-component `(−ψ_Z x₁ + F(ψ) x₀) / R²` of the axisymmetric field. -/
noncomputable def axisymFieldY (ψ : ℝ × ℝ → ℝ) (F : ℝ → ℝ) (y : Fin 3 → ℝ) : ℝ :=
  (-fluxDerivZ ψ (cylRadius y, y 2) * y 1 + F (ψ (cylRadius y, y 2)) * y 0) / cylRadius y ^ 2

/-- `z`-component `ψ_R / R` of the axisymmetric field. -/
noncomputable def axisymFieldZ (ψ : ℝ × ℝ → ℝ) (y : Fin 3 → ℝ) : ℝ :=
  fluxDerivR ψ (cylRadius y, y 2) / cylRadius y

/-- The axisymmetric field `B = ∇ψ × ∇φ + F(ψ) ∇φ` in Cartesian components. -/
noncomputable def axisymField (ψ : ℝ × ℝ → ℝ) (F : ℝ → ℝ) (y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![axisymFieldX ψ F y, axisymFieldY ψ F y, axisymFieldZ ψ y]

/-- **Curl of the axisymmetric field.** Away from the axis,
`∇ × B = F′(ψ) B_pol − (Δ*ψ / R) e_φ`, written in Cartesian components. -/
theorem partialCurl3_axisymField (ψ : ℝ × ℝ → ℝ) (F F' : ℝ → ℝ) (x : Fin 3 → ℝ)
    (hψ : ContDiff ℝ 2 ψ) (hF : ∀ s, HasDerivAt F (F' s) s) (hAxis : 0 < cylRadius x) :
    partialCurl3 (axisymField ψ F) x 0 =
        F' (ψ (cylRadius x, x 2)) * (-fluxDerivZ ψ (cylRadius x, x 2) * x 0 / cylRadius x ^ 2) +
          gradShafranovOperator (cylRadius x) (fluxDerivR ψ (cylRadius x, x 2))
            (fderiv ℝ (fluxDerivR ψ) (cylRadius x, x 2) (1, 0))
            (fderiv ℝ (fluxDerivZ ψ) (cylRadius x, x 2) (0, 1)) * x 1 / cylRadius x ^ 2 ∧
      partialCurl3 (axisymField ψ F) x 1 =
        F' (ψ (cylRadius x, x 2)) * (-fluxDerivZ ψ (cylRadius x, x 2) * x 1 / cylRadius x ^ 2) -
          gradShafranovOperator (cylRadius x) (fluxDerivR ψ (cylRadius x, x 2))
            (fderiv ℝ (fluxDerivR ψ) (cylRadius x, x 2) (1, 0))
            (fderiv ℝ (fluxDerivZ ψ) (cylRadius x, x 2) (0, 1)) * x 0 / cylRadius x ^ 2 ∧
      partialCurl3 (axisymField ψ F) x 2 =
        F' (ψ (cylRadius x, x 2)) * fluxDerivR ψ (cylRadius x, x 2) / cylRadius x := by
  sorry

/-- **Grad–Shafranov equation from Cartesian force balance.** Away from the axis and at a point
where `∇ψ ≠ 0`, the magnetostatic balance `μ⁻¹ (∇ × B) × B = ∇(p ∘ ψ)` of the axisymmetric field
holds in all three Cartesian components iff `Δ*ψ + F F′ + μ R² p′ = 0` there. -/
theorem gradShafranov_cartesian_iff (ψ : ℝ × ℝ → ℝ) (F F' p p' : ℝ → ℝ) (μ : ℝ)
    (x : Fin 3 → ℝ) (hψ : ContDiff ℝ 2 ψ) (hF : ∀ s, HasDerivAt F (F' s) s)
    (hp : ∀ s, HasDerivAt p (p' s) s) (hμ : 0 < μ) (hAxis : 0 < cylRadius x)
    (hRegular : fluxDerivR ψ (cylRadius x, x 2) ≠ 0 ∨ fluxDerivZ ψ (cylRadius x, x 2) ≠ 0) :
    (∀ i, crossProduct (μ⁻¹ • partialCurl3 (axisymField ψ F) x) (axisymField ψ F x) i =
        partialDeriv3 (fun y => p (ψ (cylRadius y, y 2))) x i) ↔
      gradShafranovOperator (cylRadius x) (fluxDerivR ψ (cylRadius x, x 2))
          (fderiv ℝ (fluxDerivR ψ) (cylRadius x, x 2) (1, 0))
          (fderiv ℝ (fluxDerivZ ψ) (cylRadius x, x 2) (0, 1)) +
        F (ψ (cylRadius x, x 2)) * F' (ψ (cylRadius x, x 2)) +
        μ * cylRadius x ^ 2 * p' (ψ (cylRadius x, x 2)) = 0 := by
  sorry

end Coelestis.Plasma
