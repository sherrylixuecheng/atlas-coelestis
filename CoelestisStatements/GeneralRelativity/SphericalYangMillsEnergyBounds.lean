import EYMStress
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# Dominant pressure bounds for the reduced magnetic Yang–Mills stress (GR-42)

The imported spherical stress components can be written using two independent
nonnegative squares. This gives both radial and tangential principal-pressure
bounds, and identifies precisely when the lower radial bound is saturated.
-/

set_option autoImplicit false

namespace Coelestis.GeneralRelativity

/-- The reduced Yang–Mills pressures obey the dominant inequalities, with sharp radial saturation. -/
theorem spherical_yang_mills_principal_pressure_bounds (g W W₁ r : ℝ)
    (hg : g ≠ 0) (hr : r ≠ 0) :
    let ρ := CFT.EYM.rho g W W₁ r
    let pᵣ := CFT.EYM.pr g W W₁ r
    let pₜ := CFT.EYM.pT g W W₁ r
    0 ≤ ρ ∧ |pᵣ| ≤ ρ ∧ |pₜ| ≤ ρ ∧ (pᵣ = -ρ ↔ W₁ = 0) := by
  sorry

-- ==== appended: R-GR03-GR32 (Claude Opus 5.5 medium, 2026-12-25) ====

/-!
## Reduced stress from the gauge potential (GR-32, restore)

Theory: for the static, spherically symmetric, purely magnetic `SU(2)` Yang–Mills potential
(abelian gauge) `A = W(r) τ₁ dθ + (W(r) sin θ τ₂ + cos θ τ₃) dφ`, the field strength
`F_μν = ∂_μ A_ν − ∂_ν A_μ + [A_μ, A_ν]` has the components `F_rθ = W′ τ₁`, `F_rφ = W′ sin θ τ₂`,
`F_θφ = −(1 − W²) sin θ τ₃`. In the orthonormal frame of the static spherically symmetric metric
`ds² = −α dt² + β dr² + r² (dθ² + sin²θ dφ²)`, the Yang–Mills stress tensor
`T_ab = (1/g²)(F̂_ac · F̂_b^c − ¼ η_ab F̂_cd · F̂^cd)` is diagonal with energy density, radial and
tangential pressures equal to the imported reduced formulas `CFT.EYM.rho`, `CFT.EYM.pr` and
`CFT.EYM.pT` at `W₁ = W′/√β` (so `W₁` is the frame derivative `e_r̂(W)`), and the Lagrangian
density `−(1/(4g²)) F̂_ab · F̂^ab` is `−ρ`.

Setting and assumptions: `su(2)` is `Fin 3 → ℝ` in a basis `τ₁, τ₂, τ₃` with
`[τ_i, τ_j] = ε_ijk τ_k` (the cross product) and invariant inner product the dot product (for
`τ_k = −i σ_k / 2` this is `−2 tr(XY)`; the matrix realization is not formalized). Coordinates
`(t, r, θ, φ)`; `W` differentiable at `r` with derivative `W′`; `r ≠ 0`, `sin θ ≠ 0`, `β > 0`.
Partial derivatives are derivatives of coordinate slices.

Not covered: the derivation of `T_ab` as the metric variation `−(2/√−g) δS/δg^ab` of the
Yang–Mills action (the canonical formula above is the definition used); the Einstein–Yang–Mills
field equations and any of their solutions (the cap and neck profiles of GR-32.2–GR-32.3 are not
shown to solve them); the gauge transformation to the `τ_r, τ_θ, τ_φ` frame of the source.
-/

section ReducedStress

open Real Matrix

/-- Partial derivative `∂_μ f(x)` of an `su(2)`-valued function of the coordinates
`(t, r, θ, φ) = (x 0, x 1, x 2, x 3)`: the derivative of the coordinate slice through `x`. -/
noncomputable def coordPartialSU2 (f : (Fin 4 → ℝ) → Fin 3 → ℝ) (μ : Fin 4) (x : Fin 4 → ℝ) :
    Fin 3 → ℝ :=
  deriv (fun s => f (Function.update x μ s)) (x μ)

/-- Static, spherically symmetric, purely magnetic `SU(2)` potential in the abelian gauge:
`A_t = A_r = 0`, `A_θ = W(r) τ₁`, `A_φ = W(r) sin θ τ₂ + cos θ τ₃`, with `su(2)` written in the
basis `τ₁, τ₂, τ₃` where `[τ_i, τ_j] = ε_ijk τ_k` (the cross product on `Fin 3 → ℝ`). -/
noncomputable def sphericalMagneticPotential (W : ℝ → ℝ) (x : Fin 4 → ℝ) : Fin 4 → Fin 3 → ℝ :=
  ![0, 0, W (x 1) • ![1, 0, 0], (W (x 1) * Real.sin (x 2)) • ![0, 1, 0] + Real.cos (x 2) • ![0, 0, 1]]

/-- Yang–Mills field strength `F_μν = ∂_μ A_ν − ∂_ν A_μ + [A_μ, A_ν]`. -/
noncomputable def yangMillsFieldStrength (A : (Fin 4 → ℝ) → Fin 4 → Fin 3 → ℝ)
    (x : Fin 4 → ℝ) (μ ν : Fin 4) : Fin 3 → ℝ :=
  coordPartialSU2 (fun y => A y ν) μ x - coordPartialSU2 (fun y => A y μ) ν x + A x μ ⨯₃ A x ν

/-- Components in the orthonormal frame `e_a = ∂_a / h_a` of a diagonal metric with scale
factors `h`: `F̂_ab = F_ab / (h_a h_b)`. -/
noncomputable def orthonormalComponents (h : Fin 4 → ℝ) (F : Fin 4 → Fin 4 → Fin 3 → ℝ)
    (a b : Fin 4) : Fin 3 → ℝ :=
  (h a * h b)⁻¹ • F a b

/-- Minkowski metric `η = diag(−1, 1, 1, 1)` of the orthonormal frame. -/
def frameMinkowski (a : Fin 4) : ℝ := if a = 0 then -1 else 1

/-- Yang–Mills Lagrangian density `−(1/(4g²)) F̂_ab · F̂^ab` in an orthonormal frame. -/
noncomputable def yangMillsLagrangian (g : ℝ) (F : Fin 4 → Fin 4 → Fin 3 → ℝ) : ℝ :=
  -(1 / (4 * g ^ 2)) * ∑ c, ∑ d, frameMinkowski c * frameMinkowski d * (F c d ⬝ᵥ F c d)

/-- Yang–Mills stress tensor `T_ab = (1/g²)(F̂_ac · F̂_b^c − ¼ η_ab F̂_cd · F̂^cd)` in an
orthonormal frame. -/
noncomputable def yangMillsStress (g : ℝ) (F : Fin 4 → Fin 4 → Fin 3 → ℝ) (a b : Fin 4) : ℝ :=
  (1 / g ^ 2) * (∑ c, frameMinkowski c * (F a c ⬝ᵥ F b c) -
    (1 / 4) * (if a = b then frameMinkowski a else 0) *
      ∑ c, ∑ d, frameMinkowski c * frameMinkowski d * (F c d ⬝ᵥ F c d))

/-- Field strength of the spherical magnetic ansatz: `F_rθ = W′ τ₁`, `F_rφ = W′ sin θ τ₂`,
`F_θφ = −(1 − W²) sin θ τ₃`, all other components vanish or follow by antisymmetry. -/
theorem sphericalMagnetic_fieldStrength (W : ℝ → ℝ) (W' : ℝ) (x : Fin 4 → ℝ)
    (hW : HasDerivAt W W' (x 1)) :
    yangMillsFieldStrength (sphericalMagneticPotential W) x =
      ![![0, 0, 0, 0],
        ![0, 0, W' • ![1, 0, 0], (W' * Real.sin (x 2)) • ![0, 1, 0]],
        ![0, -(W' • ![1, 0, 0]), 0, (-(1 - W (x 1) ^ 2) * Real.sin (x 2)) • ![0, 0, 1]],
        ![0, -((W' * Real.sin (x 2)) • ![0, 1, 0]),
          -((-(1 - W (x 1) ^ 2) * Real.sin (x 2)) • ![0, 0, 1]), 0]] := by
  sorry

/-- Static magnetic Yang–Mills stress of the spherical ansatz in the orthonormal frame of
`ds² = −α dt² + β dr² + r² (dθ² + sin²θ dφ²)`: the energy density, radial and tangential
pressures are the reduced formulas `ρ`, `p_r`, `p_T` with `W₁ = W′/√β`, the stress is diagonal,
and the Lagrangian density is `−ρ`. -/
theorem sphericalMagnetic_yangMills_stress (g α β : ℝ) (W : ℝ → ℝ) (W' : ℝ) (x : Fin 4 → ℝ)
    (hW : HasDerivAt W W' (x 1)) (hβ : 0 < β) (hr : x 1 ≠ 0)
    (hθ : Real.sin (x 2) ≠ 0) :
    let F := orthonormalComponents ![√α, √β, x 1, x 1 * Real.sin (x 2)]
      (yangMillsFieldStrength (sphericalMagneticPotential W) x)
    yangMillsStress g F 0 0 = CFT.EYM.rho g (W (x 1)) (W' / √β) (x 1) ∧
    yangMillsStress g F 1 1 = CFT.EYM.pr g (W (x 1)) (W' / √β) (x 1) ∧
    yangMillsStress g F 2 2 = CFT.EYM.pT g (W (x 1)) (W' / √β) (x 1) ∧
    yangMillsStress g F 3 3 = CFT.EYM.pT g (W (x 1)) (W' / √β) (x 1) ∧
    (∀ a b, a ≠ b → yangMillsStress g F a b = 0) ∧
    yangMillsLagrangian g F = -CFT.EYM.rho g (W (x 1)) (W' / √β) (x 1) := by
  sorry

end ReducedStress

end Coelestis.GeneralRelativity
