import CoelestisStatements.SpecialRelativity.EnergyMomentum
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Free relativistic particle Lagrangian `L = -mc²√(1 - |v⃗|²/c²)` (statement)

**Theory.** A free particle of rest mass `m` in special relativity has the Lagrangian
`L(v⃗) = -m c² √(1 - |v⃗|²/c²)` as a function of its velocity `v⃗ ∈ ℝ³`, `|v⃗| < c`. Its gradient
(canonical momentum) `∂L/∂v⃗` is the relativistic momentum `p⃗ = γ m v⃗`; its energy function
`v⃗ · ∂L/∂v⃗ - L` is the relativistic energy `E = γ m c²`; for small speeds
`L = -mc² + ½ m |v⃗|² + O(|v⃗|⁴)`, so the Newtonian kinetic Lagrangian is recovered up to the
constant `-mc²`; and the Euler–Lagrange equation of free motion, `d/dt (∂L/∂v⃗) = 0`, forces a
constant momentum and hence a constant velocity.

**Setting and assumptions.** Velocities are vectors in `EuclideanSpace ℝ (Fin 3)`, the type of
SR-06's `lorentzFactor`, `energy` and `momentum` (reused here, not redefined). The speed of light
satisfies `hc : 0 < c`; the velocity is subluminal, `hv : ‖v‖ < c` (for the remainder bound
`‖v‖ ≤ c`); a nonnegative rest mass `hMass : 0 ≤ m` is assumed only for the signed remainder bound,
and `hMass : m ≠ 0` only for the velocity conclusion of the free-motion statement. The Lagrangian is
a plain function of velocity; the vendored lean-mechanics `Lagrangian` structure is not used, since
it demands differentiability at every velocity, which fails at `|v⃗| = c`.

**Results.**
1. `hasFDerivAt_freeLagrangian`, `hasGradientAt_freeLagrangian`: `DL(v⃗) = ⟨γ m v⃗, ·⟩`, i.e.
   `∇L(v⃗) = momentum m c v⃗`.
2. `freeLagrangian_energyFunction`: `DL(v⃗) v⃗ - L(v⃗) = energy m c v⃗ = γ m c²`.
3. `freeLagrangian_nonrelativistic_bounds`: for `0 ≤ m` and `‖v‖ ≤ c`,
   `0 ≤ L(v⃗) - (-mc² + ½ m |v⃗|²) ≤ m |v⃗|⁴ / (2c²)`; and
   `freeLagrangian_sub_nonrelativistic_isLittleO`: the remainder is `o(|v⃗|²)` as `v⃗ → 0`.
4. `momentum_injective_of_subluminal` and `freeLagrangian_eulerLagrange_free`: if a velocity curve
   `t ↦ u(t)` stays subluminal and `d/dt ∇L(u(t)) = 0` for all `t`, then the momentum `γ m u` is
   constant and, for `m ≠ 0`, so is `u`.

**Proof sketch.** With `s = 1 - |v⃗|²/c² > 0`, the chain rule for `√` and `D|v⃗|² = 2⟨v⃗, ·⟩` give
`DL = -mc² · (1/(2√s)) · (-(2/c²)⟨v⃗, ·⟩) = (m/√s)⟨v⃗, ·⟩ = γ m ⟨v⃗, ·⟩`. Then
`γ m |v⃗|² + mc²√s = (m/√s)(|v⃗|² + c² s) = γ m c²`. For the limit, put `x = |v⃗|²/c² ∈ [0, 1]`; the
remainder is `mc² (1 - x/2 - √(1 - x))`, and `0 ≤ 1 - x/2 - √(1 - x) ≤ x²/2` because
`(1 - x/2 - √(1-x))(1 - x/2 + √(1-x)) = x²/4` with `1 - x/2 + √(1-x) ≥ 1/2`. For free motion, the
gradient is the momentum, a derivative that vanishes everywhere makes it constant, and
`γ m v⃗` is injective on the open ball: equal momenta give `γ_v |v⃗| = γ_w |w⃗|`, squaring and using
`γ² (1 - |v⃗|²/c²) = 1` gives `|v⃗|² (1 - |w⃗|²/c²) = |w⃗|² (1 - |v⃗|²/c²)`, so `|v⃗| = |w⃗|`, equal
Lorentz factors, and `v⃗ = w⃗`.

**Not covered.** A Lagrangian in positions and time with an action principle (the Euler–Lagrange
equation is a hypothesis on the velocity curve, not derived from stationarity of an action);
the proper-time form `-mc² ∫ dτ` and reparametrisation invariance; interacting particles
(electromagnetic potentials); the Hamiltonian `√(p²c² + m²c⁴)` and the Legendre transform as a map;
the massless case; `|v⃗| ≥ c`; higher-order terms of the expansion beyond the `O(|v⃗|⁴)` bound.
Sources to be checked: standard textbook treatments of the free relativistic particle Lagrangian.

Catalogue id: SR-25 (extension of SR-06). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.SpecialRelativity

open Asymptotics Filter Topology

/-- The free relativistic particle Lagrangian `L(v⃗) = -m c² √(1 - |v⃗|²/c²)` of a particle of rest
mass `m` moving with velocity `v⃗`. -/
noncomputable def freeLagrangian (m c : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -(m * c ^ 2) * √(1 - ‖v‖ ^ 2 / c ^ 2)

/-- **Canonical momentum.** For `0 < c` and `|v⃗| < c`, the Fréchet derivative of the free
relativistic Lagrangian at `v⃗` is `w⃗ ↦ ⟨γ m v⃗, w⃗⟩`: `∂L/∂v⃗ = p⃗ = γ m v⃗`. -/
theorem hasFDerivAt_freeLagrangian {m c : ℝ} {v : EuclideanSpace ℝ (Fin 3)} (hc : 0 < c)
    (hv : ‖v‖ < c) :
    HasFDerivAt (freeLagrangian m c) (innerSL ℝ (momentum m c v)) v := by
  sorry

/-- **Canonical momentum as a gradient.** `∇L(v⃗) = γ m v⃗` for `|v⃗| < c`. -/
theorem hasGradientAt_freeLagrangian {m c : ℝ} {v : EuclideanSpace ℝ (Fin 3)} (hc : 0 < c)
    (hv : ‖v‖ < c) :
    HasGradientAt (freeLagrangian m c) (momentum m c v) v := by
  sorry

/-- **Energy function.** For `0 < c` and `|v⃗| < c`, `v⃗ · ∂L/∂v⃗ - L = γ m c²`, SR-06's `energy`. -/
theorem freeLagrangian_energyFunction {m c : ℝ} {v : EuclideanSpace ℝ (Fin 3)} (hc : 0 < c)
    (hv : ‖v‖ < c) :
    fderiv ℝ (freeLagrangian m c) v v - freeLagrangian m c v = energy m c v := by
  sorry

/-- **Nonrelativistic limit, explicit remainder.** For `0 ≤ m`, `0 < c` and `|v⃗| ≤ c`,
`0 ≤ L(v⃗) - (-mc² + ½ m |v⃗|²) ≤ m |v⃗|⁴ / (2c²)`. -/
theorem freeLagrangian_nonrelativistic_bounds {m c : ℝ} {v : EuclideanSpace ℝ (Fin 3)}
    (hMass : 0 ≤ m) (hc : 0 < c) (hv : ‖v‖ ≤ c) :
    0 ≤ freeLagrangian m c v - (-(m * c ^ 2) + m / 2 * ‖v‖ ^ 2) ∧
      freeLagrangian m c v - (-(m * c ^ 2) + m / 2 * ‖v‖ ^ 2) ≤ m * ‖v‖ ^ 4 / (2 * c ^ 2) := by
  sorry

/-- **Nonrelativistic limit.** For `0 < c`,
`L(v⃗) = -mc² + ½ m |v⃗|² + o(|v⃗|²)` as `v⃗ → 0`. -/
theorem freeLagrangian_sub_nonrelativistic_isLittleO (m : ℝ) {c : ℝ} (hc : 0 < c) :
    (fun v : EuclideanSpace ℝ (Fin 3) =>
        freeLagrangian m c v - (-(m * c ^ 2) + m / 2 * ‖v‖ ^ 2)) =o[𝓝 0]
      fun v => ‖v‖ ^ 2 := by
  sorry

/-- **Momentum determines velocity.** For `0 < c` and `m ≠ 0`, the map `v⃗ ↦ γ m v⃗` is injective
on subluminal velocities. -/
theorem momentum_injective_of_subluminal {m c : ℝ} {v w : EuclideanSpace ℝ (Fin 3)}
    (hc : 0 < c) (hMass : m ≠ 0) (hv : ‖v‖ < c) (hw : ‖w‖ < c)
    (hEq : momentum m c v = momentum m c w) : v = w := by
  sorry

/-- **Free motion.** Let `t ↦ u(t)` be a velocity curve with `|u(t)| < c` for all `t`, satisfying
the free Euler–Lagrange equation `d/dt (∂L/∂v⃗)(u(t)) = 0` for all `t`. Then the momentum
`γ m u(t)` is constant and, for `m ≠ 0`, so is the velocity `u(t)`. -/
theorem freeLagrangian_eulerLagrange_free {m c : ℝ} (hc : 0 < c) (hMass : m ≠ 0)
    (u : ℝ → EuclideanSpace ℝ (Fin 3)) (hSub : ∀ t, ‖u t‖ < c)
    (hEL : ∀ t, HasDerivAt (fun s => gradient (freeLagrangian m c) (u s)) 0 t) (t₀ t₁ : ℝ) :
    momentum m c (u t₀) = momentum m c (u t₁) ∧ u t₀ = u t₁ := by
  sorry

end Coelestis.SpecialRelativity
