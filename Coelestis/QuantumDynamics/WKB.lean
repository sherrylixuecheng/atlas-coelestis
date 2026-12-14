import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# One-dimensional WKB residual and linear turning-point connection (QD-10)

For a scalar stationary equation ε²ψ″ = qψ, substituting ψ = A f(S/ε),
where f″ = κf, gives the leading equation q = κ(S′)². If the transport
equation 2A′S′ + AS″ = 0 holds, the remaining residual is ε²A″ f(S/ε).
Here κ = 1 gives exponential modes, and κ = -1 gives oscillatory modes.

For the exact linear potential q(x) = β(x - x₀), an affine change of
coordinate reduces the equation to the Airy equation. Assuming the leading
real-axis Airy asymptotics (DLMF 9.7.5, 9.7.7, 9.7.9 and 9.7.11), the
decaying and growing branches connect to sin(ζ + π/4) and cos(ζ + π/4)
with factors 2 and 1, respectively. The oscillatory error is measured
relative to the amplitude envelope, so nodes require no division by a
trigonometric function. The Airy asymptotics themselves, error control for
nonlinear potentials, and convergence of path integrals are outside this
scope.
-/

namespace Coelestis.QuantumDynamics

open Filter
open scoped Topology

/-- The scalar WKB ansatz satisfies the equation up to the amplitude-curvature
residual when its leading and transport equations hold at the point. -/
theorem wkb_residual {A S f f' : ℝ → ℝ} {x ε κ : ℝ} (hε : ε ≠ 0)
    (hA : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ A y)
    (hS : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ S y)
    (hA' : DifferentiableAt ℝ (deriv A) x)
    (hS' : DifferentiableAt ℝ (deriv S) x)
    (hf : ∀ z, HasDerivAt f (f' z) z)
    (hf' : HasDerivAt f' (κ * f (S x / ε)) (S x / ε))
    (hTransport : 2 * deriv A x * deriv S x + A x * deriv (deriv S) x = 0) :
    let ψ : ℝ → ℝ := fun y => A y * f (S y / ε)
    ε ^ 2 * deriv (deriv ψ) x - κ * deriv S x ^ 2 * ψ x =
      ε ^ 2 * deriv (deriv A) x * f (S x / ε) := by
  dsimp only
  have hPhase (y : ℝ) (hy : DifferentiableAt ℝ S y) :
      HasDerivAt (fun t => S t / ε) (deriv S y / ε) y :=
    hy.hasDerivAt.div_const ε
  have hFirst :
      deriv (fun y => A y * f (S y / ε)) =ᶠ[𝓝 x]
        fun y => deriv A y * f (S y / ε) + A y * (f' (S y / ε) * (deriv S y / ε)) := by
    filter_upwards [hA, hS] with y hyA hyS
    exact (hyA.hasDerivAt.mul ((hf _).comp y (hPhase y hyS))).deriv
  have hPhaseX := hPhase x (hS.self_of_nhds)
  have hModeX := (hf _).comp x hPhaseX
  have hMode'X := hf'.comp x hPhaseX
  have hTransport' := congrArg (fun z => z * (ε * f' (S x / ε))) hTransport
  erw [hFirst.deriv_eq,
    ((hA'.hasDerivAt.mul hModeX).add
      (hA.self_of_nhds.hasDerivAt.mul (hMode'X.mul (hS'.hasDerivAt.div_const ε)))).deriv]
  simp only [Pi.mul_apply, Function.comp_apply]
  field_simp
  linear_combination hTransport'

/-- A solution of the dimensionless Airy equation pulls back to the
stationary scalar equation for an exactly linear potential. -/
theorem airy_linear_turning_point {u : ℝ → ℝ} {ε α β x₀ : ℝ}
    (hScale : ε ^ 2 * α ^ 3 = β) (hu : Differentiable ℝ u)
    (hAiry : ∀ z, HasDerivAt (deriv u) (z * u z) z) (x : ℝ) :
    let ψ : ℝ → ℝ := fun y => u (α * (y - x₀))
    ε ^ 2 * deriv (deriv ψ) x = β * (x - x₀) * ψ x := by
  dsimp only
  have hCoord (y : ℝ) : HasDerivAt (fun t => α * (t - x₀)) α y := by
    simpa using ((hasDerivAt_id y).sub_const x₀).const_mul α
  have hFirst : deriv (fun y => u (α * (y - x₀))) =
      fun y => deriv u (α * (y - x₀)) * α :=
    deriv_eq fun y => (hu _).hasDerivAt.comp y (hCoord y)
  erw [hFirst, (((hAiry _).comp x (hCoord x)).mul_const α).deriv, ← hScale]
  ring

/-- The positive action in the dimensionless Airy coordinate on either side
of the turning point, parametrized by the positive distance r. -/
noncomputable def airyWkbAction (r : ℝ) : ℝ := (2 / 3) * r ^ (3 / 2 : ℝ)

/-- Connection for the two Airy branches, assuming their leading real-axis
profiles with common normalization c (normally 1 / √π). D and G
are the forbidden-side decaying and growing coefficients, respectively.
The positive-axis amplitudes are measured branchwise, since a growing mode
would otherwise mask a subdominant decaying mode. -/
theorem airy_wkb_connection (ai bi : ℝ → ℝ) {c : ℝ} (hc : c ≠ 0)
    (hAiPos : Tendsto (fun r : ℝ =>
      r ^ (1 / 4 : ℝ) * Real.exp (airyWkbAction r) * ai r) atTop (𝓝 (c / 2)))
    (hBiPos : Tendsto (fun r : ℝ =>
      r ^ (1 / 4 : ℝ) * Real.exp (-airyWkbAction r) * bi r) atTop (𝓝 c))
    (hAiNeg : Tendsto (fun r : ℝ =>
      r ^ (1 / 4 : ℝ) * ai (-r) - c * Real.sin (airyWkbAction r + Real.pi / 4))
      atTop (𝓝 0))
    (hBiNeg : Tendsto (fun r : ℝ =>
      r ^ (1 / 4 : ℝ) * bi (-r) - c * Real.cos (airyWkbAction r + Real.pi / 4))
      atTop (𝓝 0))
    (D G : ℝ) :
    let decay : ℝ → ℝ := fun z => (2 * D / c) * ai z
    let grow : ℝ → ℝ := fun z => (G / c) * bi z
    Tendsto (fun r : ℝ => r ^ (1 / 4 : ℝ) * Real.exp (airyWkbAction r) * decay r)
      atTop (𝓝 D) ∧
    Tendsto (fun r : ℝ => r ^ (1 / 4 : ℝ) * Real.exp (-airyWkbAction r) * grow r)
      atTop (𝓝 G) ∧
    Tendsto (fun r : ℝ =>
      r ^ (1 / 4 : ℝ) * (decay (-r) + grow (-r)) -
        (2 * D * Real.sin (airyWkbAction r + Real.pi / 4) +
          G * Real.cos (airyWkbAction r + Real.pi / 4))) atTop (𝓝 0) := by
  dsimp only
  have hDecay : (2 * D / c) * (c / 2) = D := by field_simp
  have hGrow : (G / c) * c = G := by field_simp
  constructor
  · convert hAiPos.const_mul (2 * D / c) using 1
    · funext r
      ring
    · rw [hDecay]
  constructor
  · convert hBiPos.const_mul (G / c) using 1
    · funext r
      ring
    · rw [hGrow]
  simpa only [mul_zero, zero_add] using
    ((hAiNeg.const_mul (2 * D / c)).add (hBiNeg.const_mul (G / c))).congr (fun r => by
      field_simp
      ring)

end Coelestis.QuantumDynamics
