import Mathlib

/-!
# PP-13 · Two-loop invariance under an odd change of coupling

Near zero coupling write the beta function as
`b₀ g³ + b₁ g⁵ + g⁷ rβ(g)`. A scheme change has expansion
`F(g) = g + a g³ + g⁵ rF(g)` and the corresponding derivative expansion.
Under the supplied differentiability and continuity of the remainders
at zero, the chain-rule vector field `F'(g) β(g)`, expressed along the
new coupling values, has the same cubic and quintic coefficients.
A polynomial factorization gives the exact seventh-order remainder,
and division by the powers of the new coupling identifies the
coefficients as limits.

This treats a local scalar perturbative reparameterization.
Computing the coefficients from a regularized Yang–Mills theory is a
separate task. For the original two-loop computation, see Caswell,
Phys. Rev. Lett. 33, 244 (1974), DOI 10.1103/PhysRevLett.33.244.
-/

set_option autoImplicit false

open Filter Set
open scoped Topology

namespace Coelestis.ParticlePhysics

theorem beta_scheme_two_loop_factor (g a b₀ b₁ rF rD rβ : ℝ) :
    let u := a + g ^ 2 * rF
    let p := 1 + g ^ 2 * u
    let F := g * p
    (1 + 3 * a * g ^ 2 + g ^ 4 * rD) * (b₀ * g ^ 3 + b₁ * g ^ 5 + g ^ 7 * rβ) -
      (b₀ * F ^ 3 + b₁ * F ^ 5) =
        g ^ 7 * (rβ + 3 * a * (b₁ + g ^ 2 * rβ) +
          rD * (b₀ + g ^ 2 * (b₁ + g ^ 2 * rβ)) -
          b₀ * (3 * rF + 3 * u ^ 2 + g ^ 2 * u ^ 3) -
          b₁ * u * (p ^ 4 + p ^ 3 + p ^ 2 + p + 1)) := by
  sorry

theorem beta_scheme_two_loop_limits (F β rF rD rβ : ℝ → ℝ) (a b₀ b₁ : ℝ)
    (hFcont : ContinuousAt rF 0) (hDcont : ContinuousAt rD 0) (hβcont : ContinuousAt rβ 0)
    (hF : ∀ᶠ g in 𝓝[≠] (0 : ℝ), F g = g + a * g ^ 3 + g ^ 5 * rF g)
    (hD : ∀ᶠ g in 𝓝[≠] (0 : ℝ), HasDerivAt F (1 + 3 * a * g ^ 2 + g ^ 4 * rD g) g)
    (hβ : ∀ᶠ g in 𝓝[≠] (0 : ℝ), β g = b₀ * g ^ 3 + b₁ * g ^ 5 + g ^ 7 * rβ g) :
    Tendsto (fun g => deriv F g * β g / (F g) ^ 3) (𝓝[≠] (0 : ℝ)) (𝓝 b₀) ∧
      Tendsto (fun g => (deriv F g * β g - b₀ * (F g) ^ 3) / (F g) ^ 5)
        (𝓝[≠] (0 : ℝ)) (𝓝 b₁) := by
  sorry

end Coelestis.ParticlePhysics
