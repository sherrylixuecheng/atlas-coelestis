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
  dsimp only
  ring

theorem beta_scheme_two_loop_limits (F β rF rD rβ : ℝ → ℝ) (a b₀ b₁ : ℝ)
    (hFcont : ContinuousAt rF 0) (hDcont : ContinuousAt rD 0) (hβcont : ContinuousAt rβ 0)
    (hF : ∀ᶠ g in 𝓝[≠] (0 : ℝ), F g = g + a * g ^ 3 + g ^ 5 * rF g)
    (hD : ∀ᶠ g in 𝓝[≠] (0 : ℝ), HasDerivAt F (1 + 3 * a * g ^ 2 + g ^ 4 * rD g) g)
    (hβ : ∀ᶠ g in 𝓝[≠] (0 : ℝ), β g = b₀ * g ^ 3 + b₁ * g ^ 5 + g ^ 7 * rβ g) :
    Tendsto (fun g => deriv F g * β g / (F g) ^ 3) (𝓝[≠] (0 : ℝ)) (𝓝 b₀) ∧
      Tendsto (fun g => (deriv F g * β g - b₀ * (F g) ^ 3) / (F g) ^ 5)
        (𝓝[≠] (0 : ℝ)) (𝓝 b₁) := by
  let u (g : ℝ) := a + g^2 * rF g
  let p (g : ℝ) := 1 + g^2 * u g
  let D (g : ℝ) := 1 + 3 * a * g^2 + g^4 * rD g
  let B (g : ℝ) := b₀ + g^2 * (b₁ + g^2 * rβ g)
  let R (g : ℝ) := rβ g + 3 * a * (b₁ + g^2 * rβ g) + rD g * B g -
    b₀ * (3 * rF g + 3 * u g^2 + g^2 * u g^3) -
    b₁ * u g * (p g^4 + p g^3 + p g^2 + p g + 1)
  have hPcont : ContinuousAt p 0 := by dsimp [p, u]; fun_prop
  have hD' : ContinuousAt D 0 := by dsimp [D]; fun_prop
  have hB : ContinuousAt B 0 := by dsimp [B]; fun_prop
  have hg : ContinuousAt (fun g : ℝ => g) 0 := continuousAt_id
  have hU : ContinuousAt u 0 := continuousAt_const.add ((hg.pow 2).mul hFcont)
  have hSmallB : ContinuousAt (fun g => b₁ + g ^ 2 * rβ g) 0 :=
    continuousAt_const.add ((hg.pow 2).mul hβcont)
  have hCubicCorrection :
      ContinuousAt (fun g => 3 * rF g + 3 * u g ^ 2 + g ^ 2 * u g ^ 3) 0 :=
    ((continuousAt_const.mul hFcont).add (continuousAt_const.mul (hU.pow 2))).add
      ((hg.pow 2).mul (hU.pow 3))
  have hQuinticFactor : ContinuousAt (fun g => p g ^ 4 + p g ^ 3 + p g ^ 2 + p g + 1) 0 :=
    ((((hPcont.pow 4).add (hPcont.pow 3)).add (hPcont.pow 2)).add hPcont).add continuousAt_const
  have hR : ContinuousAt R 0 :=
    (((hβcont.add (continuousAt_const.mul hSmallB)).add (hDcont.mul hB)).sub
      (continuousAt_const.mul hCubicCorrection)).sub
      ((continuousAt_const.mul hU).mul hQuinticFactor)
  have hPzero : p 0 = 1 := by simp [p]
  have hPzero_ne : p 0 ≠ 0 := hPzero.symm ▸ one_ne_zero
  have hPne : ∀ᶠ g in 𝓝[≠] (0 : ℝ), p g ≠ 0 := by
    have hP := hPcont.tendsto.mono_left
      (show 𝓝[≠] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    rw [hPzero] at hP
    exact (hP.eventually (Ioi_mem_nhds zero_lt_one)).mono fun g hg => (show 0 < p g from hg).ne'
  have h₃ : ContinuousAt (fun g => D g * B g / p g^3) 0 :=
    (hD'.mul hB).div (hPcont.pow 3) (pow_ne_zero 3 hPzero_ne)
  have h₅ : ContinuousAt (fun g => b₁ + g^2 * R g / p g^5) 0 :=
    continuousAt_const.add (((hg.pow 2).mul hR).div (hPcont.pow 5) (pow_ne_zero 5 hPzero_ne))
  have hEq₃ : ∀ᶠ g in 𝓝[≠] (0 : ℝ), D g * B g / p g^3 = deriv F g * β g / (F g)^3 := by
    filter_upwards [self_mem_nhdsWithin, hF, hD, hβ, hPne] with g hg hFg hDg hβg hpg
    have hg0 : g ≠ 0 := hg
    have hFp : F g = g * p g := by rw [hFg]; dsimp [p, u]; ring
    have hBp : β g = g^3 * B g := by rw [hβg]; dsimp [B]; ring
    rw [hFp, hBp, hDg.deriv, mul_pow]
    change D g * B g / p g^3 = D g * (g^3 * B g) / (g^3 * p g^3)
    field_simp [hg0, hpg] <;> ring
  have hEq₅ : ∀ᶠ g in 𝓝[≠] (0 : ℝ), b₁ + g^2 * R g / p g^5 =
      (deriv F g * β g - b₀ * (F g)^3) / (F g)^5 := by
    filter_upwards [self_mem_nhdsWithin, hF, hD, hβ, hPne] with g hg hFg hDg hβg hpg
    have hg0 : g ≠ 0 := hg
    have hFp : F g = g * p g := by rw [hFg]; dsimp [p, u]; ring
    have hFactor : deriv F g * β g - (b₀ * (F g)^3 + b₁ * (F g)^5) = g^7 * R g := by
      rw [hFp, hDg.deriv, hβg]
      exact beta_scheme_two_loop_factor g a b₀ b₁ (rF g) (rD g) (rβ g)
    have hNum : deriv F g * β g - b₀ * (F g)^3 = b₁ * (F g)^5 + g^7 * R g := by
      linarith only [hFactor]
    rw [hNum, hFp, mul_pow]
    field_simp [hg0, hpg] <;> ring
  constructor
  · have h := (h₃.tendsto.mono_left
      (show 𝓝[≠] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)).congr' hEq₃
    simpa [D, B, hPzero] using h
  · have h := (h₅.tendsto.mono_left
      (show 𝓝[≠] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)).congr' hEq₅
    simpa [hPzero] using h

end Coelestis.ParticlePhysics
