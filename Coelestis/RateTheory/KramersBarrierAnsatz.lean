import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Coelestis.RateTheory.KramersEscape

/-!
# RT-08 · Kramers' stationary barrier solution of the linearized Klein–Kramers equation (proof)

**Theory.** Kramers (1940, §5) computes the escape rate from a stationary solution of the
Klein–Kramers (Fokker–Planck) equation near the top of a parabolic barrier. Writing the density as
`ρ = e^{−βH} ξ` with `H = v²/2 − ω_b² q²/2` (mass one, barrier at `q = 0`), the stationary equation
for `ξ` is

  `v ∂_q ξ + ω_b² q ∂_v ξ = −γ v ∂_v ξ + (γ/β) ∂_v² ξ`.

Kramers' ansatz is `ξ(q, v) = ζ(v − a q)`. This module proves that the ansatz solves the equation
whenever `a = λ + γ`, `λ(λ + γ) = ω_b²` (the growing mode of RT-08.1) and
`γ ζ'' (u) = −β λ u ζ'(u)`, whose solutions are `ζ' ∝ exp(−β λ u²/(2γ))`.

**Setting and assumptions (explicit hypotheses).** Real `ω_b`, friction `γ`, inverse temperature
`β ≠ 0`; a growing rate `λ` with `λ(λ + γ) = ω_b²`; a twice-differentiable profile `ζ` solving the
Kramers profile equation. No sign condition is needed for the identity.

**Version.** Linearized barrier region only; the identity is exact there.

**Proof sketch.** With `u = v − a q`: `∂_q ξ = −a ζ'(u)`, `∂_v ξ = ζ'(u)`, `∂_v² ξ = ζ''(u)`. The
difference of the two sides is `ζ'(u) ((γ + λ − a) v + (ω_b² − λ a) q)`, which vanishes.

**Not covered (the remaining gap of RT-08).** The reduction of the Klein–Kramers equation for `ρ`
to the equation for `ξ`; the flux-over-population integrals: the barrier flux
`j = ∫ v e^{−βH(0,v)} ζ(v) dv` with `ζ(u) = ∫_{−∞}^u e^{−βλ s²/(2γ)} ds` (an integration by parts
and a Gaussian integral), the well population with `ζ` replaced by its limit `ζ(∞)` (the
quasi-stationary boundary condition, a modelling input), and their ratio
`√(λ/(λ + γ)) (ω_w/2π) e^{−βΔU}`, which is the `hFlux` hypothesis of RT-08.2; error bounds;
low-friction energy diffusion and turnover.

Catalogue id: RT-08 (new propositions RT-08.4 and RT-08.5). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.RateTheory

/-- **RT-08.4 · Kramers' ansatz solves the reduced stationary barrier equation.** For
`a = λ + γ` with `λ(λ + γ) = ω_b²` and a profile with `γ ζ'' = −β λ u ζ'`, the function
`ξ(q, v) = ζ(v − a q)` satisfies
`v ∂_q ξ + ω_b² q ∂_v ξ = −γ v ∂_v ξ + (γ/β) ∂_v² ξ` at every point. -/
theorem kramersBarrier_ansatz_stationary (ωBarrier γ β reactive : ℝ) (hβ : β ≠ 0)
    (hCharacteristic : reactive * (reactive + γ) = ωBarrier ^ 2)
    (ζ ζ' ζ'' : ℝ → ℝ) (hζ : ∀ u, HasDerivAt ζ (ζ' u) u) (hζ' : ∀ u, HasDerivAt ζ' (ζ'' u) u)
    (hProfile : ∀ u, γ * ζ'' u = -(β * reactive) * u * ζ' u) (q v : ℝ) :
    v * deriv (fun q' => ζ (v - (reactive + γ) * q')) q +
        ωBarrier ^ 2 * q * deriv (fun v' => ζ (v' - (reactive + γ) * q)) v =
      -γ * v * deriv (fun v' => ζ (v' - (reactive + γ) * q)) v +
        γ / β * deriv (deriv fun v' => ζ (v' - (reactive + γ) * q)) v := by
  -- derivatives of the composite in `q` and in `v`
  have hq : HasDerivAt (fun q' => ζ (v - (reactive + γ) * q'))
      (ζ' (v - (reactive + γ) * q) * -((reactive + γ) * 1)) q :=
    (hζ (v - (reactive + γ) * q)).comp q (((hasDerivAt_id' q).const_mul (reactive + γ)).const_sub v)
  have hv : ∀ v', HasDerivAt (fun v'' => ζ (v'' - (reactive + γ) * q))
      (ζ' (v' - (reactive + γ) * q) * 1) v' :=
    fun v' => (hζ (v' - (reactive + γ) * q)).comp v'
      ((hasDerivAt_id' v').sub_const ((reactive + γ) * q))
  have hdv : deriv (fun v'' => ζ (v'' - (reactive + γ) * q)) =
      fun v' => ζ' (v' - (reactive + γ) * q) := by
    funext v'
    rw [(hv v').deriv]
    ring
  have hvv : HasDerivAt (fun v' => ζ' (v' - (reactive + γ) * q))
      (ζ'' (v - (reactive + γ) * q) * 1) v :=
    (hζ' (v - (reactive + γ) * q)).comp v
      ((hasDerivAt_id' v).sub_const ((reactive + γ) * q))
  rw [hq.deriv, hdv, hvv.deriv]
  beta_reduce
  have hγζ : γ / β * ζ'' (v - (reactive + γ) * q) =
      -reactive * (v - (reactive + γ) * q) * ζ' (v - (reactive + γ) * q) := by
    rw [div_mul_eq_mul_div, hProfile (v - (reactive + γ) * q), div_eq_iff hβ]
    ring
  linear_combination -hγζ - q * ζ' (v - (reactive + γ) * q) * hCharacteristic

/-- **RT-08.5 · The Gaussian profile solves Kramers' profile equation.** For
`ζ'(u) = exp(−β λ u²/(2γ))` with `γ ≠ 0`, `γ ζ''(u) = −β λ u ζ'(u)`. -/
theorem kramersProfile_gaussian (γ β reactive : ℝ) (hγ : γ ≠ 0) (u : ℝ) :
    HasDerivAt (fun s => Real.exp (-(β * reactive) * s ^ 2 / (2 * γ)))
      (-(β * reactive) * u / γ * Real.exp (-(β * reactive) * u ^ 2 / (2 * γ))) u ∧
    γ * (-(β * reactive) * u / γ * Real.exp (-(β * reactive) * u ^ 2 / (2 * γ))) =
      -(β * reactive) * u * Real.exp (-(β * reactive) * u ^ 2 / (2 * γ)) := by
  refine ⟨?_, ?_⟩
  · have h := HasDerivAt.exp
      (((hasDerivAt_pow 2 u).const_mul (-(β * reactive))).div_const (2 * γ))
    convert h using 1
    field_simp
    ring
  · have h1 : γ * (-(β * reactive) * u / γ * Real.exp (-(β * reactive) * u ^ 2 / (2 * γ))) =
        -(β * reactive) * u * Real.exp (-(β * reactive) * u ^ 2 / (2 * γ)) * (γ / γ) := by
      ring
    rw [h1, div_self hγ, mul_one]

end Coelestis.RateTheory
