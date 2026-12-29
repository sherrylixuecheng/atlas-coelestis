import Coelestis.ChemicalEngineering.TaylorArisNonuniform
import CoelestisTest.ChemicalEngineering.TaylorArisTransport

/-!
# Tests for Taylor–Aris dispersion with a nonuniform release (CE-12)

* Mass conservation and zeroth-moment relaxation are applied to the axial heat-kernel solution
  of round 2 (`a = 2`, `D = 1`, `U = 0`, so `κ = 1`); known answer: the section mass is `1` at
  `t = 1` and `t = 2`.
* The transport-level variance rate is applied to the same heat-kernel solution; known answer 2.
* The variance-rate theorem: an exact solution of all three radial moment equations with
  `a = 2`, `D = 1`, `U = 0`: `c₀ ≡ 1`, `c₁ ≡ 0`, `c₂ = 2 t`, with section mass `1`; known answer:
  the rate is `2 = 2 (D + 0)`.

No exact solution with a nonconstant zeroth moment is given: the source-free equation
`∂ₜ c₀ = κ ∂ₛ (s ∂ₛ c₀)` with no wall flux has no nonconstant polynomial solutions, and its
decaying modes are Bessel functions `J₀(2 √(λ s))`, not available in closed form here.
-/

set_option autoImplicit false

open Filter Set Function MeasureTheory
open scoped Topology

namespace Coelestis.ChemicalEngineering

open TaylorArisTransportTest

/-- Known answer: the section mass of the heat-kernel solution is `1`. -/
example : ∫ s in (0 : ℝ)..1, ∫ x, hk 2 x s = 1 := by
  simp [hk_mass two_pos]

/-- Mass conservation applies to the heat-kernel solution. -/
example : ∫ s in (0 : ℝ)..1, ∫ x, hk 1 x s = ∫ s in (0 : ℝ)..1, ∫ x, hk 2 x s :=
  taylor_aris_section_mass_conserved (by norm_num) witness one_pos two_pos

/-- Zeroth-moment relaxation applies to the heat-kernel solution. -/
example : ∫ s in (0 : ℝ)..1, ((∫ x, hk 2 x s) - ∫ σ in (0 : ℝ)..1, ∫ x, hk 1 x σ) ^ 2 ≤
    (∫ s in (0 : ℝ)..1, ((∫ x, hk 1 x s) - ∫ σ in (0 : ℝ)..1, ∫ x, hk 1 x σ) ^ 2) *
      Real.exp (-(2 * (4 * 1 / 2 ^ 2) * (2 - 1))) :=
  taylor_aris_zeroth_moment_relaxation (by norm_num) witness one_pos one_le_two

private lemma w₀ : TaylorArisRadialMoment (4 * 1 / 2 ^ 2) (fun _ _ => 0)
    (fun _ _ => 1) (fun _ _ => 0) (fun _ _ => 0) where
  cont := continuousOn_const
  cont_t := continuousOn_const
  hasDerivAt_t := fun t _ _ _ => hasDerivAt_const t (1 : ℝ)
  cont_s := fun _ _ => continuousOn_const
  hasDerivAt_s := fun _ _ s _ => hasDerivAt_const s (1 : ℝ)
  flux_differentiable := fun _ _ s _ => by simp
  transport := fun _ _ s _ => by simp
  wall := fun _ _ => rfl

private lemma w₁ : TaylorArisRadialMoment (4 * 1 / 2 ^ 2)
    (fun t s => (0 + taylorArisShear 0 s) * (fun _ _ => (1 : ℝ)) t s)
    (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) where
  cont := continuousOn_const
  cont_t := continuousOn_const
  hasDerivAt_t := fun t _ _ _ => hasDerivAt_const t (0 : ℝ)
  cont_s := fun _ _ => continuousOn_const
  hasDerivAt_s := fun _ _ s _ => hasDerivAt_const s (0 : ℝ)
  flux_differentiable := fun _ _ s _ => by simp
  transport := fun _ _ s _ => by simp [taylorArisShear]
  wall := fun _ _ => rfl

private lemma w₂ : TaylorArisRadialMoment (4 * 1 / 2 ^ 2)
    (fun t s => 2 * (0 + taylorArisShear 0 s) * (fun _ _ => (0 : ℝ)) t s +
      2 * 1 * (fun _ _ => (1 : ℝ)) t s)
    (fun t _ => 2 * t) (fun _ _ => 2) (fun _ _ => 0) where
  cont := (continuous_const.mul continuous_fst).continuousOn
  cont_t := continuousOn_const
  hasDerivAt_t := fun t _ _ _ => by simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
  cont_s := fun _ _ => continuousOn_const
  hasDerivAt_s := fun t _ s _ => hasDerivAt_const s (2 * t)
  flux_differentiable := fun _ _ s _ => by simp
  transport := fun _ _ s _ => by simp [taylorArisShear]
  wall := fun _ _ => rfl

/-- Known answer: for `c₀ ≡ 1`, `c₁ ≡ 0`, `c₂ = 2 t` the variance rate is
`2 (D + a² U² / (48 D)) = 2`. -/
example : Tendsto (deriv fun t : ℝ => (∫ _ in (0 : ℝ)..1, 2 * t) - (∫ _ in (0 : ℝ)..1, (0 : ℝ)) ^ 2)
    atTop (𝓝 2) := by
  have h := taylor_aris_variance_rate_of_nonuniform_moments (a := 2) (D := 1) (U := 0)
    two_pos one_pos w₀ w₁ w₂ one_pos (by simp)
  convert h using 2
  norm_num

/-- Known answer at the transport level: for the heat-kernel solution (`U = 0`, `D = 1`) the
variance rate tends to `2`. -/
example : Tendsto (deriv fun t => (∫ s in (0 : ℝ)..1, ∫ x, x ^ 2 * hk t x s) -
    (∫ s in (0 : ℝ)..1, ∫ x, x * hk t x s) ^ 2) atTop (𝓝 2) := by
  have h := taylor_aris_variance_rate_of_transport_nonuniform (a := 2) (D := 1) (U := 0)
    two_pos one_pos witness one_pos (by simp [hk_mass one_pos])
  convert h using 2
  norm_num

end Coelestis.ChemicalEngineering
