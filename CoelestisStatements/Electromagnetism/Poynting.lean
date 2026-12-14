import Physlib.SpaceAndTime.Space.Derivatives.Curl
import Physlib.SpaceAndTime.Space.Derivatives.Div
import Physlib.Electromagnetism.ThreeDimension.MaxwellEquations

/-!
# EL-11 · Poynting theorem (electromagnetic energy conservation) (statement)

**Theory.** The energy stored in an electromagnetic field is conserved locally, up to the work the
field does on charges. With the energy density and the Poynting vector (energy flux)

  `u = (ε₀ |E|² + |B|² / μ₀) / 2`,  `S = (1/μ₀) E × B`,

Maxwell's two dynamical equations, Faraday's law `∂ₜB = −∇ × E` and the Ampère–Maxwell law
`∇ × B = μ₀ J + μ₀ ε₀ ∂ₜE`, imply at every point and instant

  `∂ₜu + ∇ · S = −J · E`:

the energy density at a point falls by the energy flowing out through the Poynting flux plus the
Joule power `J · E` transferred to the moving charges. The key vector identity is
`∇ · (E × B) = B · (∇ × E) − E · (∇ × B)`; the time derivative of `u` is
`ε₀ E · ∂ₜE + B · ∂ₜB / μ₀`.

**Setting.** Fields are functions `Time → Space → EuclideanSpace ℝ (Fin 3)` with physlib's `Time`
and `Space` (= `Space 3`, flat Euclidean 3-space with a fixed origin and basis), physlib's vector
calculus `∇ ⨯` (curl), `∇ ⬝` (divergence) and `∂ₜ` (time derivative, `fderiv … t 1`), exactly the
conventions in which physlib states Maxwell's equations
(`Electromagnetism.ThreeDimension.faradayLaw`, `ampereLaw`). The cross product is Mathlib's
`crossProduct` (`⨯₃`) on the coordinate vectors, as in EL-13 (`Electromagnetism/Larmor`). SI units
with real parameters `ε₀` and `μ₀ ≠ 0` (no sign is needed, so the identity also holds for a linear,
homogeneous, isotropic medium with constants `ε`, `μ` in their place). The theorem is **pointwise**:
it holds at one `(t, x)` assuming only that `E` and `B` are differentiable there in `x` (at fixed
`t`) and in `t` (at fixed `x`), and that Faraday's and Ampère–Maxwell's laws hold at that point.
This is weaker than the usual "C¹ fields" assumption. The current density `J` is arbitrary. Gauss's
laws are not needed. `poynting_theorem_of_isExtrema` instantiates the theorem for every smooth
solution of physlib's Maxwell equations (an electromagnetic potential extremizing the Maxwell
action with a smooth source in vacuum), so the hypotheses are met by actual Maxwell fields.

**Not covered here.** The integrated form over a region (`d/dt ∫_V u + ∮_{∂V} S · dA = −∫_V J · E`,
which needs the divergence theorem), dispersive or anisotropic media (`D`, `H`, `∂ₜD · E`), time
averages and the complex Poynting vector, momentum conservation (the Maxwell stress tensor), the
non-uniqueness of `S` (adding a curl), the relativistic energy–momentum tensor, and quantum
electrodynamics.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/Electromagnetism/Poynting.lean` under the same names, and
`lake comparator` checks that they prove exactly these statements. Catalogue id EL-11 (propositions
EL-11.1 – EL-11.4).
-/

namespace Coelestis.Electromagnetism

open Space Time Matrix
open scoped InnerProductSpace

/-- The energy density of the electromagnetic field, `u = (ε₀ |E|² + |B|² / μ₀) / 2`. -/
noncomputable def emEnergyDensity (ε₀ μ₀ : ℝ) (E B : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (ε₀ * ‖E‖ ^ 2 + ‖B‖ ^ 2 / μ₀) / 2

/-- The Poynting vector (electromagnetic energy flux density) `S = (1/μ₀) E × B`. -/
noncomputable def emPoyntingVector (μ₀ : ℝ) (E B : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  (1 / μ₀) • WithLp.toLp 2 (E.ofLp ⨯₃ B.ofLp)

/-- EL-11.1 · The divergence of a cross product:
`∇ · (E × B) = B · (∇ × E) − E · (∇ × B)` at any point where both fields are differentiable. -/
theorem div_cross (E B : Space → EuclideanSpace ℝ (Fin 3)) {x : Space}
    (hE : DifferentiableAt ℝ E x) (hB : DifferentiableAt ℝ B x) :
    (∇ ⬝ (fun y => WithLp.toLp 2 ((E y).ofLp ⨯₃ (B y).ofLp))) x =
      ⟪B x, (∇ ⨯ E) x⟫_ℝ - ⟪E x, (∇ ⨯ B) x⟫_ℝ := by
  sorry

/-- EL-11.2 · The rate of change of the field energy density:
`∂ₜu = ε₀ E · ∂ₜE + B · ∂ₜB / μ₀` at any instant where both fields are differentiable. -/
theorem deriv_emEnergyDensity (ε₀ μ₀ : ℝ) {E B : Time → EuclideanSpace ℝ (Fin 3)} {t : Time}
    (hE : DifferentiableAt ℝ E t) (hB : DifferentiableAt ℝ B t) :
    ∂ₜ (fun s => emEnergyDensity ε₀ μ₀ (E s) (B s)) t =
      ε₀ * ⟪E t, ∂ₜ E t⟫_ℝ + ⟪B t, ∂ₜ B t⟫_ℝ / μ₀ := by
  sorry

/-- EL-11.3 · Poynting's theorem, pointwise: if `E` and `B` satisfy Faraday's law
`∇ × E = −∂ₜB` and the Ampère–Maxwell law `∇ × B = μ₀ J + μ₀ ε₀ ∂ₜE` at `(t, x)`, then
`∂ₜu + ∇ · S = −J · E` there. -/
theorem poynting_theorem {ε₀ μ₀ : ℝ} (hμ₀ : μ₀ ≠ 0)
    (E B J : Time → Space → EuclideanSpace ℝ (Fin 3)) (t : Time) (x : Space)
    (hEx : DifferentiableAt ℝ (E t) x) (hBx : DifferentiableAt ℝ (B t) x)
    (hEt : DifferentiableAt ℝ (fun s => E s x) t) (hBt : DifferentiableAt ℝ (fun s => B s x) t)
    (hFaraday : (∇ ⨯ E t) x = -∂ₜ (fun s => B s x) t)
    (hAmpere : (∇ ⨯ B t) x = μ₀ • J t x + μ₀ • ε₀ • ∂ₜ (fun s => E s x) t) :
    ∂ₜ (fun s => emEnergyDensity ε₀ μ₀ (E s x) (B s x)) t +
        (∇ ⬝ (fun y => emPoyntingVector μ₀ (E t y) (B t y))) x =
      -⟪J t x, E t x⟫_ℝ := by
  sorry

open _root_.Electromagnetism _root_.Electromagnetism.ElectromagneticPotential ContDiff in
/-- EL-11.4 · Poynting's theorem for Maxwell fields: for a smooth electromagnetic potential `V` in
vacuum `𝓕` that extremizes the Maxwell action with a smooth four-current `J₄` (physlib's
`IsExtrema`), its electric and magnetic fields satisfy `∂ₜu + ∇ · S = −J · E` everywhere. -/
theorem poynting_theorem_of_isExtrema (𝓕 : FreeSpace) (V : ElectromagneticPotential 3)
    (J₄ : LorentzCurrentDensity 3) (hExt : IsExtrema 𝓕 V J₄) (hV : ContDiff ℝ ∞ V)
    (hJ : ContDiff ℝ ∞ J₄) (t : Time) (x : Space) :
    ∂ₜ (fun s => emEnergyDensity 𝓕.ε₀ 𝓕.μ₀ (V.electricField 𝓕.c s x)
          (V.magneticField 𝓕.c s x)) t +
        (∇ ⬝ (fun y => emPoyntingVector 𝓕.μ₀ (V.electricField 𝓕.c t y)
          (V.magneticField 𝓕.c t y))) x =
      -⟪J₄.currentDensity 𝓕.c t x, V.electricField 𝓕.c t x⟫_ℝ := by
  sorry

end Coelestis.Electromagnetism
