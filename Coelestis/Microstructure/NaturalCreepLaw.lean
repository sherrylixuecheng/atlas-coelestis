import Coelestis.Elasticity.OrowanTaylor

/-!
# MK-46 · Natural creep law: strain rate proportional to the cube of the stress

**Theory.** Dislocation (power-law) creep combines three relations. The Orowan rate equation
`γ̇ = ρ b v̄` (EA-58, `Elasticity.OrowanTaylor`) gives the plastic shear rate from the dislocation
density `ρ`, the Burgers vector `b` and the mean dislocation velocity `v̄`. In steady state the
density is set by the flow stress through Taylor's relation `σ = α μ b √ρ` (EA-58), i.e.
`ρ = (σ / (α μ b))²`. If dislocation motion is controlled by climb, the velocity is linear in the
stress, `v = M σ`, with a climb mobility `M` (proportional to `D_v Ω / (k T)`). Together:

  `γ̇ = (M / (α² μ² b)) σ³`,

the "natural" creep law with stress exponent `3` (`hasDerivAt_plasticShear_naturalCreep`,
`orowanRate_naturalCreep`); doubling the stress multiplies the rate by eight
(`naturalCreepRate_smul`).

**Setting and assumptions.** The finite block model of EA-58: `N ≥ 1` straight parallel edge
dislocations in an `h × W` block with differentiable glide paths. The two scaling hypotheses are
explicit: `hTaylor` (the density obeys Taylor's relation at the applied stress `σ`) and `hClimb`
(every dislocation moves with the climb-controlled velocity `M σ`). Positivity of `α`, `μ`, `b`,
`h`, `W` is assumed.

**Version.** Steady state, all dislocations mobile at one velocity, linear climb mobility: the
exponent-3 law. Weertman's 1955 climb model (pile-ups at barriers, climb-limited release) yields a
higher exponent and is not this version.

**Not covered.** The temperature dependence of `M` (activation energy of self-diffusion), the
derivation of the climb velocity from vacancy diffusion, Weertman's pile-up model and observed
exponents 4–5, Harper–Dorn creep, primary (transient) creep and recovery–hardening balance.

**Proof sketch.** Reuse `hasDerivAt_plasticShear`; square Taylor's relation to get
`σ² = α² μ² b² ρ` and substitute.

Catalogue id: unassigned (new). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Microstructure

open Coelestis.Elasticity

/-- Natural creep rate `γ̇ = (M / (α² μ² b)) σ³`. -/
noncomputable def naturalCreepRate (α μ b M σ : ℝ) : ℝ := M / (α ^ 2 * μ ^ 2 * b) * σ ^ 3

/-- Taylor's relation inverted: if `σ = α μ b √ρ` with `ρ ≥ 0`, then
`ρ = σ² / (α μ b)²`. -/
theorem density_of_taylorStress {α μ b ρ σ : ℝ} (hα : 0 < α) (hμ : 0 < μ) (hb : 0 < b)
    (hρ : 0 ≤ ρ) (hTaylor : taylorStress α μ b ρ = σ) :
    ρ = σ ^ 2 / (α * μ * b) ^ 2 := by
  have hpos : (α * μ * b) ^ 2 ≠ 0 := by positivity
  rw [eq_div_iff hpos, ← hTaylor, taylorStress,
    show (α * μ * b * Real.sqrt ρ) ^ 2 = (α * μ * b) ^ 2 * Real.sqrt ρ ^ 2 by ring,
    Real.sq_sqrt hρ]
  ring

/-- **Natural creep law, scalar form.** With Taylor density and climb-controlled velocity
`v = M σ`, the Orowan rate `ρ b v` equals `(M / (α² μ² b)) σ³`. -/
theorem orowanRate_naturalCreep {α μ b ρ σ M v : ℝ} (hα : 0 < α) (hμ : 0 < μ) (hb : 0 < b)
    (hρ : 0 ≤ ρ) (hTaylor : taylorStress α μ b ρ = σ) (hClimb : v = M * σ) :
    ρ * b * v = naturalCreepRate α μ b M σ := by
  rw [density_of_taylorStress hα hμ hb hρ hTaylor, hClimb, naturalCreepRate]
  have : α * μ * b ≠ 0 := by positivity
  field_simp

/-- **Natural creep law for the dislocation block (EA-58 model).** If the dislocation density
`N / (h W)` of the block obeys Taylor's relation at stress `σ` and every dislocation glides with
the climb-controlled velocity `M σ`, the plastic shear rate is `(M / (α² μ² b)) σ³`. -/
theorem hasDerivAt_plasticShear_naturalCreep {N : ℕ} {b h W α μ M σ : ℝ}
    (x v : Fin N → ℝ → ℝ) (t : ℝ) (hN : N ≠ 0) (hh : 0 < h) (hW : 0 < W) (hα : 0 < α)
    (hμ : 0 < μ) (hb : 0 < b) (hGlide : ∀ i, HasDerivAt (x i) (v i t) t)
    (hTaylor : taylorStress α μ b (lineDensity N h W) = σ) (hClimb : ∀ i, v i t = M * σ) :
    HasDerivAt (fun s => plasticShear b h W (fun i => x i s))
      (naturalCreepRate α μ b M σ) t := by
  have hd := hasDerivAt_plasticShear (b := b) x v t hN hh.ne' hW.ne' hGlide
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hmean : meanGlide (fun i => v i t) = M * σ := by
    simp only [meanGlide, hClimb, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
  rw [hmean] at hd
  have hρ : 0 ≤ lineDensity N h W := by unfold lineDensity; positivity
  rwa [orowanRate_naturalCreep hα hμ hb hρ hTaylor rfl] at hd

/-- Stress exponent `3`: scaling the stress by `k` scales the creep rate by `k³`. -/
theorem naturalCreepRate_smul (α μ b M σ k : ℝ) :
    naturalCreepRate α μ b M (k * σ) = k ^ 3 * naturalCreepRate α μ b M σ := by
  simp only [naturalCreepRate]; ring

end Coelestis.Microstructure
