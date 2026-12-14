import Englib.Materials.GrainSize
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# EA-13 · Hall–Petch relation from dislocation pile-ups (statement)

**Theory.** Dislocations emitted by a source inside a grain of size `d` glide under the resolved
shear stress `τ` and pile up against the grain boundary (Hall 1951, Petch 1953). The pile-up model
used here takes as an input that `n = κ τ d / (μ b)` dislocations are held in the pile-up
(shear modulus `μ`, Burgers vector magnitude `b`, geometric constant `κ > 0`) and that the stress
at its tip is concentrated to `n τ`. Slip is transmitted into the next grain when the tip stress
reaches a critical value `τ*`, `n τ = τ*`, where the resolved stress is the applied stress less
the lattice friction stress, `τ = τ_a − τ₀`. Solving for `τ_a` gives the Hall–Petch relation

  `τ_y = τ₀ + (τ* μ b / κ)^{1/2} d^{−1/2}`,

so the yield stress falls strictly as the grain size grows. For `τ₀ < τ_a < τ_y` the tip stress
is below `τ*` (no transmission) and for `τ_a > τ_y` it exceeds `τ*`, so `τ_y` is exactly the
threshold stress.

**Setting and assumptions.** Assumption-based, scalar. Positivity of `κ`, `μ`, `b`, `τ*` and `d`
is an explicit hypothesis. The pile-up count `n = κ τ d / (μ b)` and the tip stress `n τ` are the
model inputs; `n` is treated as a real number (no rounding to an integer). Transmission is defined
as `n τ = τ*` together with a positive resolved stress `τ > 0` (a pile-up forms only when the
dislocations are pushed against the boundary; without it the negative root `τ = −√(τ* μ b /(κ d))`
would also solve `n τ = τ*`). The yield stress is written with Englib's
`Englib.GrainSize.yieldStress τ₀ k d = τ₀ + k / √d`, with the Hall–Petch coefficient
`k = √(τ* μ b / κ)`; `hallPetch_rpow` restates it with real powers `(·)^{1/2}` and `d^{−1/2}`.
Stresses are shear stresses; converting to a tensile yield stress (Taylor or Schmid factor) is
outside the scope.

**Not covered here.** The Eshelby–Frank–Nabarro (1951) derivation of the pile-up count
`n = κ τ d / (μ b)` from the equilibrium of discrete edge or screw dislocations in a single-ended
pile-up (with `κ = π(1 − ν)/2` or `π/2` and length `d/2`) is not derived; it is assumed. Also not
covered: the tip-stress concentration `n τ` as a consequence of elasticity, the mechanism of slip
transmission (activation of a source in the neighbouring grain), the Peach–Koehler force (EA-11),
polycrystal averaging, the inverse Hall–Petch regime of nanocrystalline grains, and temperature or
strain-rate dependence.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/Elasticity/HallPetch.lean` under the same names.
-/

namespace Coelestis.Elasticity

/-- Number of dislocations `n = κ τ d / (μ b)` in a pile-up of a grain of size `d` under the
resolved shear stress `τ` (model input; `κ` geometric constant, `μ` shear modulus, `b` Burgers
vector magnitude). -/
noncomputable def pileUpCount (κ μ b τ d : ℝ) : ℝ := κ * τ * d / (μ * b)

/-- Stress `n τ` at the tip of the pile-up (model input). -/
noncomputable def pileUpTipStress (κ μ b τ d : ℝ) : ℝ := pileUpCount κ μ b τ d * τ

/-- Slip is transmitted at applied stress `τa`: the resolved stress `τ = τa − τ₀` is positive and
the tip stress of the pile-up equals the critical stress `τ*`. -/
def SlipTransmits (κ μ b τ₀ τstar d τa : ℝ) : Prop :=
  0 < τa - τ₀ ∧ pileUpTipStress κ μ b (τa - τ₀) d = τstar

/-- Hall–Petch coefficient `k = (τ* μ b / κ)^{1/2}`. -/
noncomputable def hallPetchCoefficient (κ μ b τstar : ℝ) : ℝ := Real.sqrt (τstar * μ * b / κ)

/-- Hall–Petch yield stress `τ_y = τ₀ + k / √d`, via Englib's `GrainSize.yieldStress`. -/
noncomputable def hallPetchYield (κ μ b τ₀ τstar d : ℝ) : ℝ :=
  Englib.GrainSize.yieldStress τ₀ (hallPetchCoefficient κ μ b τstar) d

/-- **Hall–Petch relation.** Slip is transmitted at applied stress `τa` if and only if
`τa = τ₀ + (τ* μ b / κ)^{1/2} d^{−1/2}`. -/
theorem slipTransmits_iff {κ μ b τ₀ τstar d τa : ℝ} (hκ : 0 < κ) (hμ : 0 < μ) (hb : 0 < b)
    (hτstar : 0 < τstar) (hd : 0 < d) :
    SlipTransmits κ μ b τ₀ τstar d τa ↔ τa = hallPetchYield κ μ b τ₀ τstar d := by
  sorry

/-- The Hall–Petch yield stress in real-power form `τ₀ + (τ* μ b / κ)^{1/2} · d^{−1/2}`. -/
theorem hallPetch_rpow {κ μ b τ₀ τstar d : ℝ} (hd : 0 < d) :
    hallPetchYield κ μ b τ₀ τstar d =
      τ₀ + (τstar * μ * b / κ) ^ (1 / 2 : ℝ) * d ^ (-(1 / 2) : ℝ) := by
  sorry

/-- Below the Hall–Petch stress the tip stress is below `τ*`: for `τa > τ₀`,
`n τ < τ*` iff `τa < τ_y`. -/
theorem pileUpTipStress_lt_iff {κ μ b τ₀ τstar d τa : ℝ} (hκ : 0 < κ) (hμ : 0 < μ) (hb : 0 < b)
    (hτstar : 0 < τstar) (hd : 0 < d) (hτa : τ₀ < τa) :
    pileUpTipStress κ μ b (τa - τ₀) d < τstar ↔ τa < hallPetchYield κ μ b τ₀ τstar d := by
  sorry

/-- **Smaller grains, stronger metal.** The Hall–Petch yield stress is strictly decreasing in
the grain size `d > 0`. -/
theorem hallPetchYield_strictAntiOn {κ μ b τ₀ τstar : ℝ} (hκ : 0 < κ) (hμ : 0 < μ) (hb : 0 < b)
    (hτstar : 0 < τstar) :
    StrictAntiOn (fun d => hallPetchYield κ μ b τ₀ τstar d) (Set.Ioi 0) := by
  sorry

end Coelestis.Elasticity
