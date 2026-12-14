import ChemPaperLib.ComputationalChemistry.MolecularDynamics

/-!
# MD-04 · Shadow Hamiltonian of velocity Verlet for the harmonic oscillator (statement)

**Theory.** Backward error analysis explains why a symplectic integrator such as velocity Verlet
shows no drift in the energy over very long runs: the numerical trajectory is (up to exponentially
small terms) the exact trajectory of a nearby *shadow* (modified) Hamiltonian `H̃ = H + O(h²)`, so the
true energy only oscillates within `O(h²)` of its initial value. For the harmonic oscillator this
holds exactly, with no remainder, and can be checked by algebra on the 2×2 one-step map.

**Setting.** One degree of freedom, unit mass, Hamiltonian `H(q, p) = p²/2 + ω² q²/2`, force
`F(q) = −ω² q`. One step of size `h` is velocity Verlet in the kick–drift–kick form of the vendored
FormalChem module `ChemPaperLib.ComputationalChemistry.MolecularDynamics` (the import behind MD-01 and
MD-02): `verletStep m F h = kick(h/2) ∘ drift(h) ∘ kick(h/2)`, here with `m = 1` and phase space
`Phase (Fin 1)`, i.e. positions and momenta are both reported at the integer times `t = n h`
(not the staggered leapfrog convention). Explicitly
`q' = (1 − h²ω²/2) q + h p`, `p' = (1 − h²ω²/2) p − h ω² (1 − h²ω²/4) q`.

The shadow Hamiltonian is `H̃(q, p) = p²/2 + (ω²/2)(1 − h²ω²/4) q²`. In this convention it is the
quadratic form in the catalogue entry (equivalently `p²/(2(1 − h²ω²/4)) + ω² q²/2` up to the constant
factor `1 − h²ω²/4`); for position Verlet (drift–kick–drift) the factor would instead sit on `p²`.

**Results.**
* `shadowEnergy_verletStep`, `shadowEnergy_iterate`: `H̃` is conserved exactly by one step and by
  `n` steps, for every real `h` and `ω` (no step-size condition is needed for this algebraic fact).
* `energy_error_le`: under the linear stability condition `h²ω² < 4` (i.e. `|hω| < 2`), for every
  `n`, `|H(qₙ, pₙ) − H(q₀, p₀)| ≤ h²ω²/(4 − h²ω²) · H(q₀, p₀)`. The constant blows up as
  `|hω| → 2`, so a uniform `O(h²)` constant needs `|hω|` bounded away from `2`:
* `energy_error_le_half`: if `h²ω² ≤ 2` (i.e. `|hω| ≤ √2`), then
  `|H(qₙ, pₙ) − H(q₀, p₀)| ≤ (h²ω²/2) · H(q₀, p₀)` for every `n`.

**Not covered here.** The general backward-error-analysis theorem (Benettin–Giorgilli,
Hairer–Lubich, Reich): existence of a modified Hamiltonian as an asymptotic series for nonlinear
analytic Hamiltonians, the exponentially small remainder over exponentially long times, and its
application to other symplectic methods. Also not covered: several degrees of freedom or
non-unit masses, the unstable regime `|hω| ≥ 2`, and the staggered (half-step momentum) convention.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/ClassicalDynamics/ShadowHamiltonian.lean` under the same names.
Catalogue id MD-04 (propositions MD-04.1–MD-04.4).
-/

namespace Coelestis.ClassicalDynamics

open ChemPaperLib.ComputationalChemistry.MolecularDynamics

noncomputable section

/-- Harmonic restoring force `F(q) = −ω² q` on one coordinate. -/
def hoForce (ω : ℝ) : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun q => -(ω ^ 2) • q

/-- One velocity-Verlet step of size `h` for the unit-mass harmonic oscillator, using the vendored
FormalChem `verletStep` (kick `h/2`, drift `h`, kick `h/2`). -/
def hoVerlet (ω h : ℝ) : Phase (Fin 1) → Phase (Fin 1) := verletStep (fun _ => 1) (hoForce ω) h

/-- The true energy `H(q, p) = p²/2 + ω² q²/2`. -/
def hoEnergy (ω : ℝ) (z : Phase (Fin 1)) : ℝ := z.2 0 ^ 2 / 2 + ω ^ 2 * z.1 0 ^ 2 / 2

/-- The shadow energy `H̃(q, p) = p²/2 + (ω²/2)(1 − h²ω²/4) q²`. -/
def shadowEnergy (ω h : ℝ) (z : Phase (Fin 1)) : ℝ :=
  z.2 0 ^ 2 / 2 + ω ^ 2 / 2 * (1 - h ^ 2 * ω ^ 2 / 4) * z.1 0 ^ 2

/-- **Exact conservation, one step.** Velocity Verlet conserves the shadow energy `H̃` exactly. -/
theorem shadowEnergy_verletStep (ω h : ℝ) (z : Phase (Fin 1)) :
    shadowEnergy ω h (hoVerlet ω h z) = shadowEnergy ω h z := by
  sorry

/-- **Exact conservation, all times.** After any number `n` of steps, `H̃` is unchanged. -/
theorem shadowEnergy_iterate (ω h : ℝ) (n : ℕ) (z : Phase (Fin 1)) :
    shadowEnergy ω h ((hoVerlet ω h)^[n] z) = shadowEnergy ω h z := by
  sorry

/-- **Bounded energy error for all times.** Under the stability condition `h²ω² < 4`, the true
energy after `n` steps differs from the initial energy by at most `h²ω²/(4 − h²ω²)` times the initial
energy, uniformly in `n`. -/
theorem energy_error_le (ω h : ℝ) (hStab : h ^ 2 * ω ^ 2 < 4) (n : ℕ) (z : Phase (Fin 1)) :
    |hoEnergy ω ((hoVerlet ω h)^[n] z) - hoEnergy ω z| ≤
      h ^ 2 * ω ^ 2 / (4 - h ^ 2 * ω ^ 2) * hoEnergy ω z := by
  sorry

/-- **Uniform `O(h²)` energy error.** If `h²ω² ≤ 2`, then for every `n` the energy error is at most
`(h²ω²/2) · H(q₀, p₀)`. -/
theorem energy_error_le_half (ω h : ℝ) (hStab : h ^ 2 * ω ^ 2 ≤ 2) (n : ℕ) (z : Phase (Fin 1)) :
    |hoEnergy ω ((hoVerlet ω h)^[n] z) - hoEnergy ω z| ≤ h ^ 2 * ω ^ 2 / 2 * hoEnergy ω z := by
  sorry

end

end Coelestis.ClassicalDynamics
