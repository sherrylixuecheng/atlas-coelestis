import ChemPaperLib.ComputationalChemistry.MolecularDynamics

/-!
# MD-04 · Shadow Hamiltonian of velocity Verlet for the harmonic oscillator 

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

**Proof sketch.** Expand one step explicitly; the cross terms `pq` cancel and the coefficients of
`p²` and `q²` in `H̃` return unchanged (`(1 − x/2)² + x(1 − x/4) = 1` with `x = h²ω²`). Iterate by
induction. For the bound, `H = H̃ + (h²ω⁴/8) q²`, so `Hₙ − H₀ = (h²ω⁴/8)(qₙ² − q₀²)`; conservation of
`H̃` and `1 − x/4 > 0` give `(1 − x/4) ω² qₙ²/2 ≤ H̃₀ ≤ H₀`, which bounds both terms.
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
  obtain ⟨q, p⟩ := z
  simp only [shadowEnergy, hoVerlet, verletStep, Function.comp_apply, kickStep, driftStep,
    hoForce, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, div_one,
    neg_smul]
  ring

/-- **Exact conservation, all times.** After any number `n` of steps, `H̃` is unchanged. -/
theorem shadowEnergy_iterate (ω h : ℝ) (n : ℕ) (z : Phase (Fin 1)) :
    shadowEnergy ω h ((hoVerlet ω h)^[n] z) = shadowEnergy ω h z := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', shadowEnergy_verletStep, ih]

/-- **Bounded energy error for all times.** Under the stability condition `h²ω² < 4`, the true
energy after `n` steps differs from the initial energy by at most `h²ω²/(4 − h²ω²)` times the initial
energy, uniformly in `n`. -/
theorem energy_error_le (ω h : ℝ) (hStab : h ^ 2 * ω ^ 2 < 4) (n : ℕ) (z : Phase (Fin 1)) :
    |hoEnergy ω ((hoVerlet ω h)^[n] z) - hoEnergy ω z| ≤
      h ^ 2 * ω ^ 2 / (4 - h ^ 2 * ω ^ 2) * hoEnergy ω z := by
  have hcons := shadowEnergy_iterate ω h n z
  generalize (hoVerlet ω h)^[n] z = zn at hcons ⊢
  simp only [shadowEnergy, hoEnergy] at hcons ⊢
  have hx : 0 ≤ h ^ 2 * ω ^ 2 := by positivity
  have hpos : 0 < 4 - h ^ 2 * ω ^ 2 := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos, ← abs_of_pos hpos, ← abs_mul]
  have hw : 0 ≤ ω ^ 2 := sq_nonneg ω
  have hQ : 0 ≤ zn.1 0 ^ 2 := sq_nonneg _
  have hQ0 : 0 ≤ z.1 0 ^ 2 := sq_nonneg _
  have hPn : 0 ≤ zn.2 0 ^ 2 := sq_nonneg _
  have hP0 : 0 ≤ z.2 0 ^ 2 := sq_nonneg _
  rw [abs_le]
  constructor
  · nlinarith [mul_nonneg (mul_nonneg hx hw) hQ, mul_nonneg (mul_nonneg hx hw) hQ0,
      mul_nonneg (mul_nonneg (mul_nonneg hx hx) hw) hQ, mul_nonneg hx hP0, mul_nonneg hx hPn,
      mul_nonneg (mul_nonneg (mul_nonneg hpos.le hx) hw) hQ]
  · nlinarith [mul_nonneg (mul_nonneg hx hw) hQ, mul_nonneg (mul_nonneg hx hw) hQ0,
      mul_nonneg (mul_nonneg (mul_nonneg hx hx) hw) hQ0, mul_nonneg hx hP0, mul_nonneg hx hPn,
      mul_nonneg (mul_nonneg (mul_nonneg hpos.le hx) hw) hQ0]

/-- **Uniform `O(h²)` energy error.** If `h²ω² ≤ 2`, then for every `n` the energy error is at most
`(h²ω²/2) · H(q₀, p₀)`. -/
theorem energy_error_le_half (ω h : ℝ) (hStab : h ^ 2 * ω ^ 2 ≤ 2) (n : ℕ) (z : Phase (Fin 1)) :
    |hoEnergy ω ((hoVerlet ω h)^[n] z) - hoEnergy ω z| ≤ h ^ 2 * ω ^ 2 / 2 * hoEnergy ω z := by
  have hx : 0 ≤ h ^ 2 * ω ^ 2 := by positivity
  have hE : 0 ≤ hoEnergy ω z := by unfold hoEnergy; positivity
  refine (energy_error_le ω h (by linarith) n z).trans ?_
  apply mul_le_mul_of_nonneg_right _ hE
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  nlinarith

end

end Coelestis.ClassicalDynamics
