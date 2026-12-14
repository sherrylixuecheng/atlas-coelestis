import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# IM-05 · Lennard-Jones potential: minimum, well depth and scaling (statement)

**Theory.** The Lennard-Jones 12-6 pair potential between two neutral, closed-shell atoms or
molecules at separation `r` is

  `V(r) = 4ε [(σ/r)¹² − (σ/r)⁶]`,

with well depth `ε > 0` and length parameter `σ > 0`. The `r⁻⁶` term is the London dispersion
attraction (IM-03); the `r⁻¹²` term is an empirical short-range repulsion. The statements below
are the elementary shape facts used whenever the potential is quoted:

1. `r_m = 2^{1/6} σ` is the only point of `(0, ∞)` where `V' = 0`;
2. `V(r_m) = −ε`, and `r_m` is a strict global minimum of `V` on `(0, ∞)`;
3. `V(σ) = 0`, and `σ` is the only zero of `V` on `(0, ∞)`;
4. `V` is strictly decreasing on `(0, r_m]`, strictly increasing on `[r_m, ∞)`, and `V(r) → 0`
   as `r → ∞`;
5. the law of corresponding states: `V_{ε,σ}(r) = ε · V_{1,1}(r/σ)`.

**Setting.** Real-valued functions of a real separation `r`. `ljPotential ε σ r` is the formula
above; `ljMinimum σ = 2^{1/6} σ` uses the real power `Real.rpow`. Statements about the physical
domain carry `0 < r`. The derivative in (1) is Mathlib's `deriv` of `r ↦ ljPotential ε σ r`.
Lean's convention `x / 0 = 0` makes `ljPotential ε σ 0 = 0`; no statement uses that value except
the scaling identity (5), which holds for all real `r`.

**Not covered here.** The derivation of the `r⁻¹²` repulsion (it is empirical) or of the `r⁻⁶`
coefficient `C₆ = 4εσ⁶` from polarizabilities (IM-03, IM-04); other exponent pairs (the 1924 paper
uses general inverse powers; the 12-6 form appears in the 1931 paper); combining rules for unlike
pairs; many-body (Axilrod–Teller) corrections; clusters and lattice sums.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/Intermolecular/LennardJones.lean` under the same names, and
`lake comparator` checks that they prove exactly these statements. Catalogue id IM-05
(propositions IM-05.1–IM-05.6).
-/

namespace Coelestis.Intermolecular

open Filter Topology

/-- The Lennard-Jones 12-6 pair potential `V(r) = 4ε [(σ/r)¹² − (σ/r)⁶]`. -/
noncomputable def ljPotential (ε σ r : ℝ) : ℝ :=
  4 * ε * ((σ / r) ^ 12 - (σ / r) ^ 6)

/-- The equilibrium separation `r_m = 2^{1/6} σ`. -/
noncomputable def ljMinimum (σ : ℝ) : ℝ :=
  (2 : ℝ) ^ (1 / 6 : ℝ) * σ

/-- **Unique critical point.** For `ε, σ > 0`, the only separation `r > 0` at which the derivative
of the Lennard-Jones potential vanishes is `r_m = 2^{1/6} σ`. -/
theorem ljPotential_deriv_eq_zero_iff {ε σ r : ℝ} (hε : 0 < ε) (hσ : 0 < σ) (hr : 0 < r) :
    deriv (ljPotential ε σ) r = 0 ↔ r = ljMinimum σ := by
  sorry

/-- **Well depth.** At `r_m = 2^{1/6} σ` the potential equals `−ε`. -/
theorem ljPotential_ljMinimum {ε σ : ℝ} (hσ : 0 < σ) :
    ljPotential ε σ (ljMinimum σ) = -ε := by
  sorry

/-- **Strict global minimum.** For `ε, σ > 0`, every separation `r > 0` other than `r_m` has a
strictly higher energy than `r_m`, i.e. `V(r) > −ε`. -/
theorem ljPotential_ljMinimum_lt {ε σ r : ℝ} (hε : 0 < ε) (hσ : 0 < σ) (hr : 0 < r)
    (hne : r ≠ ljMinimum σ) :
    ljPotential ε σ (ljMinimum σ) < ljPotential ε σ r := by
  sorry

/-- **Zero crossing.** For `ε, σ > 0` and `r > 0`, `V(r) = 0` exactly when `r = σ`. -/
theorem ljPotential_eq_zero_iff {ε σ r : ℝ} (hε : 0 < ε) (hσ : 0 < σ) (hr : 0 < r) :
    ljPotential ε σ r = 0 ↔ r = σ := by
  sorry

/-- **Shape of the well.** For `ε, σ > 0`, `V` is strictly decreasing on `(0, r_m]` (repulsive
wall), strictly increasing on `[r_m, ∞)` (attractive tail), and tends to `0` as `r → ∞`. -/
theorem ljPotential_shape {ε σ : ℝ} (hε : 0 < ε) (hσ : 0 < σ) :
    StrictAntiOn (ljPotential ε σ) (Set.Ioc 0 (ljMinimum σ)) ∧
      StrictMonoOn (ljPotential ε σ) (Set.Ici (ljMinimum σ)) ∧
      Tendsto (ljPotential ε σ) atTop (𝓝 0) := by
  sorry

/-- **Corresponding states.** The potential with parameters `ε, σ` is `ε` times the reduced
potential (`ε = σ = 1`) evaluated at the reduced separation `r/σ`. -/
theorem ljPotential_scaling (ε σ r : ℝ) :
    ljPotential ε σ r = ε * ljPotential 1 1 (r / σ) := by
  sorry

end Coelestis.Intermolecular
