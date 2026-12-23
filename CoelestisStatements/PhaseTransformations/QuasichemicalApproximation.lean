import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.Order.Field
import CoelestisStatements.PhaseTransformations.RegularSolution

/-!
# PT-21 · Guggenheim's quasichemical approximation for a binary lattice mixture (statement)

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/PhaseTransformations/QuasichemicalApproximation.lean` under the
same names. `regularSolutionFreeEnergy` is PT-09's definition, imported from its statement file.

**Theory.** (Guggenheim's quasichemical approximation, in regular-solution notation.) A binary
mixture of A and B on a lattice with coordination number `z`, mole fraction `x` of A,
`N` sites. Per site there are `n_AA`, `n_BB`, `n_AB` nearest-neighbour pairs, with
`z x = 2 n_AA + n_AB` and `z (1 − x) = 2 n_BB + n_AB`. With pair energies `ε_AA`, `ε_BB`, `ε_AB`,
the interaction parameter is `Ω = z (ε_AB − (ε_AA + ε_BB)/2)`, so forming two AB pairs from one
AA and one BB pair (AA + BB ⇌ 2AB) costs `2Ω/z`. The quasichemical equilibrium condition is the
mass-action law for this "reaction":
`n_AB² = 4 n_AA n_BB exp(−2Ω/(z kT))`.
Writing `q = n_AB / z` (so `n_AA = z(x − q)/2`, `n_BB = z(1 − x − q)/2`), `η = exp(2Ω/(z kT))`
and `β = √(1 + 4x(1 − x)(η − 1))`, its unique admissible solution is `q = 2x(1 − x)/(1 + β)`.
The mixing energy per site is `(Ω/z) n_AB = Ω q`.

Proved here:
* the condition is the stationarity condition, in `q`, of the pair free energy
  `Ω q + kT (z/2) [(x − q) ln(x − q) + (1 − x − q) ln(1 − x − q) + 2 q ln q]`
  (the `q`-dependent part of the quasichemical free energy per site);
* for `0 < x < 1` the explicit `q` lies in `(0, min(x, 1 − x))`, so all three pair counts are
  positive, and it is the only admissible solution of the condition (fraction form and
  pair-count form);
* random mixing: `q = x(1 − x)` when `Ω = 0`; `q < x(1 − x)` (like neighbours preferred) when
  `Ω > 0` and `q > x(1 − x)` when `Ω < 0`;
* the limit `z → ∞` at fixed `Ω` (the per-pair interchange energy `Ω/z` scales as `1/z`, i.e.
  `z w` fixed for `w = Ω/z`): `q → x(1 − x)`, so the quasichemical mixing energy tends to the
  Bragg–Williams energy `Ω x(1 − x)`, and adding the ideal entropy term gives the regular-solution
  free energy `regularSolutionFreeEnergy Ω kT x` of PT-09;
* critical temperature: with the full quasichemical free energy of mixing per site
  `F(x) = qcPairFreeEnergy(x, q(x)) − (z − 1) kT [x ln x + (1 − x) ln(1 − x)]` at the equilibrium
  pair fraction `q(x)` (pair entropy plus the point-entropy correction), `F'` is the exchange
  potential `kT [(z/2) ln((x − q)/(1 − x − q)) − (z − 1) ln(x/(1 − x))]` on `(0, 1)` (envelope
  theorem), `β(1/2) = exp(Ω/(z kT))`, and
  `F''(1/2) = kT (2z/exp(Ω/(z kT)) − 2z + 4)`. Hence for `z > 2`, `kT > 0`:
  `F''(1/2) = 0 ↔ exp(Ω/(z kT)) = z/(z − 2)`, and for `Ω > 0` this holds iff
  `kT = kT_c = Ω/(z ln(z/(z − 2)))`, which is positive, satisfies `β(1/2) = z/(z − 2)` at `kT_c`,
  and tends to `Ω/2` (PT-09's regular-solution critical temperature) as `z → ∞`.

**Setting and assumptions.** Real numbers, quantities per lattice site. `z`, `Ω`, `kT`, `x` are
real parameters; `0 < z`, `0 < kT`, `x ∈ (0, 1)`, positivity of the pair counts and the two
pair-balance equations are explicit hypotheses where used. The quasichemical equilibrium
condition and the pair free energy are the model's assumptions; they are stated, not derived from
the lattice partition function. Pair counts are real numbers (the thermodynamic, per-site
reading), not integers.

**Proof sketch.** With `p = x(1 − x)` the condition reads `q² η = (x − q)(1 − x − q)`, i.e.
`(η − 1) q² + q − p = 0`. From `q (1 + β) = 2p` and `β² = 1 + 4p(η − 1)` one gets
`4p((η − 1)q² + q − p) = q²β² − (2p − q)² = 0`. Two admissible solutions `q₁, q₂` satisfy
`(q₁ − q₂)((η − 1)(q₁ + q₂) + 1) = 0`, and the second factor is
`η(q₁ + q₂) + (1 − q₁ − q₂) > 0` because `q₁ < x`, `q₂ < 1 − x`. Positivity of the counts follows
from `β² = (1 − 2x)² + 4pη > (1 − 2x)²`. The limit uses continuity of `exp`, `√` and division at
`η = 1`. For `F'` the chain rule applied to `q(x)` (differentiable, depending on `x` only through
`x(1 − x)`, so `q'(1/2) = 0`) leaves a term `q' · ∂_q F`, which vanishes by stationarity. At
`x = 1/2`, `x − q = 1 − x − q = b/(2(1 + b))` with `b = exp(Ω/(z kT))`, giving `F''(1/2)`. The
limit uses `z ln(1 − 2/z) → −2`.

**Not covered.** Guggenheim's closed form of the mixing free energy in terms of `β` (here
`F` is defined by substituting the equilibrium `q`, not rewritten), activity coefficients, the
quasichemical spinodal curve away from `x = 1/2`, and the identification of `kT_c` as the
highest temperature of a spinodal point (only the vanishing of `F''(1/2)` is characterised; the
sign of `F''` elsewhere is not studied); convexity of the pair free energy (so that the stationary
point is the minimum); the Bethe–Peierls formulation and its equivalence; the derivation of the
pair free energy from Guggenheim's combinatorial factor; unequal molecular sizes
(Flory–Huggins), multicomponent and ordered (sublattice) mixtures.
The formulas follow the standard quasichemical treatment and must be checked against
Guggenheim's original papers before a reference is recorded.

Catalogue id: not yet assigned. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.PhaseTransformations

open Real Set Filter Topology

/-- Boltzmann factor of the quasichemical reaction AA + BB ⇌ 2AB, `η = exp(2Ω/(z kT))`, whose
energy change is `2Ω/z` for interaction parameter `Ω` and coordination number `z`. -/
noncomputable def qcEta (z Ω kT : ℝ) : ℝ := Real.exp (2 * Ω / (z * kT))

/-- Guggenheim's `β = √(1 + 4x(1 − x)(η − 1))`. -/
noncomputable def qcBeta (z Ω kT x : ℝ) : ℝ := √(1 + 4 * x * (1 - x) * (qcEta z Ω kT - 1))

/-- Quasichemical AB-pair fraction `q = n_AB / z = 2x(1 − x)/(1 + β)`: there are `z q` AB pairs,
`z (x − q)/2` AA pairs and `z (1 − x − q)/2` BB pairs per site. -/
noncomputable def qcPairFraction (z Ω kT x : ℝ) : ℝ := 2 * x * (1 - x) / (1 + qcBeta z Ω kT x)

/-- Quasichemical mixing energy per site, `(Ω/z) n_AB = Ω q`. -/
noncomputable def qcMixingEnergy (z Ω kT x : ℝ) : ℝ := Ω * qcPairFraction z Ω kT x

/-- The `q`-dependent part of the quasichemical free energy per site at AB-pair fraction `q`:
energy `Ω q` minus `kT` times the pair entropy
`−(z/2)[(x − q) ln(x − q) + (1 − x − q) ln(1 − x − q) + 2 q ln q]`. -/
noncomputable def qcPairFreeEnergy (z Ω kT x q : ℝ) : ℝ :=
  Ω * q + kT * (z / 2) *
    ((x - q) * Real.log (x - q) + (1 - x - q) * Real.log (1 - x - q) + 2 * (q * Real.log q))

/-- Derivative of the pair free energy in `q`:
`Ω + kT (z/2)(2 ln q − ln(x − q) − ln(1 − x − q))` for `0 < q < min(x, 1 − x)`. -/
theorem hasDerivAt_qcPairFreeEnergy {z Ω kT x q : ℝ} (hq : 0 < q) (hqA : q < x)
    (hqB : q < 1 - x) :
    HasDerivAt (qcPairFreeEnergy z Ω kT x)
      (Ω + kT * (z / 2) * (2 * Real.log q - Real.log (x - q) - Real.log (1 - x - q))) q := by
  sorry

/-- Stationarity of the pair free energy is the quasichemical equilibrium condition
`q² = (x − q)(1 − x − q) exp(−2Ω/(z kT))`. -/
theorem qcPairFreeEnergy_stationary_iff {z Ω kT x q : ℝ} (hz : 0 < z) (hkT : 0 < kT)
    (hq : 0 < q) (hqA : q < x) (hqB : q < 1 - x) :
    Ω + kT * (z / 2) * (2 * Real.log q - Real.log (x - q) - Real.log (1 - x - q)) = 0 ↔
      q ^ 2 = (x - q) * (1 - x - q) * Real.exp (-(2 * Ω / (z * kT))) := by
  sorry

/-- The explicit pair fraction solves `q² η = (x − q)(1 − x − q)`. -/
theorem qcPairFraction_spec {z Ω kT x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    qcPairFraction z Ω kT x ^ 2 * qcEta z Ω kT =
      (x - qcPairFraction z Ω kT x) * (1 - x - qcPairFraction z Ω kT x) := by
  sorry

/-- For `0 < x < 1` the explicit pair fraction is admissible: `0 < q`, `q < x`, `q < 1 − x`,
so the AB, AA and BB pair counts are all positive. -/
theorem qcPairFraction_mem {z Ω kT x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 < qcPairFraction z Ω kT x ∧ qcPairFraction z Ω kT x < x ∧
      qcPairFraction z Ω kT x < 1 - x := by
  sorry

/-- Quasichemical equilibrium, fraction form: for an admissible `q ∈ (0, min(x, 1 − x))`,
`q² = (x − q)(1 − x − q) exp(−2Ω/(z kT))` holds iff `q` is Guggenheim's explicit solution. -/
theorem quasichemical_fraction_iff {z Ω kT x q : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hq : 0 < q)
    (hqA : q < x) (hqB : q < 1 - x) :
    q ^ 2 = (x - q) * (1 - x - q) * Real.exp (-(2 * Ω / (z * kT))) ↔
      q = qcPairFraction z Ω kT x := by
  sorry

/-- **Quasichemical equilibrium, pair-count form.** For pair counts per site with
`z x = 2 n_AA + n_AB`, `z (1 − x) = 2 n_BB + n_AB` and all counts positive, Guggenheim's
condition `n_AB² = 4 n_AA n_BB exp(−2Ω/(z kT))` holds iff `n_AB = z · 2x(1 − x)/(1 + β)`. -/
theorem quasichemical_equilibrium_iff {z Ω kT x nAA nBB nAB : ℝ} (hz : 0 < z)
    (hx : x ∈ Ioo (0 : ℝ) 1) (hA : z * x = 2 * nAA + nAB) (hB : z * (1 - x) = 2 * nBB + nAB)
    (hAA : 0 < nAA) (hBB : 0 < nBB) (hAB : 0 < nAB) :
    nAB ^ 2 = 4 * nAA * nBB * Real.exp (-(2 * Ω / (z * kT))) ↔
      nAB = z * qcPairFraction z Ω kT x := by
  sorry

/-- Known answer: with no interaction (`Ω = 0`) the pairs are distributed at random,
`q = x(1 − x)`, i.e. `n_AB = z x(1 − x)`. -/
theorem qcPairFraction_of_zero (z kT x : ℝ) : qcPairFraction z 0 kT x = x * (1 - x) := by
  sorry

/-- For `Ω > 0` (unlike neighbours disfavoured) there are fewer AB pairs than at random:
`q < x(1 − x)`. -/
theorem qcPairFraction_lt_random {z Ω kT x : ℝ} (hz : 0 < z) (hkT : 0 < kT) (hΩ : 0 < Ω)
    (hx : x ∈ Ioo (0 : ℝ) 1) : qcPairFraction z Ω kT x < x * (1 - x) := by
  sorry

/-- For `Ω < 0` (unlike neighbours favoured) there are more AB pairs than at random:
`x(1 − x) < q`. -/
theorem random_lt_qcPairFraction {z Ω kT x : ℝ} (hz : 0 < z) (hkT : 0 < kT) (hΩ : Ω < 0)
    (hx : x ∈ Ioo (0 : ℝ) 1) : x * (1 - x) < qcPairFraction z Ω kT x := by
  sorry

/-- **Bragg–Williams limit of the pair fraction.** As `z → ∞` at fixed `Ω`, `kT`, `x`, the
quasichemical AB-pair fraction tends to the random-mixing value `x(1 − x)`. -/
theorem tendsto_qcPairFraction_atTop (Ω kT x : ℝ) :
    Tendsto (fun z => qcPairFraction z Ω kT x) atTop (𝓝 (x * (1 - x))) := by
  sorry

/-- **Reduction to the regular solution (PT-09).** As `z → ∞` at fixed `Ω`, the quasichemical
mixing energy `Ω q` tends to the Bragg–Williams energy `Ω x(1 − x)`; with the ideal entropy term
`kT [x ln x + (1 − x) ln(1 − x)]` added, the limit is the regular-solution free energy
`regularSolutionFreeEnergy Ω kT x`. -/
theorem tendsto_qcMixingEnergy_regularSolution (Ω kT x : ℝ) :
    Tendsto
      (fun z => qcMixingEnergy z Ω kT x + kT * (x * Real.log x + (1 - x) * Real.log (1 - x)))
      atTop (𝓝 (regularSolutionFreeEnergy Ω kT x)) := by
  sorry

/-! ### The full free energy and the critical temperature -/

/-- Quasichemical free energy of mixing per site (Guggenheim form) at the equilibrium pair fraction:
the pair free energy `qcPairFreeEnergy` evaluated at `q = qcPairFraction`, plus the point-entropy
correction `−(z − 1) kT [x ln x + (1 − x) ln(1 − x)]`, i.e.
`F = Ω q + kT {(z/2)[(x − q) ln(x − q) + (1 − x − q) ln(1 − x − q) + 2 q ln q]
  − (z − 1)[x ln x + (1 − x) ln(1 − x)]}`. -/
noncomputable def qcFreeEnergy (z Ω kT x : ℝ) : ℝ :=
  qcPairFreeEnergy z Ω kT x (qcPairFraction z Ω kT x) -
    (z - 1) * kT * (x * Real.log x + (1 - x) * Real.log (1 - x))

/-- Exchange chemical potential `μ = ∂F/∂x` of the quasichemical mixture:
`kT [(z/2)(ln(x − q) − ln(1 − x − q)) − (z − 1)(ln x − ln(1 − x))]` with `q = qcPairFraction`. -/
noncomputable def qcExchangePotential (z Ω kT x : ℝ) : ℝ :=
  kT * (z / 2 * (Real.log (x - qcPairFraction z Ω kT x) -
      Real.log (1 - x - qcPairFraction z Ω kT x)) - (z - 1) * (Real.log x - Real.log (1 - x)))

/-- Closed form of the quasichemical critical temperature, `kT_c = Ω / (z ln(z/(z − 2)))`. -/
noncomputable def qcCriticalKT (z Ω : ℝ) : ℝ := Ω / (z * Real.log (z / (z - 2)))

/-- At equal composition `β = √η = exp(Ω/(z kT))`. -/
theorem qcBeta_half (z Ω kT : ℝ) : qcBeta z Ω kT (1 / 2) = Real.exp (Ω / (z * kT)) := by
  sorry

/-- **First derivative (envelope theorem).** On `(0, 1)` the full quasichemical free energy has
derivative `qcExchangePotential`: the `q`-derivative term drops out because the equilibrium pair
fraction is stationary. -/
theorem hasDerivAt_qcFreeEnergy {z Ω kT x : ℝ} (hz : 0 < z) (hkT : 0 < kT)
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (qcFreeEnergy z Ω kT) (qcExchangePotential z Ω kT x) x := by
  sorry

/-- Derivative of the exchange potential at `x = 1/2`:
`μ'(1/2) = kT (2z/exp(Ω/(z kT)) − 2z + 4)`. -/
theorem hasDerivAt_qcExchangePotential_half (z Ω kT : ℝ) :
    HasDerivAt (qcExchangePotential z Ω kT)
      (kT * (2 * z / Real.exp (Ω / (z * kT)) - 2 * z + 4)) (1 / 2) := by
  sorry

/-- **Second derivative at equal composition.** For `z > 0`, `kT > 0`,
`F''(1/2) = kT (2z/exp(Ω/(z kT)) − 2z + 4)`. -/
theorem deriv_deriv_qcFreeEnergy_half {z Ω kT : ℝ} (hz : 0 < z) (hkT : 0 < kT) :
    deriv (deriv (qcFreeEnergy z Ω kT)) (1 / 2) =
      kT * (2 * z / Real.exp (Ω / (z * kT)) - 2 * z + 4) := by
  sorry

/-- **Quasichemical critical condition.** For `z > 2`, `kT > 0`, the second derivative of the
quasichemical free energy at `x = 1/2` vanishes iff `exp(Ω/(z kT)) = z/(z − 2)`. -/
theorem qcFreeEnergy_critical_iff {z Ω kT : ℝ} (hz : 2 < z) (hkT : 0 < kT) :
    deriv (deriv (qcFreeEnergy z Ω kT)) (1 / 2) = 0 ↔
      Real.exp (Ω / (z * kT)) = z / (z - 2) := by
  sorry

/-- The quasichemical critical temperature is positive for `z > 2`, `Ω > 0`. -/
theorem qcCriticalKT_pos {z Ω : ℝ} (hz : 2 < z) (hΩ : 0 < Ω) : 0 < qcCriticalKT z Ω := by
  sorry

/-- The closed form solves the critical condition: `exp(Ω/(z kT_c)) = z/(z − 2)`. -/
theorem exp_qcCriticalKT {z Ω : ℝ} (hz : 2 < z) (hΩ : 0 < Ω) :
    Real.exp (Ω / (z * qcCriticalKT z Ω)) = z / (z - 2) := by
  sorry

/-- At the critical temperature Guggenheim's `β` at `x = 1/2` equals `z/(z − 2)`. -/
theorem qcBeta_half_qcCriticalKT {z Ω : ℝ} (hz : 2 < z) (hΩ : 0 < Ω) :
    qcBeta z Ω (qcCriticalKT z Ω) (1 / 2) = z / (z - 2) := by
  sorry

/-- **Quasichemical critical temperature.** For `z > 2`, `Ω > 0`, `kT > 0`, the second derivative
of the quasichemical free energy at `x = 1/2` vanishes iff `kT = Ω / (z ln(z/(z − 2)))`. -/
theorem qcFreeEnergy_critical_iff_kT {z Ω kT : ℝ} (hz : 2 < z) (hΩ : 0 < Ω) (hkT : 0 < kT) :
    deriv (deriv (qcFreeEnergy z Ω kT)) (1 / 2) = 0 ↔ kT = qcCriticalKT z Ω := by
  sorry

/-- **Bragg–Williams limit of the critical temperature.** As `z → ∞` at fixed `Ω`,
`kT_c = Ω/(z ln(z/(z − 2))) → Ω/2`, the regular-solution critical temperature of PT-09. -/
theorem tendsto_qcCriticalKT_atTop (Ω : ℝ) :
    Tendsto (fun z => qcCriticalKT z Ω) atTop (𝓝 (Ω / 2)) := by
  sorry

end Coelestis.PhaseTransformations
