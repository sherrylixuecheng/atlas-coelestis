import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.Order.Field
import Coelestis.PhaseTransformations.RegularSolution

/-!
# PT-21 · Guggenheim's quasichemical approximation for a binary lattice mixture (proof)

Proofs of the statements in
`CoelestisStatements/PhaseTransformations/QuasichemicalApproximation.lean`, under the same names.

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

private theorem qcBeta_sq {z Ω kT x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    qcBeta z Ω kT x ^ 2 = 1 + 4 * x * (1 - x) * (qcEta z Ω kT - 1) := by
  have hη : 0 < qcEta z Ω kT := Real.exp_pos _
  have hp : 0 < x * (1 - x) := mul_pos hx.1 (sub_pos.mpr hx.2)
  unfold qcBeta
  refine Real.sq_sqrt ?_
  nlinarith [sq_nonneg (1 - 2 * x), mul_pos hp hη]

/-- Derivative of the pair free energy in `q`:
`Ω + kT (z/2)(2 ln q − ln(x − q) − ln(1 − x − q))` for `0 < q < min(x, 1 − x)`. -/
theorem hasDerivAt_qcPairFreeEnergy {z Ω kT x q : ℝ} (hq : 0 < q) (hqA : q < x)
    (hqB : q < 1 - x) :
    HasDerivAt (qcPairFreeEnergy z Ω kT x)
      (Ω + kT * (z / 2) * (2 * Real.log q - Real.log (x - q) - Real.log (1 - x - q))) q := by
  have h1 : x - q ≠ 0 := (sub_pos.mpr hqA).ne'
  have h2 : 1 - x - q ≠ 0 := by
    have : 0 < 1 - x - q := by linarith
    exact this.ne'
  have hA := ((hasDerivAt_id' (x := q)).const_sub x).fun_mul
    (((hasDerivAt_id' (x := q)).const_sub x).log h1)
  have hB := ((hasDerivAt_id' (x := q)).const_sub (1 - x)).fun_mul
    (((hasDerivAt_id' (x := q)).const_sub (1 - x)).log h2)
  have hC := Real.hasDerivAt_mul_log hq.ne'
  have hAll := ((hasDerivAt_id' (x := q)).const_mul Ω).add
    (((hA.add hB).add (hC.const_mul 2)).const_mul (kT * (z / 2)))
  refine hAll.congr_deriv ?_
  rw [mul_div_cancel₀ (-1 : ℝ) h1, mul_div_cancel₀ (-1 : ℝ) h2]
  ring

/-- Stationarity of the pair free energy is the quasichemical equilibrium condition
`q² = (x − q)(1 − x − q) exp(−2Ω/(z kT))`. -/
theorem qcPairFreeEnergy_stationary_iff {z Ω kT x q : ℝ} (hz : 0 < z) (hkT : 0 < kT)
    (hq : 0 < q) (hqA : q < x) (hqB : q < 1 - x) :
    Ω + kT * (z / 2) * (2 * Real.log q - Real.log (x - q) - Real.log (1 - x - q)) = 0 ↔
      q ^ 2 = (x - q) * (1 - x - q) * Real.exp (-(2 * Ω / (z * kT))) := by
  have hA : 0 < x - q := sub_pos.mpr hqA
  have hB : 0 < 1 - x - q := by linarith
  have hc : 0 < kT * (z / 2) := by positivity
  have ha : kT * (z / 2) * (2 * Ω / (z * kT)) = Ω := by
    rw [mul_comm (kT * (z / 2)), div_mul_eq_mul_div, div_eq_iff (by positivity)]
    ring
  have key : Ω + kT * (z / 2) * (2 * Real.log q - Real.log (x - q) - Real.log (1 - x - q)) =
      kT * (z / 2) * (2 * Real.log q - Real.log (x - q) - Real.log (1 - x - q) +
        2 * Ω / (z * kT)) := by
    rw [mul_add, ha]
    ring
  have hlogR : Real.log ((x - q) * (1 - x - q) * Real.exp (-(2 * Ω / (z * kT)))) =
      Real.log (x - q) + Real.log (1 - x - q) + -(2 * Ω / (z * kT)) := by
    rw [Real.log_mul (mul_pos hA hB).ne' (Real.exp_pos _).ne', Real.log_mul hA.ne' hB.ne',
      Real.log_exp]
  have hlogq : Real.log (q ^ 2) = 2 * Real.log q := by
    rw [pow_two, Real.log_mul hq.ne' hq.ne']
    ring
  rw [key, mul_eq_zero, or_iff_right hc.ne']
  constructor
  · intro hL
    have hlog : Real.log (q ^ 2) =
        Real.log ((x - q) * (1 - x - q) * Real.exp (-(2 * Ω / (z * kT)))) := by
      rw [hlogq, hlogR]
      linarith
    exact Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity))
      (Set.mem_Ioi.mpr (mul_pos (mul_pos hA hB) (Real.exp_pos _))) hlog
  · intro hEq
    have hlog := congrArg Real.log hEq
    rw [hlogq, hlogR] at hlog
    linarith

/-- The explicit pair fraction solves `q² η = (x − q)(1 − x − q)`. -/
theorem qcPairFraction_spec {z Ω kT x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    qcPairFraction z Ω kT x ^ 2 * qcEta z Ω kT =
      (x - qcPairFraction z Ω kT x) * (1 - x - qcPairFraction z Ω kT x) := by
  have hp : 0 < x * (1 - x) := mul_pos hx.1 (sub_pos.mpr hx.2)
  have hβ0 : 0 ≤ qcBeta z Ω kT x := Real.sqrt_nonneg _
  have hb : 1 + qcBeta z Ω kT x ≠ 0 := by positivity
  have h1 : qcPairFraction z Ω kT x * (1 + qcBeta z Ω kT x) = 2 * (x * (1 - x)) := by
    unfold qcPairFraction
    rw [div_mul_cancel₀ _ hb]
    ring
  have h2 := qcBeta_sq (z := z) (Ω := Ω) (kT := kT) hx
  have key : 4 * (x * (1 - x)) * ((qcEta z Ω kT - 1) * qcPairFraction z Ω kT x ^ 2 +
      qcPairFraction z Ω kT x - x * (1 - x)) = 0 := by
    linear_combination (qcPairFraction z Ω kT x * qcBeta z Ω kT x + 2 * (x * (1 - x)) -
      qcPairFraction z Ω kT x) * h1 - qcPairFraction z Ω kT x ^ 2 * h2
  have hk := (mul_eq_zero.mp key).resolve_left (mul_ne_zero (by norm_num) hp.ne')
  linear_combination hk

/-- For `0 < x < 1` the explicit pair fraction is admissible: `0 < q`, `q < x`, `q < 1 − x`,
so the AB, AA and BB pair counts are all positive. -/
theorem qcPairFraction_mem {z Ω kT x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 < qcPairFraction z Ω kT x ∧ qcPairFraction z Ω kT x < x ∧
      qcPairFraction z Ω kT x < 1 - x := by
  have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
  have hp : 0 < x * (1 - x) := mul_pos hx.1 hx1
  have hη : 0 < qcEta z Ω kT := Real.exp_pos _
  have hβ0 : 0 ≤ qcBeta z Ω kT x := Real.sqrt_nonneg _
  have hb : 0 < 1 + qcBeta z Ω kT x := by linarith
  have hsq : (1 - 2 * x) ^ 2 < qcBeta z Ω kT x ^ 2 := by
    rw [qcBeta_sq hx]
    nlinarith [mul_pos hp hη]
  obtain ⟨hβ2, hβ1⟩ := abs_lt_of_sq_lt_sq' hsq hβ0
  refine ⟨div_pos (by linarith) hb, ?_, ?_⟩
  · unfold qcPairFraction
    rw [div_lt_iff₀ hb]
    nlinarith [mul_lt_mul_of_pos_left hβ1 hx.1]
  · unfold qcPairFraction
    rw [div_lt_iff₀ hb]
    have hβ2' : 2 * x - 1 < qcBeta z Ω kT x := by linarith
    nlinarith [mul_lt_mul_of_pos_left hβ2' hx1]

/-- Quasichemical equilibrium, fraction form: for an admissible `q ∈ (0, min(x, 1 − x))`,
`q² = (x − q)(1 − x − q) exp(−2Ω/(z kT))` holds iff `q` is Guggenheim's explicit solution. -/
theorem quasichemical_fraction_iff {z Ω kT x q : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hq : 0 < q)
    (hqA : q < x) (hqB : q < 1 - x) :
    q ^ 2 = (x - q) * (1 - x - q) * Real.exp (-(2 * Ω / (z * kT))) ↔
      q = qcPairFraction z Ω kT x := by
  have hη : 0 < qcEta z Ω kT := Real.exp_pos _
  have hE : Real.exp (-(2 * Ω / (z * kT))) * qcEta z Ω kT = 1 := by
    unfold qcEta
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  obtain ⟨hq0, hq0A, hq0B⟩ := qcPairFraction_mem (z := z) (Ω := Ω) (kT := kT) hx
  have h0 := qcPairFraction_spec (z := z) (Ω := Ω) (kT := kT) hx
  constructor
  · intro h
    have h' : q ^ 2 * qcEta z Ω kT = (x - q) * (1 - x - q) := by
      linear_combination qcEta z Ω kT * h + ((x - q) * (1 - x - q)) * hE
    have hfac : (q - qcPairFraction z Ω kT x) *
        ((qcEta z Ω kT - 1) * (q + qcPairFraction z Ω kT x) + 1) = 0 := by
      linear_combination h' - h0
    have hpos : 0 < (qcEta z Ω kT - 1) * (q + qcPairFraction z Ω kT x) + 1 := by
      have e : (qcEta z Ω kT - 1) * (q + qcPairFraction z Ω kT x) + 1 =
          qcEta z Ω kT * (q + qcPairFraction z Ω kT x) +
            (1 - (q + qcPairFraction z Ω kT x)) := by ring
      rw [e]
      have := mul_pos hη (add_pos hq hq0)
      linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hpos.ne')
  · intro h
    rw [h]
    linear_combination Real.exp (-(2 * Ω / (z * kT))) * h0 -
      qcPairFraction z Ω kT x ^ 2 * hE

/-- **Quasichemical equilibrium, pair-count form.** For pair counts per site with
`z x = 2 n_AA + n_AB`, `z (1 − x) = 2 n_BB + n_AB` and all counts positive, Guggenheim's
condition `n_AB² = 4 n_AA n_BB exp(−2Ω/(z kT))` holds iff `n_AB = z · 2x(1 − x)/(1 + β)`. -/
theorem quasichemical_equilibrium_iff {z Ω kT x nAA nBB nAB : ℝ} (hz : 0 < z)
    (hx : x ∈ Ioo (0 : ℝ) 1) (hA : z * x = 2 * nAA + nAB) (hB : z * (1 - x) = 2 * nBB + nAB)
    (hAA : 0 < nAA) (hBB : 0 < nBB) (hAB : 0 < nAB) :
    nAB ^ 2 = 4 * nAA * nBB * Real.exp (-(2 * Ω / (z * kT))) ↔
      nAB = z * qcPairFraction z Ω kT x := by
  obtain ⟨q, rfl⟩ : ∃ q, nAB = z * q := ⟨nAB / z, (mul_div_cancel₀ nAB hz.ne').symm⟩
  have hq : 0 < q := by nlinarith
  have hqA : q < x := by nlinarith
  have hqB : q < 1 - x := by nlinarith
  have eA : nAA = z * (x - q) / 2 := by linear_combination (-1 / 2 : ℝ) * hA
  have eB : nBB = z * (1 - x - q) / 2 := by linear_combination (-1 / 2 : ℝ) * hB
  have h4 : 4 * nAA * nBB = z ^ 2 * ((x - q) * (1 - x - q)) := by
    rw [eA, eB]
    ring
  have hz2 : z ^ 2 ≠ 0 := pow_ne_zero 2 hz.ne'
  have key : (z * q) ^ 2 = z ^ 2 * ((x - q) * (1 - x - q)) * Real.exp (-(2 * Ω / (z * kT))) ↔
      q ^ 2 = (x - q) * (1 - x - q) * Real.exp (-(2 * Ω / (z * kT))) := by
    constructor
    · intro h
      apply mul_left_cancel₀ hz2
      linear_combination h
    · intro h
      linear_combination z ^ 2 * h
  rw [h4, key, mul_right_inj' hz.ne']
  exact quasichemical_fraction_iff hx hq hqA hqB

/-- Known answer: with no interaction (`Ω = 0`) the pairs are distributed at random,
`q = x(1 − x)`, i.e. `n_AB = z x(1 − x)`. -/
theorem qcPairFraction_of_zero (z kT x : ℝ) : qcPairFraction z 0 kT x = x * (1 - x) := by
  unfold qcPairFraction qcBeta qcEta
  rw [mul_zero, zero_div, Real.exp_zero, sub_self, mul_zero, add_zero, Real.sqrt_one]
  ring

/-- For `Ω > 0` (unlike neighbours disfavoured) there are fewer AB pairs than at random:
`q < x(1 − x)`. -/
theorem qcPairFraction_lt_random {z Ω kT x : ℝ} (hz : 0 < z) (hkT : 0 < kT) (hΩ : 0 < Ω)
    (hx : x ∈ Ioo (0 : ℝ) 1) : qcPairFraction z Ω kT x < x * (1 - x) := by
  have hp : 0 < x * (1 - x) := mul_pos hx.1 (sub_pos.mpr hx.2)
  have hη : 1 < qcEta z Ω kT := Real.one_lt_exp_iff.mpr (by positivity)
  have hβ0 : 0 ≤ qcBeta z Ω kT x := Real.sqrt_nonneg _
  have hb : 0 < 1 + qcBeta z Ω kT x := by linarith
  have hsq := qcBeta_sq (z := z) (Ω := Ω) (kT := kT) hx
  have hβ1 : 1 < qcBeta z Ω kT x := by
    nlinarith [mul_pos (mul_pos hp (sub_pos.mpr hη)) (by norm_num : (0 : ℝ) < 4)]
  unfold qcPairFraction
  rw [div_lt_iff₀ hb]
  nlinarith [mul_lt_mul_of_pos_left hβ1 hp]

/-- For `Ω < 0` (unlike neighbours favoured) there are more AB pairs than at random:
`x(1 − x) < q`. -/
theorem random_lt_qcPairFraction {z Ω kT x : ℝ} (hz : 0 < z) (hkT : 0 < kT) (hΩ : Ω < 0)
    (hx : x ∈ Ioo (0 : ℝ) 1) : x * (1 - x) < qcPairFraction z Ω kT x := by
  have hp : 0 < x * (1 - x) := mul_pos hx.1 (sub_pos.mpr hx.2)
  have hneg : 2 * Ω / (z * kT) < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)
  have hη : qcEta z Ω kT < 1 := Real.exp_lt_one_iff.mpr hneg
  have hβ0 : 0 ≤ qcBeta z Ω kT x := Real.sqrt_nonneg _
  have hb : 0 < 1 + qcBeta z Ω kT x := by linarith
  have hsq := qcBeta_sq (z := z) (Ω := Ω) (kT := kT) hx
  have hβ1 : qcBeta z Ω kT x < 1 := by
    nlinarith [mul_pos (mul_pos hp (sub_pos.mpr hη)) (by norm_num : (0 : ℝ) < 4)]
  unfold qcPairFraction
  rw [lt_div_iff₀ hb]
  nlinarith [mul_lt_mul_of_pos_left hβ1 hp]

/-- **Bragg–Williams limit of the pair fraction.** As `z → ∞` at fixed `Ω`, `kT`, `x`, the
quasichemical AB-pair fraction tends to the random-mixing value `x(1 − x)`. -/
theorem tendsto_qcPairFraction_atTop (Ω kT x : ℝ) :
    Tendsto (fun z => qcPairFraction z Ω kT x) atTop (𝓝 (x * (1 - x))) := by
  have h1 : Tendsto (fun z : ℝ => 2 * Ω / (z * kT)) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (2 * Ω / kT)
    rw [mul_zero] at h
    refine Tendsto.congr (fun z => ?_) h
    show 2 * Ω / kT * z⁻¹ = 2 * Ω / (z * kT)
    ring
  have h2 : Tendsto (fun z => qcEta z Ω kT) atTop (𝓝 1) := by
    have h := (Real.continuous_exp.tendsto 0).comp h1
    rw [Real.exp_zero] at h
    exact Tendsto.congr (fun _ => rfl) h
  have h3 : Tendsto (fun z => 1 + 4 * x * (1 - x) * (qcEta z Ω kT - 1)) atTop
      (𝓝 (1 + 4 * x * (1 - x) * (1 - 1))) :=
    ((h2.sub_const 1).const_mul (4 * x * (1 - x))).const_add 1
  have h4 : Tendsto (fun z => 1 + qcBeta z Ω kT x) atTop
      (𝓝 (1 + √(1 + 4 * x * (1 - x) * (1 - 1)))) :=
    Tendsto.congr (fun _ => rfl) (h3.sqrt.const_add 1)
  have hne : 1 + √(1 + 4 * x * (1 - x) * (1 - 1)) ≠ 0 := by positivity
  have h5 := (tendsto_const_nhds (x := 2 * x * (1 - x)) (f := (atTop : Filter ℝ))).div h4 hne
  have hv : 2 * x * (1 - x) / (1 + √(1 + 4 * x * (1 - x) * (1 - 1))) = x * (1 - x) := by
    rw [sub_self, mul_zero, add_zero, Real.sqrt_one]
    ring
  rw [hv] at h5
  exact Tendsto.congr (fun _ => rfl) h5

/-- **Reduction to the regular solution (PT-09).** As `z → ∞` at fixed `Ω`, the quasichemical
mixing energy `Ω q` tends to the Bragg–Williams energy `Ω x(1 − x)`; with the ideal entropy term
`kT [x ln x + (1 − x) ln(1 − x)]` added, the limit is the regular-solution free energy
`regularSolutionFreeEnergy Ω kT x`. -/
theorem tendsto_qcMixingEnergy_regularSolution (Ω kT x : ℝ) :
    Tendsto
      (fun z => qcMixingEnergy z Ω kT x + kT * (x * Real.log x + (1 - x) * Real.log (1 - x)))
      atTop (𝓝 (regularSolutionFreeEnergy Ω kT x)) := by
  have h := ((tendsto_qcPairFraction_atTop Ω kT x).const_mul Ω).add_const
    (kT * (x * Real.log x + (1 - x) * Real.log (1 - x)))
  have hv : Ω * (x * (1 - x)) + kT * (x * Real.log x + (1 - x) * Real.log (1 - x)) =
      regularSolutionFreeEnergy Ω kT x := by
    unfold regularSolutionFreeEnergy
    ring
  rw [hv] at h
  exact Tendsto.congr (fun _ => rfl) h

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
  have h2 : Real.exp (2 * Ω / (z * kT)) = Real.exp (Ω / (z * kT)) ^ 2 := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have e : 1 + 4 * (1 / 2 : ℝ) * (1 - 1 / 2) * (Real.exp (2 * Ω / (z * kT)) - 1) =
      Real.exp (Ω / (z * kT)) ^ 2 := by
    rw [h2]
    ring
  unfold qcBeta qcEta
  rw [e, Real.sqrt_sq (Real.exp_pos _).le]

/-- The pair fraction is differentiable in `x` on `(0, 1)`, with derivative proportional to
`1 − 2x` (it depends on `x` only through `x(1 − x)`). -/
private theorem qcPairFraction_hasDerivAt {z Ω kT x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    ∃ g' : ℝ, HasDerivAt (qcPairFraction z Ω kT) (g' * (1 - 2 * x)) x := by
  have hη : 0 < qcEta z Ω kT := Real.exp_pos _
  have hp : 0 < x * (1 - x) := mul_pos hx.1 (sub_pos.mpr hx.2)
  have hApos : 0 < 1 + 4 * (x * (1 - x)) * (qcEta z Ω kT - 1) := by
    nlinarith [sq_nonneg (1 - 2 * x), mul_pos hp hη]
  have hS := (((((hasDerivAt_id' (x := x * (1 - x))).const_mul (4 : ℝ)).mul_const
    (qcEta z Ω kT - 1)).const_add (1 : ℝ)).sqrt hApos.ne').const_add (1 : ℝ)
  have hN := (hasDerivAt_id' (x := x * (1 - x))).const_mul (2 : ℝ)
  have hDne : 1 + √(1 + 4 * (x * (1 - x)) * (qcEta z Ω kT - 1)) ≠ 0 := by positivity
  obtain ⟨g', hg⟩ : ∃ g' : ℝ, HasDerivAt
      (fun p : ℝ => 2 * p / (1 + √(1 + 4 * p * (qcEta z Ω kT - 1)))) g' (x * (1 - x)) :=
    ⟨_, hN.fun_div hS hDne⟩
  have hin : HasDerivAt (fun y : ℝ => y * (1 - y)) (1 * (1 - x) + x * -1) x :=
    (hasDerivAt_id' (x := x)).fun_mul ((hasDerivAt_id' (x := x)).const_sub 1)
  have hfun : qcPairFraction z Ω kT = fun y : ℝ =>
      2 * (y * (1 - y)) / (1 + √(1 + 4 * (y * (1 - y)) * (qcEta z Ω kT - 1))) := by
    funext y
    rw [qcPairFraction, qcBeta, mul_assoc (2 : ℝ) y (1 - y), mul_assoc (4 : ℝ) y (1 - y)]
  refine ⟨g', ?_⟩
  rw [hfun]
  have hcomp := hg.comp x hin
  convert hcomp using 1
  · funext y
    congr 2 <;> ring
  · ring

/-- **First derivative (envelope theorem).** On `(0, 1)` the full quasichemical free energy has
derivative `qcExchangePotential`: the `q`-derivative term drops out because the equilibrium pair
fraction is stationary. -/
theorem hasDerivAt_qcFreeEnergy {z Ω kT x : ℝ} (hz : 0 < z) (hkT : 0 < kT)
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (qcFreeEnergy z Ω kT) (qcExchangePotential z Ω kT x) x := by
  obtain ⟨hq0, hqA, hqB⟩ := qcPairFraction_mem (z := z) (Ω := Ω) (kT := kT) hx
  obtain ⟨g', hQ⟩ := qcPairFraction_hasDerivAt (z := z) (Ω := Ω) (kT := kT) hx
  -- The equilibrium pair fraction is a stationary point of the pair free energy in `q`.
  have hstat : Ω + kT * (z / 2) * (2 * Real.log (qcPairFraction z Ω kT x) -
      Real.log (x - qcPairFraction z Ω kT x) - Real.log (1 - x - qcPairFraction z Ω kT x)) = 0 := by
    rw [qcPairFreeEnergy_stationary_iff hz hkT hq0 hqA hqB,
      quasichemical_fraction_iff hx hq0 hqA hqB]
  -- Every entropy term has the shape `f ↦ f log f`; differentiate it by the chain rule.
  have hml : ∀ {f : ℝ → ℝ} {f' : ℝ}, f x ≠ 0 → HasDerivAt f f' x →
      HasDerivAt (fun y => f y * Real.log (f y)) ((Real.log (f x) + 1) * f') x :=
    fun hf hd => (Real.hasDerivAt_mul_log hf).comp x hd
  have hAA := hml (f := fun y => y - qcPairFraction z Ω kT y) (sub_pos.mpr hqA).ne'
    ((hasDerivAt_id' (x := x)).fun_sub hQ)
  have hBB := hml (f := fun y => 1 - y - qcPairFraction z Ω kT y) (by linarith : (0 : ℝ) <
      1 - x - qcPairFraction z Ω kT x).ne'
    (((hasDerivAt_id' (x := x)).const_sub (1 : ℝ)).fun_sub hQ)
  have hAB := hml (f := qcPairFraction z Ω kT) hq0.ne' hQ
  have hPA := hml (f := fun y => y) hx.1.ne' (hasDerivAt_id' (x := x))
  have hPB := hml (f := fun y => 1 - y) (sub_pos.mpr hx.2).ne'
    ((hasDerivAt_id' (x := x)).const_sub (1 : ℝ))
  -- Assemble `F = Ω q + kT (z/2) (pair entropy terms) − (z − 1) kT (point entropy terms)`.
  have hF := ((hQ.const_mul Ω).fun_add
      (((hAA.fun_add hBB).fun_add (hAB.const_mul (2 : ℝ))).const_mul (kT * (z / 2)))).fun_sub
    ((hPA.fun_add hPB).const_mul ((z - 1) * kT))
  refine hF.congr_deriv ?_
  -- The `q'`-terms collect into `q' · ∂_q F`, which vanishes by stationarity.
  unfold qcExchangePotential
  linear_combination (g' * (1 - 2 * x)) * hstat

/-- Derivative of the exchange potential at `x = 1/2`:
`μ'(1/2) = kT (2z/exp(Ω/(z kT)) − 2z + 4)`. -/
theorem hasDerivAt_qcExchangePotential_half (z Ω kT : ℝ) :
    HasDerivAt (qcExchangePotential z Ω kT)
      (kT * (2 * z / Real.exp (Ω / (z * kT)) - 2 * z + 4)) (1 / 2) := by
  have hx : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨hq0, hqA, hqB⟩ := qcPairFraction_mem (z := z) (Ω := Ω) (kT := kT) hx
  obtain ⟨g', hg⟩ := qcPairFraction_hasDerivAt (z := z) (Ω := Ω) (kT := kT) hx
  have hQ : HasDerivAt (qcPairFraction z Ω kT) 0 (1 / 2) := hg.congr_deriv (by norm_num)
  have hE : 0 < Real.exp (Ω / (z * kT)) := Real.exp_pos _
  have h1E : 1 + Real.exp (Ω / (z * kT)) ≠ 0 := by positivity
  have h2E : 2 * (1 + Real.exp (Ω / (z * kT))) ≠ 0 := by positivity
  have hq1 : qcPairFraction z Ω kT (1 / 2) * (1 + Real.exp (Ω / (z * kT))) = 1 / 2 := by
    unfold qcPairFraction
    rw [qcBeta_half, div_mul_cancel₀ _ h1E]
    norm_num
  have hUval : (1 : ℝ) / 2 - qcPairFraction z Ω kT (1 / 2) =
      Real.exp (Ω / (z * kT)) / (2 * (1 + Real.exp (Ω / (z * kT)))) := by
    rw [eq_div_iff h2E]
    linear_combination (-2 : ℝ) * hq1
  have hVval : (1 : ℝ) - 1 / 2 - qcPairFraction z Ω kT (1 / 2) =
      Real.exp (Ω / (z * kT)) / (2 * (1 + Real.exp (Ω / (z * kT)))) := by
    rw [eq_div_iff h2E]
    linear_combination (-2 : ℝ) * hq1
  have hUne : (1 : ℝ) / 2 - qcPairFraction z Ω kT (1 / 2) ≠ 0 := (sub_pos.mpr hqA).ne'
  have hVne : (1 : ℝ) - 1 / 2 - qcPairFraction z Ω kT (1 / 2) ≠ 0 := by
    have h : 0 < (1 : ℝ) - 1 / 2 - qcPairFraction z Ω kT (1 / 2) := by linarith
    exact h.ne'
  have hU := (hasDerivAt_id' (x := (1 / 2 : ℝ))).fun_sub hQ
  have hV := ((hasDerivAt_id' (x := (1 / 2 : ℝ))).const_sub (1 : ℝ)).fun_sub hQ
  have hX := (hasDerivAt_id' (x := (1 / 2 : ℝ))).log (by norm_num)
  have hY := ((hasDerivAt_id' (x := (1 / 2 : ℝ))).const_sub (1 : ℝ)).log (by norm_num)
  have hAll := ((((hU.log hUne).fun_sub (hV.log hVne)).const_mul (z / 2)).fun_sub
    ((hX.fun_sub hY).const_mul (z - 1))).const_mul kT
  refine hAll.congr_deriv ?_
  rw [hUval, hVval]
  simp only [div_div_eq_mul_div]
  linear_combination (2 * kT * z) * mul_inv_cancel₀ hE.ne'

/-- **Second derivative at equal composition.** For `z > 0`, `kT > 0`,
`F''(1/2) = kT (2z/exp(Ω/(z kT)) − 2z + 4)`. -/
theorem deriv_deriv_qcFreeEnergy_half {z Ω kT : ℝ} (hz : 0 < z) (hkT : 0 < kT) :
    deriv (deriv (qcFreeEnergy z Ω kT)) (1 / 2) =
      kT * (2 * z / Real.exp (Ω / (z * kT)) - 2 * z + 4) := by
  have hx : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hev : deriv (qcFreeEnergy z Ω kT) =ᶠ[𝓝 (1 / 2 : ℝ)] qcExchangePotential z Ω kT := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact (hasDerivAt_qcFreeEnergy hz hkT hy).deriv
  rw [hev.deriv_eq, (hasDerivAt_qcExchangePotential_half z Ω kT).deriv]

/-- **Quasichemical critical condition.** For `z > 2`, `kT > 0`, the second derivative of the
quasichemical free energy at `x = 1/2` vanishes iff `exp(Ω/(z kT)) = z/(z − 2)`. -/
theorem qcFreeEnergy_critical_iff {z Ω kT : ℝ} (hz : 2 < z) (hkT : 0 < kT) :
    deriv (deriv (qcFreeEnergy z Ω kT)) (1 / 2) = 0 ↔
      Real.exp (Ω / (z * kT)) = z / (z - 2) := by
  have hz0 : 0 < z := by linarith
  have hE : Real.exp (Ω / (z * kT)) ≠ 0 := (Real.exp_pos _).ne'
  have hz2 : z - 2 ≠ 0 := (sub_pos.mpr hz).ne'
  rw [deriv_deriv_qcFreeEnergy_half hz0 hkT, mul_eq_zero, or_iff_right hkT.ne', eq_div_iff hz2]
  have hEE : 2 * z / Real.exp (Ω / (z * kT)) * Real.exp (Ω / (z * kT)) = 2 * z :=
    div_mul_cancel₀ _ hE
  constructor
  · intro h
    linear_combination (-Real.exp (Ω / (z * kT)) / 2) * h + (1 / 2 : ℝ) * hEE
  · intro h
    have h2 : 2 * z / Real.exp (Ω / (z * kT)) = 2 * (z - 2) := by
      rw [div_eq_iff hE]
      linear_combination (-2 : ℝ) * h
    rw [h2]
    ring

/-- The quasichemical critical temperature is positive for `z > 2`, `Ω > 0`. -/
theorem qcCriticalKT_pos {z Ω : ℝ} (hz : 2 < z) (hΩ : 0 < Ω) : 0 < qcCriticalKT z Ω := by
  have hL : 0 < Real.log (z / (z - 2)) :=
    Real.log_pos ((one_lt_div (by linarith)).mpr (by linarith))
  exact div_pos hΩ (mul_pos (by linarith) hL)

/-- The closed form solves the critical condition: `exp(Ω/(z kT_c)) = z/(z − 2)`. -/
theorem exp_qcCriticalKT {z Ω : ℝ} (hz : 2 < z) (hΩ : 0 < Ω) :
    Real.exp (Ω / (z * qcCriticalKT z Ω)) = z / (z - 2) := by
  have hz0 : 0 < z := by linarith
  have hd : 0 < z - 2 := by linarith
  have hlog : Real.log (z / (z - 2)) ≠ 0 :=
    (Real.log_pos ((one_lt_div hd).mpr (by linarith))).ne'
  -- `z · kT_c = Ω / ln(z/(z − 2))`, so the exponent is exactly `ln(z/(z − 2))`.
  have harg : Ω / (z * qcCriticalKT z Ω) = Real.log (z / (z - 2)) := by
    unfold qcCriticalKT
    field_simp
  rw [harg]
  exact Real.exp_log (div_pos hz0 hd)

/-- At the critical temperature Guggenheim's `β` at `x = 1/2` equals `z/(z − 2)`. -/
theorem qcBeta_half_qcCriticalKT {z Ω : ℝ} (hz : 2 < z) (hΩ : 0 < Ω) :
    qcBeta z Ω (qcCriticalKT z Ω) (1 / 2) = z / (z - 2) := by
  rw [qcBeta_half, exp_qcCriticalKT hz hΩ]

/-- **Quasichemical critical temperature.** For `z > 2`, `Ω > 0`, `kT > 0`, the second derivative
of the quasichemical free energy at `x = 1/2` vanishes iff `kT = Ω / (z ln(z/(z − 2)))`. -/
theorem qcFreeEnergy_critical_iff_kT {z Ω kT : ℝ} (hz : 2 < z) (hΩ : 0 < Ω) (hkT : 0 < kT) :
    deriv (deriv (qcFreeEnergy z Ω kT)) (1 / 2) = 0 ↔ kT = qcCriticalKT z Ω := by
  have hz0 : z ≠ 0 := (by linarith : (0 : ℝ) < z).ne'
  have hL : Real.log (z / (z - 2)) ≠ 0 :=
    (Real.log_pos ((one_lt_div (by linarith)).mpr (by linarith))).ne'
  rw [qcFreeEnergy_critical_iff hz hkT]
  constructor
  · intro h
    have hlog := congrArg Real.log h
    rw [Real.log_exp] at hlog
    unfold qcCriticalKT
    rw [eq_div_iff (mul_ne_zero hz0 hL), ← hlog, mul_div_assoc', mul_div_assoc',
      div_eq_iff (mul_ne_zero hz0 hkT.ne')]
    ring
  · intro h
    rw [h]
    exact exp_qcCriticalKT hz hΩ

/-- **Bragg–Williams limit of the critical temperature.** As `z → ∞` at fixed `Ω`,
`kT_c = Ω/(z ln(z/(z − 2))) → Ω/2`, the regular-solution critical temperature of PT-09. -/
theorem tendsto_qcCriticalKT_atTop (Ω : ℝ) :
    Tendsto (fun z => qcCriticalKT z Ω) atTop (𝓝 (Ω / 2)) := by
  have h1 : Tendsto (fun z : ℝ => z * Real.log (1 + -2 / z)) atTop (𝓝 (-2)) :=
    Real.tendsto_mul_log_one_add_div_atTop (-2)
  have h2 : Tendsto (fun z : ℝ => z * Real.log (z / (z - 2))) atTop (𝓝 2) := by
    have h := h1.neg
    rw [neg_neg] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (2 : ℝ)] with z hz
    have hz0 : z ≠ 0 := (by linarith : (0 : ℝ) < z).ne'
    have e : (1 : ℝ) + -2 / z = (z - 2) / z := by
      rw [sub_div, div_self hz0]
      ring
    have hz2 : z - 2 ≠ 0 := by linarith
    have e2 : z / (z - 2) = ((z - 2) / z)⁻¹ := by
      field_simp [hz0, hz2]
    show -(z * Real.log (1 + -2 / z)) = z * Real.log (z / (z - 2))
    rw [e, e2, Real.log_inv]
    ring
  have h3 := (tendsto_const_nhds (x := Ω) (f := (atTop : Filter ℝ))).div h2 two_ne_zero
  exact Tendsto.congr (fun _ => rfl) h3

end Coelestis.PhaseTransformations
