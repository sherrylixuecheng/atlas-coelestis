import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.ODE.ExistUnique
import PhyslibAlpha.QuantumMechanics.AngularMomentum.ClebschGordanCoefficients

/-!
# AM-30 · Optical pumping: σ⁺ light polarizes the ground sublevels

Kastler optical pumping as a Markov rate equation on the populations of the ground Zeeman
sublevels. The `d` ground sublevels are labelled by `i : Fin d`, with `i` standing for
`m = i − J` (so `i = 0` is `m = −J` and `i = d − 1` is the stretched state `m = +J`).

**Model (a modelling choice, stated as hypotheses).** Circularly polarized σ⁺ light excites
sublevel `i` at rate `Γ i ≥ 0` (absorption with `Δm = +1`, AM-05). The excited atom decays
spontaneously back to ground sublevel `j` with branching ratio `b i j ≥ 0`, `∑ j, b i j = 1`
(in the physical model, squared Clebsch–Gordan coefficients). The excitation is taken as
instantaneous on the time scale of the ground populations (no excited-state populations, no
coherences, no light shifts), so the populations `p` obey `dp/dt = Q p` with the generator

  `(Q p) j = ∑ k, Γ k b k j p k − Γ j p j`  (`pumpGenerator`).

The selection rules enter only through **no downward branching**: `b i j = 0` for `j < i`.
This follows from `Δm = +1` absorption followed by `Δm ∈ {−1, 0, +1}` emission, which gives
`j ∈ {i, i+1, i+2}` (`noDownward_of_sigmaPlus`). A level whose *net loss rate*
`Γ i (1 − b i i)` vanishes is a trap: either dark (`Γ i = 0`, no σ⁺ transition available) or a
closed cycling transition (`b i i = 1`). Relaxation (spin-exchange, wall collisions) is modelled
by the uniform generator `(R p) j = (∑ p)/d − p j` with rate `γ > 0` (`relaxGenerator`).

Stated:
* `Q` and `R` are Markov generators (nonnegative off-diagonal entries, zero column sums);
* without relaxation, `Q p = 0` holds iff `Γ i (1 − b i i) p i = 0` for every `i`: the stationary
  distributions are exactly those supported on the trap levels;
* the stretched state `m = +J` is always a trap; if every other level is pumped with a positive
  net loss rate, the unique stationary distribution is `δ_{m = +J}` (full polarization);
* with relaxation `γ > 0` there exists a unique stationary distribution, every entry is strictly
  positive (full rank), and if some level has a positive net loss rate its mean `⟨m⟩` is strictly
  above the unpolarized (uniform) mean;
* the D1 case `J = 1/2 → J' = 1/2`: from `m = −1/2` σ⁺ excitation reaches `m' = +1/2`, which
  decays to `m = +1/2` with `1/3` and to `m = −1/2` with `2/3`; `m = +1/2` is dark. Without
  relaxation the unique stationary distribution is `(0, 1)`; with relaxation it is
  `p₊ = (2Γ + 3γ)/(2Γ + 6γ)`, `p₋ = 3γ/(2Γ + 6γ)`, polarization `p₊ − p₋ = Γ/(Γ + 3γ)`.

Proof sketch: by the no-downward rule the population equation at level `j` involves only
levels `k ≤ j`, so `Q` is lower triangular with diagonal `−Γ j (1 − b j j)`; strong induction
from `m = −J` upward gives every claim. Existence with relaxation uses that the triangular
matrix `Q − γ` is injective, hence invertible. The mean statement uses that every jump raises
`m` (drift `≥ 1 − b k k`) while relaxation pulls `⟨m⟩` toward the uniform mean at rate `γ`.

The D1 branching ratios `1/3, 2/3` are entered as data in `d1Branching` and identified with the
squared Clebsch–Gordan coefficients `⟨½ ½; 1 0 | ½ ½⟩² = 1/3`, `⟨½ −½; 1 1 | ½ ½⟩² = 2/3` of
physlib in `d1Branching_eq_cg_sq`; the time evolution `p(t) = exp(t L) p₀` and its convergence
to the steady state with relaxation are in the last section.

Not covered: in the general theorems the rates and branching ratios are hypotheses, not computed
from Clebsch–Gordan coefficients; the dipole Wigner–Eckart step identifying branching ratios
with squared Clebsch–Gordan coefficients is not formalized; excitation rates proportional to
absorption Clebsch–Gordan coefficients are not imposed; excited-state populations, Zeeman and
hyperfine coherences, hyperfine-resolved pumping, light shifts, radiation trapping, nonuniform
relaxation and convergence in time without relaxation for general `d` are not treated.

Catalogue id: AM-30 (depends AM-05).
-/

namespace Coelestis.AMOPhysics

open Finset

variable {d : ℕ}

/-- Optical-pumping generator on ground populations: `(Q p) j = ∑ k, Γ k b k j p k − Γ j p j`.
`Γ k` is the σ⁺ excitation rate from sublevel `k`, `b k j` the branching ratio of the decay back
to sublevel `j`. -/
def pumpGenerator (Γ : Fin d → ℝ) (b : Fin d → Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  fun j k => Γ k * b k j - if j = k then Γ k else 0

/-- Uniform relaxation generator `(R p) j = (∑ p)/d − p j`. -/
noncomputable def relaxGenerator (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  fun j k => 1 / d - if j = k then 1 else 0

/-- Optical pumping with uniform relaxation at rate `γ`: `Q + γ R`. -/
noncomputable def pumpRelaxGenerator (Γ : Fin d → ℝ) (b : Fin d → Fin d → ℝ) (γ : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  pumpGenerator Γ b + γ • relaxGenerator d

/-- `p` is a probability distribution on the ground sublevels. -/
def IsDistribution (p : Fin d → ℝ) : Prop := (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

/-- `p` is stationary for the generator `Q`. -/
def IsStationary (Q : Matrix (Fin d) (Fin d) ℝ) (p : Fin d → ℝ) : Prop := Q.mulVec p = 0

/-- Net loss rate `Γ i (1 − b i i)` of sublevel `i`; it vanishes for trap levels. -/
def netLossRate (Γ : Fin d → ℝ) (b : Fin d → Fin d → ℝ) (i : Fin d) : ℝ := Γ i * (1 - b i i)

/-! ### Generator properties -/

/-- Off-diagonal entries of the pumping generator are nonnegative. -/
theorem pumpGenerator_offDiag_nonneg (Γ : Fin d → ℝ) (b : Fin d → Fin d → ℝ)
    (hRate : ∀ i, 0 ≤ Γ i) (hNonneg : ∀ i j, 0 ≤ b i j) {j k : Fin d} (hjk : j ≠ k) :
    0 ≤ pumpGenerator Γ b j k := by
  sorry

/-- Columns of the pumping generator sum to zero (population is conserved). -/
theorem pumpGenerator_colSum (Γ : Fin d → ℝ) (b : Fin d → Fin d → ℝ)
    (hSum : ∀ i, ∑ j, b i j = 1) (k : Fin d) : ∑ j, pumpGenerator Γ b j k = 0 := by
  sorry

/-- Off-diagonal entries of the relaxation generator are nonnegative. -/
theorem relaxGenerator_offDiag_nonneg {j k : Fin d} (hjk : j ≠ k) :
    0 ≤ relaxGenerator d j k := by
  sorry

/-- Columns of the relaxation generator sum to zero. -/
theorem relaxGenerator_colSum (k : Fin d) : ∑ j, relaxGenerator d j k = 0 := by
  sorry

/-- The σ⁺ selection rules (`Δm = +1` up, `Δm ∈ {−1, 0, 1}` down) forbid downward branching. -/
theorem noDownward_of_sigmaPlus (b : Fin d → Fin d → ℝ)
    (hSelect : ∀ i j, b i j ≠ 0 → (i : ℕ) ≤ j ∧ (j : ℕ) ≤ i + 2) :
    ∀ i j, j < i → b i j = 0 := by
  sorry

/-! ### Auxiliary lemmas -/

theorem pumpGenerator_mulVec (Γ : Fin d → ℝ) (b : Fin d → Fin d → ℝ) (p : Fin d → ℝ)
    (j : Fin d) :
    (pumpGenerator Γ b).mulVec p j = ∑ k, Γ k * b k j * p k - Γ j * p j := by
  sorry

theorem relaxGenerator_mulVec (p : Fin d → ℝ) (j : Fin d) :
    (relaxGenerator d).mulVec p j = (∑ k, p k) / d - p j := by
  sorry

theorem pumpRelaxGenerator_mulVec (Γ : Fin d → ℝ) (b : Fin d → Fin d → ℝ) (γ : ℝ)
    (p : Fin d → ℝ) (j : Fin d) :
    (pumpRelaxGenerator Γ b γ).mulVec p j =
      ∑ k, Γ k * b k j * p k - Γ j * p j + γ * ((∑ k, p k) / d - p j) := by
  sorry

/-- A row of branching ratios with `b k k = 1` has no other entries. -/
theorem branching_eq_zero_of_diag_eq_one {b : Fin d → Fin d → ℝ}
    (hNonneg : ∀ i j, 0 ≤ b i j) (hSum : ∀ i, ∑ j, b i j = 1) {k j : Fin d} (hjk : j ≠ k)
    (hDiag : b k k = 1) : b k j = 0 := by
  sorry

theorem branching_diag_le_one {b : Fin d → Fin d → ℝ}
    (hNonneg : ∀ i j, 0 ≤ b i j) (hSum : ∀ i, ∑ j, b i j = 1) (k : Fin d) : b k k ≤ 1 := by
  sorry

theorem netLossRate_nonneg {Γ : Fin d → ℝ} {b : Fin d → Fin d → ℝ} (hRate : ∀ i, 0 ≤ Γ i)
    (hNonneg : ∀ i j, 0 ≤ b i j) (hSum : ∀ i, ∑ j, b i j = 1) (k : Fin d) :
    0 ≤ netLossRate Γ b k := by
  sorry

/-- No population flows out of a level whose net loss vanishes, except back into itself. -/
theorem flow_eq_zero_of_trap {Γ : Fin d → ℝ} {b : Fin d → Fin d → ℝ} {p : Fin d → ℝ}
    (hNonneg : ∀ i j, 0 ≤ b i j) (hSum : ∀ i, ∑ j, b i j = 1) {k j : Fin d} (hjk : j ≠ k)
    (hTrap : netLossRate Γ b k * p k = 0) : Γ k * b k j * p k = 0 := by
  sorry

/-- The inflow into level `j` reduces to its self-loop once all lower levels are traps. -/
theorem inflow_eq_diag {Γ : Fin d → ℝ} {b : Fin d → Fin d → ℝ} {p : Fin d → ℝ}
    (hNoDown : ∀ i j, j < i → b i j = 0) (j : Fin d)
    (hLower : ∀ k, k < j → Γ k * b k j * p k = 0) :
    ∑ k, Γ k * b k j * p k = Γ j * b j j * p j := by
  sorry

/-! ### Without relaxation: pumping into the trap levels -/

/-- Stationary states of pure optical pumping are exactly the population vectors supported on
the trap levels (zero net loss rate `Γ i (1 − b i i)`). -/
theorem pump_stationary_iff (Γ : Fin d → ℝ) (b : Fin d → Fin d → ℝ)
    (hNonneg : ∀ i j, 0 ≤ b i j) (hSum : ∀ i, ∑ j, b i j = 1)
    (hNoDown : ∀ i j, j < i → b i j = 0) (p : Fin d → ℝ) :
    IsStationary (pumpGenerator Γ b) p ↔ ∀ i, netLossRate Γ b i * p i = 0 := by
  sorry

/-- The stretched state `m = +J` is always a trap: it is either dark or a closed cycle. -/
theorem stretched_netLossRate_eq_zero {n : ℕ} (Γ : Fin (n + 1) → ℝ)
    (b : Fin (n + 1) → Fin (n + 1) → ℝ) (hSum : ∀ i, ∑ j, b i j = 1)
    (hNoDown : ∀ i j, j < i → b i j = 0) : netLossRate Γ b (Fin.last n) = 0 := by
  sorry

/-- **Full polarization.** If every sublevel below the stretched state has positive net loss
(it is pumped and its decay can raise `m`), the unique stationary distribution of pure optical
pumping is the stretched state `m = +J`. -/
theorem pump_unique_stationary {n : ℕ} (Γ : Fin (n + 1) → ℝ)
    (b : Fin (n + 1) → Fin (n + 1) → ℝ)
    (hNonneg : ∀ i j, 0 ≤ b i j) (hSum : ∀ i, ∑ j, b i j = 1)
    (hNoDown : ∀ i j, j < i → b i j = 0)
    (hPumped : ∀ i, i ≠ Fin.last n → netLossRate Γ b i ≠ 0) (p : Fin (n + 1) → ℝ) :
    (IsDistribution p ∧ IsStationary (pumpGenerator Γ b) p) ↔
      p = Pi.single (Fin.last n) 1 := by
  sorry

/-! ### With relaxation: a unique full-rank polarized state -/

/-- Stationarity with relaxation, for a normalized `p`, written level by level. -/
theorem pumpRelax_stationary_eq {n : ℕ} {Γ : Fin (n + 1) → ℝ}
    {b : Fin (n + 1) → Fin (n + 1) → ℝ} {γ : ℝ} {p : Fin (n + 1) → ℝ} (hNorm : ∑ i, p i = 1)
    (hStat : IsStationary (pumpRelaxGenerator Γ b γ) p) (j : Fin (n + 1)) :
    ∑ k, Γ k * b k j * p k - Γ j * p j + γ * (1 / (n + 1) - p j) = 0 := by
  sorry

/-- **Full rank.** With relaxation `γ > 0`, every stationary normalized population vector is
strictly positive on every sublevel. -/
theorem pumpRelax_stationary_pos {n : ℕ} (Γ : Fin (n + 1) → ℝ)
    (b : Fin (n + 1) → Fin (n + 1) → ℝ) (γ : ℝ) (hRate : ∀ i, 0 ≤ Γ i)
    (hNonneg : ∀ i j, 0 ≤ b i j) (hSum : ∀ i, ∑ j, b i j = 1)
    (hNoDown : ∀ i j, j < i → b i j = 0) (hRelax : 0 < γ) (p : Fin (n + 1) → ℝ)
    (hNorm : ∑ i, p i = 1) (hStat : IsStationary (pumpRelaxGenerator Γ b γ) p) :
    ∀ j, 0 < p j := by
  sorry

/-- With `γ > 0` the triangular system `(Q − γ) r = 0` has only the zero solution. -/
theorem pump_sub_relax_eq_zero {n : ℕ} {Γ : Fin (n + 1) → ℝ}
    {b : Fin (n + 1) → Fin (n + 1) → ℝ} {γ : ℝ} (hRate : ∀ i, 0 ≤ Γ i)
    (hNonneg : ∀ i j, 0 ≤ b i j) (hSum : ∀ i, ∑ j, b i j = 1)
    (hNoDown : ∀ i j, j < i → b i j = 0) (hRelax : 0 < γ) {r : Fin (n + 1) → ℝ}
    (hEq : ∀ j, ∑ k, Γ k * b k j * r k - Γ j * r j - γ * r j = 0) : r = 0 := by
  sorry

/-- Existence and uniqueness with relaxation: for `γ > 0` there is exactly one stationary
probability distribution. -/
theorem pumpRelax_existsUnique {n : ℕ} (Γ : Fin (n + 1) → ℝ)
    (b : Fin (n + 1) → Fin (n + 1) → ℝ) (γ : ℝ) (hRate : ∀ i, 0 ≤ Γ i)
    (hNonneg : ∀ i j, 0 ≤ b i j) (hSum : ∀ i, ∑ j, b i j = 1)
    (hNoDown : ∀ i j, j < i → b i j = 0) (hRelax : 0 < γ) :
    ∃! p : Fin (n + 1) → ℝ, IsDistribution p ∧ IsStationary (pumpRelaxGenerator Γ b γ) p := by
  sorry

/-- Mean of `i` (that is, `m + J`) in a population vector. -/
def meanIndex {d : ℕ} (p : Fin d → ℝ) : ℝ := ∑ i : Fin d, (i.val : ℝ) * p i

/-- **Polarization.** With relaxation `γ > 0`, if some sublevel has a positive net loss rate,
the stationary mean `⟨m⟩` lies strictly above its value `∑ i, i/(n+1)` in the unpolarized
(uniform) state. -/
theorem pumpRelax_mean_gt_unpolarized {n : ℕ} (Γ : Fin (n + 1) → ℝ)
    (b : Fin (n + 1) → Fin (n + 1) → ℝ) (γ : ℝ) (hRate : ∀ i, 0 ≤ Γ i)
    (hNonneg : ∀ i j, 0 ≤ b i j) (hSum : ∀ i, ∑ j, b i j = 1)
    (hNoDown : ∀ i j, j < i → b i j = 0) (hRelax : 0 < γ)
    (hSomePumped : ∃ k, netLossRate Γ b k ≠ 0) (p : Fin (n + 1) → ℝ)
    (hNorm : ∑ i, p i = 1) (hStat : IsStationary (pumpRelaxGenerator Γ b γ) p) :
    meanIndex (fun _ : Fin (n + 1) => 1 / ((n : ℝ) + 1)) < meanIndex p := by
  sorry

/-! ### The D1 line `J = 1/2 → J' = 1/2` -/

/-- σ⁺ pumping rates on the D1 line: `m = −1/2` (index 0) is pumped at rate `Γp`, the
stretched state `m = +1/2` (index 1) is dark (no `m' = +3/2` excited sublevel). -/
noncomputable def d1PumpRate (Γp : ℝ) : Fin 2 → ℝ := ![Γp, 0]

/-- D1 branching ratios. From `m = −1/2` the atom is excited to `m' = +1/2`, which decays to
`m = −1/2` with `⟨½ −½; 1 1 | ½ ½⟩² = 2/3` and to `m = +1/2` with `⟨½ ½; 1 0 | ½ ½⟩² = 1/3`.
The row of the dark level `m = +1/2` is never used; it is set to stay put. -/
noncomputable def d1Branching : Fin 2 → Fin 2 → ℝ := ![![2 / 3, 1 / 3], ![0, 1]]

theorem d1Branching_nonneg : ∀ i j, 0 ≤ d1Branching i j := by
  sorry

theorem d1Branching_sum : ∀ i, ∑ j, d1Branching i j = 1 := by
  sorry

theorem d1Branching_noDownward : ∀ i j, j < i → d1Branching i j = 0 := by
  sorry

/-- **D1 optical pumping without relaxation.** For `Γp > 0` the unique stationary distribution is
full polarization in the dark state `m = +1/2`. -/
theorem d1_unique_stationary (Γp : ℝ) (hPump : 0 < Γp) (p : Fin 2 → ℝ) :
    (IsDistribution p ∧ IsStationary (pumpGenerator (d1PumpRate Γp) d1Branching) p) ↔
      p = ![0, 1] := by
  sorry

/-- **D1 optical pumping with relaxation.** For `Γp ≥ 0` and `γ > 0` the stationary distribution
is `p₋ = 3γ/(2Γp + 6γ)`, `p₊ = (2Γp + 3γ)/(2Γp + 6γ)`. -/
theorem d1_relax_stationary_iff (Γp γ : ℝ) (hPump : 0 ≤ Γp) (hRelax : 0 < γ) (p : Fin 2 → ℝ) :
    (IsDistribution p ∧ IsStationary (pumpRelaxGenerator (d1PumpRate Γp) d1Branching γ) p) ↔
      p = ![3 * γ / (2 * Γp + 6 * γ), (2 * Γp + 3 * γ) / (2 * Γp + 6 * γ)] := by
  sorry

/-- **D1 polarization.** The stationary polarization with relaxation is
`p₊ − p₋ = Γp/(Γp + 3γ)`, and `p₊ > 1/2` as soon as `Γp > 0`. -/
theorem d1_relax_polarization (Γp γ : ℝ) (hPump : 0 < Γp) (hRelax : 0 < γ) :
    (2 * Γp + 3 * γ) / (2 * Γp + 6 * γ) - 3 * γ / (2 * Γp + 6 * γ) = Γp / (Γp + 3 * γ) ∧
      1 / 2 < (2 * Γp + 3 * γ) / (2 * Γp + 6 * γ) := by
  sorry

-- ==== appended: R-AM30 (Claude Opus 5.5 medium, 2026-12-25) ====

/-! ### AM-30 restore: Clebsch–Gordan branching and convergence in time

**Branching ratios.** For the D1 line `J = 1/2 → J' = 1/2` the excited sublevel `m' = +1/2`
reached by σ⁺ light from `m = −1/2` decays to the ground sublevel `m` with the photon
polarization `q = m' − m`. In the electric-dipole approximation the relative strength of this
channel is the squared Clebsch–Gordan coefficient `⟨J m; 1 q | J' m'⟩²` (Wigner–Eckart theorem;
this identification is the physical modelling step and is not formalized). With physlib's
`cgCoefficient` (Condon–Shortley convention, `j₁ = 1/2` the ground level, `j₂ = 1` the photon)
the two channels have `⟨½ −½; 1 1 | ½ ½⟩² = 2/3` and `⟨½ ½; 1 0 | ½ ½⟩² = 1/3`, which are the
entries of `d1Branching` used above; every other channel vanishes by the weight rule.

**Time dependence.** `rateEvolution L t p₀ = exp(t L) p₀` solves `dp/dt = L p`, and every
solution on `t ≥ 0` equals it. For any Markov generator `Q` plus uniform relaxation `γ R`, the
deviation from a stationary vector of the same total population contracts in `ℓ¹` at least as
`e^{−γt}`: on vectors of total sum zero `R = −1`, and `exp(t Q)` is column-stochastic. With
`γ > 0` every solution of the optical-pumping rate equation therefore converges to its steady
state. On the D1 line the deviation is an exact eigenvector, with decay rate `Γp/3 + γ`.

Not covered: convergence without relaxation (`γ = 0`) for general `d` (only the D1 case, by the
explicit solution), Clebsch–Gordan branching for other `J → J'` transitions, and the dipole
Wigner–Eckart step itself.
-/

open Filter Topology

/-- Solution `p(t) = exp(t L) p₀` of the rate equation `dp/dt = L p` with initial value `p₀`
(matrix exponential `NormedSpace.exp`). -/
noncomputable def rateEvolution {d : ℕ} (L : Matrix (Fin d) (Fin d) ℝ) (t : ℝ)
    (p₀ : Fin d → ℝ) : Fin d → ℝ :=
  (NormedSpace.exp (t • L)).mulVec p₀

/-! ### Clebsch–Gordan branching ratios for the D1 line -/

/-- Squared norm `⟨w₁, w₁⟩ = 6` of the highest-weight vector of `J = 1/2` in `V(1) ⊗ V(2)`
(`j₁ = 1/2`, `j₂ = 1`), in physlib's unnormalized basis. -/
theorem d1_hwNormSq : PhyslibAlpha.Sl2.hwNormSq 1 2 1 = 6 := by
  sorry

/-- `⟨½ ½; 1 0 | ½ ½⟩² = 1/3`: the decay `m' = +1/2 → m = +1/2` (π photon, `q = 0`). -/
theorem d1_cg_sq_dark : PhyslibAlpha.Sl2.cgCoefficient 1 2 1 0 0 1 ^ 2 = 1 / 3 := by
  sorry

/-- `⟨½ −½; 1 1 | ½ ½⟩² = 2/3`: the decay `m' = +1/2 → m = −1/2` (σ⁺ photon, `q = +1`). -/
theorem d1_cg_sq_bright : PhyslibAlpha.Sl2.cgCoefficient 1 2 1 0 1 0 ^ 2 = 2 / 3 := by
  sorry

/-- Weight rule: `⟨½ m; 1 q | ½ ½⟩ = 0` unless `m + q = 1/2`, so `m' = +1/2` decays only to
`m = ±1/2`. -/
theorem d1_cg_eq_zero {a b : ℕ} (h : a + b ≠ 1) :
    PhyslibAlpha.Sl2.cgCoefficient 1 2 1 0 a b = 0 := by
  sorry

/-- **D1 branching ratios from Clebsch–Gordan coefficients.** The row of `d1Branching` used by
the pumped level is the squared Clebsch–Gordan coefficient `⟨½ m; 1 q | ½ ½⟩²` of physlib, with
ground index `j` (`m = j − 1/2`), `a = 1 − j` and photon index `b = j` (`q = 1 − b`). -/
theorem d1Branching_eq_cg_sq (j : Fin 2) :
    d1Branching 0 j = PhyslibAlpha.Sl2.cgCoefficient 1 2 1 0 (1 - j.val) j.val ^ 2 := by
  sorry

/-! ### Time evolution `p(t) = exp(t L) p₀` and convergence to the steady state -/

section Dynamics

open scoped Matrix.Norms.Operator

variable {d : ℕ}

/-- Power series of `exp(t A) v`. -/
theorem exp_smul_mulVec_hasSum (A : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) (v : Fin d → ℝ) :
    HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹ * t ^ n) • (A ^ n).mulVec v)
      ((NormedSpace.exp (t • A)).mulVec v) := by
  sorry

/-- If all powers of `A` and `B` agree on `v`, so do `exp(t A)` and `exp(t B)`. -/
theorem exp_smul_mulVec_congr {A B : Matrix (Fin d) (Fin d) ℝ} {v : Fin d → ℝ}
    (h : ∀ n : ℕ, (A ^ n).mulVec v = (B ^ n).mulVec v) (t : ℝ) :
    (NormedSpace.exp (t • A)).mulVec v = (NormedSpace.exp (t • B)).mulVec v := by
  sorry

/-- `exp(t A) v = e^{tμ} v` for an eigenvector `A v = μ v`. -/
theorem exp_smul_mulVec_of_eigen {A : Matrix (Fin d) (Fin d) ℝ} {v : Fin d → ℝ} {μ : ℝ}
    (h : A.mulVec v = μ • v) (t : ℝ) :
    (NormedSpace.exp (t • A)).mulVec v = Real.exp (t * μ) • v := by
  sorry

/-- `exp(s · 1) = e^s · 1`. -/
theorem exp_smul_one (s : ℝ) :
    NormedSpace.exp (s • (1 : Matrix (Fin d) (Fin d) ℝ)) = Real.exp s • 1 := by
  sorry

/-- If the columns of `Q` sum to zero, the columns of `exp(t Q)` sum to one. -/
theorem exp_smul_colSum {Q : Matrix (Fin d) (Fin d) ℝ} (hCol : ∀ k, ∑ j, Q j k = 0) (t : ℝ)
    (k : Fin d) : ∑ j, NormedSpace.exp (t • Q) j k = 1 := by
  sorry

/-- If the off-diagonal entries of `Q` are nonnegative, `exp(t Q)` is entrywise nonnegative for
`t ≥ 0`. -/
theorem exp_smul_nonneg {Q : Matrix (Fin d) (Fin d) ℝ} (hOff : ∀ j k, j ≠ k → 0 ≤ Q j k)
    {t : ℝ} (ht : 0 ≤ t) (j k : Fin d) : 0 ≤ NormedSpace.exp (t • Q) j k := by
  sorry

/-- A column-stochastic matrix does not increase the `ℓ¹` norm. -/
theorem l1_mulVec_le {P : Matrix (Fin d) (Fin d) ℝ} (hP : ∀ j k, 0 ≤ P j k)
    (hCol : ∀ k, ∑ j, P j k = 1) (v : Fin d → ℝ) :
    ∑ j, |P.mulVec v j| ≤ ∑ k, |v k| := by
  sorry

/-- A matrix with zero column sums maps every vector to a vector of total sum zero. -/
theorem sum_mulVec_of_colSum {Q : Matrix (Fin d) (Fin d) ℝ} (hCol : ∀ k, ∑ j, Q j k = 0)
    (v : Fin d → ℝ) : ∑ j, Q.mulVec v j = 0 := by
  sorry

/-- On vectors of total sum zero, uniform relaxation acts as `−1`, so the powers of `Q + γ R`
agree with those of `Q − γ`. -/
theorem relax_pow_mulVec_of_sum_zero {Q : Matrix (Fin d) (Fin d) ℝ}
    (hCol : ∀ k, ∑ j, Q j k = 0) (γ : ℝ) {v : Fin d → ℝ} (hv : ∑ i, v i = 0) (n : ℕ) :
    ((Q + γ • relaxGenerator d) ^ n).mulVec v = ((Q - γ • 1) ^ n).mulVec v ∧
      ∑ i, ((Q - γ • 1) ^ n).mulVec v i = 0 := by
  sorry

/-- `exp(t (Q − γ)) v = e^{−γt} exp(t Q) v`. -/
theorem exp_smul_sub_mulVec (Q : Matrix (Fin d) (Fin d) ℝ) (γ t : ℝ) (v : Fin d → ℝ) :
    (NormedSpace.exp (t • (Q - γ • 1))).mulVec v =
      Real.exp (-(γ * t)) • (NormedSpace.exp (t • Q)).mulVec v := by
  sorry

/-- **Exponential contraction.** For a Markov generator `Q` (nonnegative off-diagonal entries,
zero column sums) with uniform relaxation at rate `γ`, the solution started at `p₀` approaches a
stationary vector `p∞` of the same total population at least as fast as `e^{−γt}` in `ℓ¹`. -/
theorem rateEvolution_l1_contraction (Q : Matrix (Fin d) (Fin d) ℝ)
    (hOff : ∀ j k, j ≠ k → 0 ≤ Q j k) (hCol : ∀ k, ∑ j, Q j k = 0) (γ : ℝ)
    (p₀ pInf : Fin d → ℝ) (hStat : IsStationary (Q + γ • relaxGenerator d) pInf)
    (hMass : ∑ i, p₀ i = ∑ i, pInf i) {t : ℝ} (ht : 0 ≤ t) :
    ∑ j, |rateEvolution (Q + γ • relaxGenerator d) t p₀ j - pInf j| ≤
      Real.exp (-(γ * t)) * ∑ j, |p₀ j - pInf j| := by
  sorry

/-- `t ↦ exp(t L) p₀` solves `dp/dt = L p`. -/
theorem rateEvolution_hasDerivAt (L : Matrix (Fin d) (Fin d) ℝ) (p₀ : Fin d → ℝ) (t : ℝ) :
    HasDerivAt (fun s => rateEvolution L s p₀) (L.mulVec (rateEvolution L t p₀)) t := by
  sorry

/-- `exp(0 · L) p₀ = p₀`. -/
theorem rateEvolution_zero (L : Matrix (Fin d) (Fin d) ℝ) (p₀ : Fin d → ℝ) :
    rateEvolution L 0 p₀ = p₀ := by
  sorry

/-- Every solution of `dp/dt = L p` on `t ≥ 0` is `exp(t L) p(0)`. -/
theorem rateEvolution_unique (L : Matrix (Fin d) (Fin d) ℝ) (p : ℝ → Fin d → ℝ)
    (hp : ∀ t, 0 ≤ t → HasDerivAt p (L.mulVec (p t)) t) {t : ℝ} (ht : 0 ≤ t) :
    p t = rateEvolution L t (p 0) := by
  sorry

end Dynamics

/-- **Optical pumping with relaxation: exponential approach to the steady state.** Every
solution of the rate equation `dp/dt = (Q + γ R) p` satisfies
`∑ |p(t) − p∞| ≤ e^{−γt} ∑ |p(0) − p∞|` for every stationary `p∞` of the same total population. -/
theorem pumpRelax_l1_contraction {d : ℕ} (Γ : Fin d → ℝ) (b : Fin d → Fin d → ℝ) (γ : ℝ)
    (hRate : ∀ i, 0 ≤ Γ i) (hNonneg : ∀ i j, 0 ≤ b i j) (hSum : ∀ i, ∑ j, b i j = 1)
    (p : ℝ → Fin d → ℝ)
    (hp : ∀ t, 0 ≤ t → HasDerivAt p ((pumpRelaxGenerator Γ b γ).mulVec (p t)) t)
    (pInf : Fin d → ℝ) (hStat : IsStationary (pumpRelaxGenerator Γ b γ) pInf)
    (hMass : ∑ i, p 0 i = ∑ i, pInf i) {t : ℝ} (ht : 0 ≤ t) :
    ∑ j, |p t j - pInf j| ≤ Real.exp (-(γ * t)) * ∑ j, |p 0 j - pInf j| := by
  sorry

/-- **Convergence `p(t) → p∞`.** With relaxation `γ > 0`, every solution of the optical-pumping
rate equation converges to the stationary vector of the same total population. -/
theorem pumpRelax_tendsto {d : ℕ} (Γ : Fin d → ℝ) (b : Fin d → Fin d → ℝ) (γ : ℝ)
    (hRate : ∀ i, 0 ≤ Γ i) (hNonneg : ∀ i j, 0 ≤ b i j) (hSum : ∀ i, ∑ j, b i j = 1)
    (hRelax : 0 < γ) (p : ℝ → Fin d → ℝ)
    (hp : ∀ t, 0 ≤ t → HasDerivAt p ((pumpRelaxGenerator Γ b γ).mulVec (p t)) t)
    (pInf : Fin d → ℝ) (hStat : IsStationary (pumpRelaxGenerator Γ b γ) pInf)
    (hMass : ∑ i, p 0 i = ∑ i, pInf i) :
    Tendsto p atTop (𝓝 pInf) := by
  sorry

/-- **D1 time evolution.** On the D1 line every solution relaxes to the stationary vector as a
single exponential with rate `Γp/3 + γ`: `p(t) = p∞ + e^{−(Γp/3 + γ)t} (p₀ − p∞)`. -/
theorem d1_evolution (Γp γ : ℝ) (p₀ pInf : Fin 2 → ℝ)
    (hStat : IsStationary (pumpRelaxGenerator (d1PumpRate Γp) d1Branching γ) pInf)
    (hMass : ∑ i, p₀ i = ∑ i, pInf i) (t : ℝ) :
    rateEvolution (pumpRelaxGenerator (d1PumpRate Γp) d1Branching γ) t p₀ =
      pInf + Real.exp (-((Γp / 3 + γ) * t)) • (p₀ - pInf) := by
  sorry

end Coelestis.AMOPhysics
