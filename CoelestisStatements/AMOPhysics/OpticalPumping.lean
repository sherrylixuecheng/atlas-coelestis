import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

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

Not covered: the D1 branching ratios `1/3, 2/3` are entered as data (they are the squared
Clebsch–Gordan coefficients `⟨½ ½; 1 0 | ½ ½⟩² = 1/3`, `⟨½ −½; 1 1 | ½ ½⟩² = 2/3`) and not
derived from a Clebsch–Gordan library; excitation rates proportional to absorption
Clebsch–Gordan coefficients are not imposed; excited-state populations, Zeeman and
hyperfine coherences, hyperfine-resolved pumping, light shifts, radiation trapping, nonuniform
relaxation and the time dependence `p(t) → p∞` are not treated.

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

end Coelestis.AMOPhysics
