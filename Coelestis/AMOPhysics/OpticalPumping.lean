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

Proved:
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
  simp only [pumpGenerator, hjk, ite_false, sub_zero]
  exact mul_nonneg (hRate k) (hNonneg k j)

/-- Columns of the pumping generator sum to zero (population is conserved). -/
theorem pumpGenerator_colSum (Γ : Fin d → ℝ) (b : Fin d → Fin d → ℝ)
    (hSum : ∀ i, ∑ j, b i j = 1) (k : Fin d) : ∑ j, pumpGenerator Γ b j k = 0 := by
  simp only [pumpGenerator, Finset.sum_sub_distrib, ← Finset.mul_sum, hSum,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- Off-diagonal entries of the relaxation generator are nonnegative. -/
theorem relaxGenerator_offDiag_nonneg {j k : Fin d} (hjk : j ≠ k) :
    0 ≤ relaxGenerator d j k := by
  simp only [relaxGenerator, hjk, ite_false, sub_zero]
  positivity

/-- Columns of the relaxation generator sum to zero. -/
theorem relaxGenerator_colSum (k : Fin d) : ∑ j, relaxGenerator d j k = 0 := by
  have hd : (d : ℝ) ≠ 0 := by
    have : 0 < d := k.pos
    positivity
  simp only [relaxGenerator, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  field_simp
  norm_num

/-- The σ⁺ selection rules (`Δm = +1` up, `Δm ∈ {−1, 0, 1}` down) forbid downward branching. -/
theorem noDownward_of_sigmaPlus (b : Fin d → Fin d → ℝ)
    (hSelect : ∀ i j, b i j ≠ 0 → (i : ℕ) ≤ j ∧ (j : ℕ) ≤ i + 2) :
    ∀ i j, j < i → b i j = 0 := by
  intro i j hji
  by_contra hb
  exact absurd (hSelect i j hb).1 (by simpa using hji)

/-! ### Auxiliary lemmas -/

theorem pumpGenerator_mulVec (Γ : Fin d → ℝ) (b : Fin d → Fin d → ℝ) (p : Fin d → ℝ)
    (j : Fin d) :
    (pumpGenerator Γ b).mulVec p j = ∑ k, Γ k * b k j * p k - Γ j * p j := by
  simp only [Matrix.mulVec, dotProduct, pumpGenerator, sub_mul, Finset.sum_sub_distrib,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem relaxGenerator_mulVec (p : Fin d → ℝ) (j : Fin d) :
    (relaxGenerator d).mulVec p j = (∑ k, p k) / d - p j := by
  simp only [Matrix.mulVec, dotProduct, relaxGenerator, sub_mul, Finset.sum_sub_distrib,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.mul_sum]
  ring

theorem pumpRelaxGenerator_mulVec (Γ : Fin d → ℝ) (b : Fin d → Fin d → ℝ) (γ : ℝ)
    (p : Fin d → ℝ) (j : Fin d) :
    (pumpRelaxGenerator Γ b γ).mulVec p j =
      ∑ k, Γ k * b k j * p k - Γ j * p j + γ * ((∑ k, p k) / d - p j) := by
  simp only [pumpRelaxGenerator, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, pumpGenerator_mulVec, relaxGenerator_mulVec]

/-- A row of branching ratios with `b k k = 1` has no other entries. -/
theorem branching_eq_zero_of_diag_eq_one {b : Fin d → Fin d → ℝ}
    (hNonneg : ∀ i j, 0 ≤ b i j) (hSum : ∀ i, ∑ j, b i j = 1) {k j : Fin d} (hjk : j ≠ k)
    (hDiag : b k k = 1) : b k j = 0 := by
  have hSplit := Finset.add_sum_erase Finset.univ (b k) (Finset.mem_univ k)
  rw [hSum, hDiag] at hSplit
  have hZero : ∑ x ∈ Finset.univ.erase k, b k x = 0 := by linarith
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hNonneg k x)] at hZero
  exact hZero j (Finset.mem_erase.2 ⟨hjk, Finset.mem_univ j⟩)

theorem branching_diag_le_one {b : Fin d → Fin d → ℝ}
    (hNonneg : ∀ i j, 0 ≤ b i j) (hSum : ∀ i, ∑ j, b i j = 1) (k : Fin d) : b k k ≤ 1 := by
  rw [← hSum k]
  exact Finset.single_le_sum (fun x _ => hNonneg k x) (Finset.mem_univ k)

theorem netLossRate_nonneg {Γ : Fin d → ℝ} {b : Fin d → Fin d → ℝ} (hRate : ∀ i, 0 ≤ Γ i)
    (hNonneg : ∀ i j, 0 ≤ b i j) (hSum : ∀ i, ∑ j, b i j = 1) (k : Fin d) :
    0 ≤ netLossRate Γ b k :=
  mul_nonneg (hRate k) (by linarith [branching_diag_le_one hNonneg hSum k])

/-- No population flows out of a level whose net loss vanishes, except back into itself. -/
theorem flow_eq_zero_of_trap {Γ : Fin d → ℝ} {b : Fin d → Fin d → ℝ} {p : Fin d → ℝ}
    (hNonneg : ∀ i j, 0 ≤ b i j) (hSum : ∀ i, ∑ j, b i j = 1) {k j : Fin d} (hjk : j ≠ k)
    (hTrap : netLossRate Γ b k * p k = 0) : Γ k * b k j * p k = 0 := by
  unfold netLossRate at hTrap
  have hCases : Γ k * p k = 0 ∨ 1 - b k k = 0 := by
    rcases mul_eq_zero.1 hTrap with h | h
    · rcases mul_eq_zero.1 h with h' | h'
      · left; simp [h']
      · right; exact h'
    · left; simp [h]
  rcases hCases with h | h
  · calc Γ k * b k j * p k = (Γ k * p k) * b k j := by ring
      _ = 0 := by rw [h, zero_mul]
  · rw [branching_eq_zero_of_diag_eq_one hNonneg hSum hjk (by linarith)]
    ring

/-- The inflow into level `j` reduces to its self-loop once all lower levels are traps. -/
theorem inflow_eq_diag {Γ : Fin d → ℝ} {b : Fin d → Fin d → ℝ} {p : Fin d → ℝ}
    (hNoDown : ∀ i j, j < i → b i j = 0) (j : Fin d)
    (hLower : ∀ k, k < j → Γ k * b k j * p k = 0) :
    ∑ k, Γ k * b k j * p k = Γ j * b j j * p j := by
  refine Finset.sum_eq_single j (fun k _ hkj => ?_) (fun h => absurd (Finset.mem_univ j) h)
  rcases lt_or_gt_of_ne hkj with hlt | hgt
  · exact hLower k hlt
  · rw [hNoDown k j hgt]; ring

/-! ### Without relaxation: pumping into the trap levels -/

/-- Stationary states of pure optical pumping are exactly the population vectors supported on
the trap levels (zero net loss rate `Γ i (1 − b i i)`). -/
theorem pump_stationary_iff (Γ : Fin d → ℝ) (b : Fin d → Fin d → ℝ)
    (hNonneg : ∀ i j, 0 ≤ b i j) (hSum : ∀ i, ∑ j, b i j = 1)
    (hNoDown : ∀ i j, j < i → b i j = 0) (p : Fin d → ℝ) :
    IsStationary (pumpGenerator Γ b) p ↔ ∀ i, netLossRate Γ b i * p i = 0 := by
  unfold IsStationary
  constructor
  · intro hStat i
    induction i using WellFoundedLT.induction with
    | _ i ih =>
      have hEq := congrFun hStat i
      rw [pumpGenerator_mulVec, Pi.zero_apply,
        inflow_eq_diag hNoDown i (fun k hk => flow_eq_zero_of_trap hNonneg hSum
          (ne_of_gt hk) (ih k hk))] at hEq
      unfold netLossRate
      linear_combination -hEq
  · intro hTrap
    funext j
    rw [pumpGenerator_mulVec, Pi.zero_apply,
      inflow_eq_diag hNoDown j (fun k hk => flow_eq_zero_of_trap hNonneg hSum (ne_of_gt hk)
        (hTrap k))]
    have := hTrap j
    unfold netLossRate at this
    linear_combination -this

/-- The stretched state `m = +J` is always a trap: it is either dark or a closed cycle. -/
theorem stretched_netLossRate_eq_zero {n : ℕ} (Γ : Fin (n + 1) → ℝ)
    (b : Fin (n + 1) → Fin (n + 1) → ℝ) (hSum : ∀ i, ∑ j, b i j = 1)
    (hNoDown : ∀ i j, j < i → b i j = 0) : netLossRate Γ b (Fin.last n) = 0 := by
  have hDiag : b (Fin.last n) (Fin.last n) = 1 := by
    rw [← hSum (Fin.last n), Finset.sum_eq_single (Fin.last n)]
    · intro j _ hj
      exact hNoDown _ _ (lt_of_le_of_ne (Fin.le_last j) hj)
    · intro h; exact absurd (Finset.mem_univ _) h
  simp [netLossRate, hDiag]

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
  rw [pump_stationary_iff Γ b hNonneg hSum hNoDown]
  have hLast := stretched_netLossRate_eq_zero Γ b hSum hNoDown
  constructor
  · rintro ⟨⟨_, hNorm⟩, hTrap⟩
    have hZero : ∀ i, i ≠ Fin.last n → p i = 0 := fun i hi =>
      (mul_eq_zero.1 (hTrap i)).resolve_left (hPumped i hi)
    have hTop : p (Fin.last n) = 1 := by
      rw [← hNorm, Finset.sum_eq_single (Fin.last n) (fun i _ hi => hZero i hi)
        (fun h => absurd (Finset.mem_univ _) h)]
    funext i
    by_cases hi : i = Fin.last n
    · subst hi; simp [hTop]
    · simp [hi, hZero i hi]
  · rintro rfl
    refine ⟨⟨fun i => ?_, by simp⟩, fun i => ?_⟩
    · by_cases hi : i = Fin.last n <;> simp [hi]
    · by_cases hi : i = Fin.last n
      · subst hi; simp [hLast]
      · simp [hi]

/-! ### With relaxation: a unique full-rank polarized state -/

/-- Stationarity with relaxation, for a normalized `p`, written level by level. -/
theorem pumpRelax_stationary_eq {n : ℕ} {Γ : Fin (n + 1) → ℝ}
    {b : Fin (n + 1) → Fin (n + 1) → ℝ} {γ : ℝ} {p : Fin (n + 1) → ℝ} (hNorm : ∑ i, p i = 1)
    (hStat : IsStationary (pumpRelaxGenerator Γ b γ) p) (j : Fin (n + 1)) :
    ∑ k, Γ k * b k j * p k - Γ j * p j + γ * (1 / (n + 1) - p j) = 0 := by
  have h := congrFun hStat j
  rw [pumpRelaxGenerator_mulVec, hNorm, Pi.zero_apply] at h
  simpa using h

/-- **Full rank.** With relaxation `γ > 0`, every stationary normalized population vector is
strictly positive on every sublevel. -/
theorem pumpRelax_stationary_pos {n : ℕ} (Γ : Fin (n + 1) → ℝ)
    (b : Fin (n + 1) → Fin (n + 1) → ℝ) (γ : ℝ) (hRate : ∀ i, 0 ≤ Γ i)
    (hNonneg : ∀ i j, 0 ≤ b i j) (hSum : ∀ i, ∑ j, b i j = 1)
    (hNoDown : ∀ i j, j < i → b i j = 0) (hRelax : 0 < γ) (p : Fin (n + 1) → ℝ)
    (hNorm : ∑ i, p i = 1) (hStat : IsStationary (pumpRelaxGenerator Γ b γ) p) :
    ∀ j, 0 < p j := by
  intro j
  induction j using WellFoundedLT.induction with
  | _ j ih =>
    have hEq := pumpRelax_stationary_eq hNorm hStat j
    have hSplit := Finset.add_sum_erase Finset.univ (fun k => Γ k * b k j * p k)
      (Finset.mem_univ j)
    have hRest : 0 ≤ ∑ k ∈ Finset.univ.erase j, Γ k * b k j * p k := by
      refine Finset.sum_nonneg (fun k hk => ?_)
      have hkj := (Finset.mem_erase.1 hk).1
      rcases lt_or_gt_of_ne hkj with hlt | hgt
      · exact mul_nonneg (mul_nonneg (hRate k) (hNonneg k j)) (ih k hlt).le
      · rw [hNoDown k j hgt]; simp
    have hLoss := netLossRate_nonneg hRate hNonneg hSum j
    unfold netLossRate at hLoss
    have hInv : (0 : ℝ) < 1 / (n + 1) := by positivity
    -- (Γ j (1 - b j j) + γ) p j = γ/(n+1) + (inflow from lower levels) > 0
    have hKey : (Γ j * (1 - b j j) + γ) * p j =
        γ * (1 / (n + 1)) + ∑ k ∈ Finset.univ.erase j, Γ k * b k j * p k := by
      linear_combination -hEq - hSplit
    have hPos : 0 < (Γ j * (1 - b j j) + γ) * p j := by
      rw [hKey]; nlinarith
    exact pos_of_mul_pos_right hPos (by linarith)

/-- With `γ > 0` the triangular system `(Q − γ) r = 0` has only the zero solution. -/
theorem pump_sub_relax_eq_zero {n : ℕ} {Γ : Fin (n + 1) → ℝ}
    {b : Fin (n + 1) → Fin (n + 1) → ℝ} {γ : ℝ} (hRate : ∀ i, 0 ≤ Γ i)
    (hNonneg : ∀ i j, 0 ≤ b i j) (hSum : ∀ i, ∑ j, b i j = 1)
    (hNoDown : ∀ i j, j < i → b i j = 0) (hRelax : 0 < γ) {r : Fin (n + 1) → ℝ}
    (hEq : ∀ j, ∑ k, Γ k * b k j * r k - Γ j * r j - γ * r j = 0) : r = 0 := by
  funext j
  induction j using WellFoundedLT.induction with
  | _ j ih =>
    have h := hEq j
    rw [inflow_eq_diag hNoDown j (fun k hk => by rw [ih k hk, Pi.zero_apply]; ring)] at h
    have hLoss := netLossRate_nonneg hRate hNonneg hSum j
    unfold netLossRate at hLoss
    have hMul : (Γ j * (1 - b j j) + γ) * r j = 0 := by linear_combination -h
    exact (mul_eq_zero.1 hMul).resolve_left (by linarith)

/-- Existence and uniqueness with relaxation: for `γ > 0` there is exactly one stationary
probability distribution. -/
theorem pumpRelax_existsUnique {n : ℕ} (Γ : Fin (n + 1) → ℝ)
    (b : Fin (n + 1) → Fin (n + 1) → ℝ) (γ : ℝ) (hRate : ∀ i, 0 ≤ Γ i)
    (hNonneg : ∀ i j, 0 ≤ b i j) (hSum : ∀ i, ∑ j, b i j = 1)
    (hNoDown : ∀ i j, j < i → b i j = 0) (hRelax : 0 < γ) :
    ∃! p : Fin (n + 1) → ℝ, IsDistribution p ∧ IsStationary (pumpRelaxGenerator Γ b γ) p := by
  set M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    pumpGenerator Γ b - γ • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) with hM
  have hMv : ∀ r j, M.mulVec r j = ∑ k, Γ k * b k j * r k - Γ j * r j - γ * r j := by
    intro r j
    simp [hM, Matrix.sub_mulVec, Matrix.smul_mulVec, pumpGenerator_mulVec]
  have hInj : Function.Injective M.mulVec := by
    intro x y hxy
    have h0 : x - y = 0 := pump_sub_relax_eq_zero hRate hNonneg hSum hNoDown hRelax
      (fun j => by
        have := congrFun (show M.mulVec (x - y) = 0 by
          rw [Matrix.mulVec_sub, hxy, sub_self]) j
        rw [hMv] at this; simpa using this)
    exact sub_eq_zero.1 h0
  have hUnit : IsUnit M := Matrix.mulVec_injective_iff_isUnit.1 hInj
  obtain ⟨p, hp⟩ := Matrix.mulVec_surjective_iff_isUnit.2 hUnit
    (fun _ => -(γ * (1 / (n + 1))))
  have hpEq : ∀ j, ∑ k, Γ k * b k j * p k - Γ j * p j - γ * p j = -(γ * (1 / (n + 1))) :=
    fun j => by rw [← hMv, hp]
  -- summing over `j`, the pumping terms cancel and `∑ p = 1`
  have hNorm : ∑ i, p i = 1 := by
    have hTot := Finset.sum_congr rfl (fun j (_ : j ∈ Finset.univ) => hpEq j)
    have hFlow : ∑ j, ∑ k, Γ k * b k j * p k = ∑ k, Γ k * p k := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      have : ∑ j, Γ k * b k j * p k = Γ k * p k * ∑ j, b k j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => by ring)
      rw [this, hSum, mul_one]
    simp only [Finset.sum_sub_distrib, hFlow, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hTot
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp at hTot
    have hγ : γ ≠ 0 := hRelax.ne'
    apply mul_left_cancel₀ hγ
    linarith
  have hStat : IsStationary (pumpRelaxGenerator Γ b γ) p := by
    funext j
    rw [pumpRelaxGenerator_mulVec, hNorm, Pi.zero_apply]
    have := hpEq j
    push_cast
    linear_combination this
  refine ⟨p, ⟨⟨fun i => (pumpRelax_stationary_pos Γ b γ hRate hNonneg hSum hNoDown hRelax p
    hNorm hStat i).le, hNorm⟩, hStat⟩, ?_⟩
  rintro q ⟨⟨_, hqNorm⟩, hqStat⟩
  have hDiff : q - p = 0 := pump_sub_relax_eq_zero hRate hNonneg hSum hNoDown hRelax
    (fun j => by
      have h1 := pumpRelax_stationary_eq hqNorm hqStat j
      have h2 := pumpRelax_stationary_eq hNorm hStat j
      simp only [Pi.sub_apply]
      have : ∑ k, Γ k * b k j * (q k - p k) =
          ∑ k, Γ k * b k j * q k - ∑ k, Γ k * b k j * p k := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl (fun k _ => by ring)
      rw [this]
      linear_combination h1 - h2)
  exact sub_eq_zero.1 hDiff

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
  have hPos := pumpRelax_stationary_pos Γ b γ hRate hNonneg hSum hNoDown hRelax p hNorm hStat
  -- drift of level `k`: `∑ j, (j − k) b k j ≥ 1 − b k k`
  have hDrift : ∀ k : Fin (n + 1),
      1 - b k k ≤ ∑ j : Fin (n + 1), ((j.val : ℝ) - (k.val : ℝ)) * b k j := by
    intro k
    have hOne : 1 - b k k = ∑ j, (if j = k then 0 else b k j) := by
      rw [← hSum k, ← Finset.add_sum_erase Finset.univ (b k) (Finset.mem_univ k),
        ← Finset.add_sum_erase Finset.univ (fun j => if j = k then 0 else b k j)
          (Finset.mem_univ k)]
      simp only [ite_true, zero_add, add_sub_cancel_left]
      exact Finset.sum_congr rfl (fun j hj => by simp [(Finset.mem_erase.1 hj).1])
    rw [hOne]
    refine Finset.sum_le_sum (fun j _ => ?_)
    by_cases hjk : j = k
    · subst hjk; simp
    · rcases lt_or_gt_of_ne hjk with hlt | hgt
      · simp [hjk, hNoDown k j hlt]
      · simp only [hjk, ite_false]
        have : ((k.val : ℝ)) + 1 ≤ (j.val : ℝ) := by
          exact_mod_cast (show k.val + 1 ≤ j.val from hgt)
        nlinarith [hNonneg k j]
  -- weighted sum of the stationarity equations with weights `j`
  have hWeighted : ∑ k, Γ k * p k * ∑ j : Fin (n + 1), ((j.val : ℝ) - (k.val : ℝ)) * b k j =
      γ * (meanIndex p - meanIndex (fun _ : Fin (n + 1) => 1 / ((n : ℝ) + 1))) := by
    have hTot := Finset.sum_congr rfl (fun j (_ : j ∈ Finset.univ) =>
      congrArg (fun x => (j.val : ℝ) * x) (pumpRelax_stationary_eq hNorm hStat j))
    simp only [mul_zero, Finset.sum_const_zero] at hTot
    have hFlow : ∑ j : Fin (n + 1), (j.val : ℝ) * ∑ k, Γ k * b k j * p k =
        ∑ k, Γ k * p k * ∑ j : Fin (n + 1), (j.val : ℝ) * b k j := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun j _ => by ring))
    have hSplit : ∀ k : Fin (n + 1), ∑ j : Fin (n + 1), ((j.val : ℝ) - (k.val : ℝ)) * b k j =
        ∑ j : Fin (n + 1), (j.val : ℝ) * b k j - (k.val : ℝ) := by
      intro k
      simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hSum, mul_one]
    simp only [hSplit, mul_sub, Finset.sum_sub_distrib]
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at hTot
    rw [hFlow] at hTot
    unfold meanIndex
    have hB : ∑ x : Fin (n + 1), (x.val : ℝ) * (γ * (1 / ((n : ℝ) + 1))) -
        ∑ x : Fin (n + 1), (x.val : ℝ) * (γ * p x) =
        γ * (∑ i : Fin (n + 1), (i.val : ℝ) * (1 / ((n : ℝ) + 1)) -
          ∑ i : Fin (n + 1), (i.val : ℝ) * p i) := by
      rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
      congr 1 <;> exact Finset.sum_congr rfl (fun k _ => by ring)
    have hA : ∑ x : Fin (n + 1), (x.val : ℝ) * (Γ x * p x) =
        ∑ x : Fin (n + 1), Γ x * p x * (x.val : ℝ) :=
      Finset.sum_congr rfl (fun k _ => by ring)
    rw [hB, hA] at hTot
    beta_reduce
    linarith
  obtain ⟨k₀, hk₀⟩ := hSomePumped
  have hTerm : ∀ k, netLossRate Γ b k * p k ≤
      Γ k * p k * ∑ j : Fin (n + 1), ((j.val : ℝ) - (k.val : ℝ)) * b k j := by
    intro k
    unfold netLossRate
    have := mul_le_mul_of_nonneg_left (hDrift k) (mul_nonneg (hRate k) (hPos k).le)
    linarith
  have hLossPos : 0 < netLossRate Γ b k₀ * p k₀ :=
    mul_pos (lt_of_le_of_ne (netLossRate_nonneg hRate hNonneg hSum k₀) (Ne.symm hk₀)) (hPos k₀)
  have hSumPos : 0 < ∑ k, Γ k * p k * ∑ j : Fin (n + 1), ((j.val : ℝ) - (k.val : ℝ)) * b k j := by
    calc (0 : ℝ) < ∑ k, netLossRate Γ b k * p k := by
          refine Finset.sum_pos' (fun k _ => mul_nonneg
            (netLossRate_nonneg hRate hNonneg hSum k) (hPos k).le) ⟨k₀, Finset.mem_univ _, hLossPos⟩
      _ ≤ _ := Finset.sum_le_sum (fun k _ => hTerm k)
  rw [hWeighted] at hSumPos
  have := (mul_pos_iff_of_pos_left hRelax).1 hSumPos
  linarith

/-! ### The D1 line `J = 1/2 → J' = 1/2` -/

/-- σ⁺ pumping rates on the D1 line: `m = −1/2` (index 0) is pumped at rate `Γp`, the
stretched state `m = +1/2` (index 1) is dark (no `m' = +3/2` excited sublevel). -/
noncomputable def d1PumpRate (Γp : ℝ) : Fin 2 → ℝ := ![Γp, 0]

/-- D1 branching ratios. From `m = −1/2` the atom is excited to `m' = +1/2`, which decays to
`m = −1/2` with `⟨½ −½; 1 1 | ½ ½⟩² = 2/3` and to `m = +1/2` with `⟨½ ½; 1 0 | ½ ½⟩² = 1/3`.
The row of the dark level `m = +1/2` is never used; it is set to stay put. -/
noncomputable def d1Branching : Fin 2 → Fin 2 → ℝ := ![![2 / 3, 1 / 3], ![0, 1]]

theorem d1Branching_nonneg : ∀ i j, 0 ≤ d1Branching i j := by
  intro i j; fin_cases i <;> fin_cases j <;> norm_num [d1Branching]

theorem d1Branching_sum : ∀ i, ∑ j, d1Branching i j = 1 := by
  intro i; fin_cases i <;> norm_num [d1Branching, Fin.sum_univ_two]

theorem d1Branching_noDownward : ∀ i j, j < i → d1Branching i j = 0 := by
  intro i j h; fin_cases i <;> fin_cases j <;> simp_all [d1Branching]

/-- **D1 optical pumping without relaxation.** For `Γp > 0` the unique stationary distribution is
full polarization in the dark state `m = +1/2`. -/
theorem d1_unique_stationary (Γp : ℝ) (hPump : 0 < Γp) (p : Fin 2 → ℝ) :
    (IsDistribution p ∧ IsStationary (pumpGenerator (d1PumpRate Γp) d1Branching) p) ↔
      p = ![0, 1] := by
  have h := pump_unique_stationary (n := 1) (d1PumpRate Γp) d1Branching d1Branching_nonneg
    d1Branching_sum d1Branching_noDownward (fun i hi => by
      fin_cases i
      · simp [netLossRate, d1PumpRate, d1Branching]; norm_num; exact hPump.ne'
      · exact absurd rfl hi) p
  rw [h]
  have : (Pi.single (Fin.last 1) 1 : Fin 2 → ℝ) = ![0, 1] := by
    funext i; fin_cases i <;> rfl
  rw [this]

/-- **D1 optical pumping with relaxation.** For `Γp ≥ 0` and `γ > 0` the stationary distribution
is `p₋ = 3γ/(2Γp + 6γ)`, `p₊ = (2Γp + 3γ)/(2Γp + 6γ)`. -/
theorem d1_relax_stationary_iff (Γp γ : ℝ) (hPump : 0 ≤ Γp) (hRelax : 0 < γ) (p : Fin 2 → ℝ) :
    (IsDistribution p ∧ IsStationary (pumpRelaxGenerator (d1PumpRate Γp) d1Branching γ) p) ↔
      p = ![3 * γ / (2 * Γp + 6 * γ), (2 * Γp + 3 * γ) / (2 * Γp + 6 * γ)] := by
  have hDen : 0 < 2 * Γp + 6 * γ := by linarith
  have hMv : ∀ q : Fin 2 → ℝ, IsStationary (pumpRelaxGenerator (d1PumpRate Γp) d1Branching γ) q ↔
      (Γp * (2 / 3) * q 0 - Γp * q 0 + γ * ((q 0 + q 1) / 2 - q 0) = 0 ∧
        Γp * (1 / 3) * q 0 + γ * ((q 0 + q 1) / 2 - q 1) = 0) := by
    intro q
    unfold IsStationary
    rw [funext_iff, Fin.forall_fin_two]
    simp [pumpRelaxGenerator_mulVec, Fin.sum_univ_two, d1PumpRate, d1Branching]
  rw [hMv]
  constructor
  · rintro ⟨⟨_, hNorm⟩, h0, h1⟩
    rw [Fin.sum_univ_two] at hNorm
    have hp1 : p 1 = (2 * Γp + 3 * γ) / (2 * Γp + 6 * γ) := by
      rw [eq_div_iff hDen.ne']
      have hp0 : p 0 = 1 - p 1 := by linarith
      rw [hp0] at h1
      nlinarith
    have hp0 : p 0 = 3 * γ / (2 * Γp + 6 * γ) := by
      rw [eq_div_iff hDen.ne']
      have : p 0 = 1 - p 1 := by linarith
      rw [this, hp1]; field_simp; ring
    funext i; fin_cases i
    · simpa using hp0
    · simpa using hp1
  · rintro rfl
    refine ⟨⟨fun i => ?_, ?_⟩, ?_, ?_⟩
    · fin_cases i <;> simp <;> positivity
    · rw [Fin.sum_univ_two]; simp; field_simp; ring
    · simp; field_simp; ring
    · simp; field_simp; ring

/-- **D1 polarization.** The stationary polarization with relaxation is
`p₊ − p₋ = Γp/(Γp + 3γ)`, and `p₊ > 1/2` as soon as `Γp > 0`. -/
theorem d1_relax_polarization (Γp γ : ℝ) (hPump : 0 < Γp) (hRelax : 0 < γ) :
    (2 * Γp + 3 * γ) / (2 * Γp + 6 * γ) - 3 * γ / (2 * Γp + 6 * γ) = Γp / (Γp + 3 * γ) ∧
      1 / 2 < (2 * Γp + 3 * γ) / (2 * Γp + 6 * γ) := by
  have hDen : 0 < 2 * Γp + 6 * γ := by linarith
  have hDen' : 0 < Γp + 3 * γ := by linarith
  constructor
  · field_simp; ring
  · rw [div_lt_div_iff₀ (by norm_num) hDen]; linarith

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
  rw [PhyslibAlpha.Sl2.hwNormSq_eq (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ, PhyslibAlpha.Sl2.cgCoeff, PhyslibAlpha.Sl2.normSq,
    Nat.descFactorial, Nat.choose]

/-- `⟨½ ½; 1 0 | ½ ½⟩² = 1/3`: the decay `m' = +1/2 → m = +1/2` (π photon, `q = 0`). -/
theorem d1_cg_sq_dark : PhyslibAlpha.Sl2.cgCoefficient 1 2 1 0 0 1 ^ 2 = 1 / 3 := by
  have h := PhyslibAlpha.Sl2.cgCoefficient_top (m := 1) (n := 2) (k := 1) (a := 0)
    (by norm_num) (by norm_num) (Nat.zero_le 1)
  rw [Nat.sub_zero] at h
  rw [h, d1_hwNormSq, div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  norm_num [PhyslibAlpha.Sl2.cgCoeff, PhyslibAlpha.Sl2.normSq, Nat.descFactorial]

/-- `⟨½ −½; 1 1 | ½ ½⟩² = 2/3`: the decay `m' = +1/2 → m = −1/2` (σ⁺ photon, `q = +1`). -/
theorem d1_cg_sq_bright : PhyslibAlpha.Sl2.cgCoefficient 1 2 1 0 1 0 ^ 2 = 2 / 3 := by
  have h := PhyslibAlpha.Sl2.cgCoefficient_top (m := 1) (n := 2) (k := 1) (a := 1)
    (by norm_num) (by norm_num) le_rfl
  rw [Nat.sub_self] at h
  rw [h, d1_hwNormSq, div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  norm_num [PhyslibAlpha.Sl2.cgCoeff, PhyslibAlpha.Sl2.normSq, Nat.descFactorial]

/-- Weight rule: `⟨½ m; 1 q | ½ ½⟩ = 0` unless `m + q = 1/2`, so `m' = +1/2` decays only to
`m = ±1/2`. -/
theorem d1_cg_eq_zero {a b : ℕ} (h : a + b ≠ 1) :
    PhyslibAlpha.Sl2.cgCoefficient 1 2 1 0 a b = 0 :=
  PhyslibAlpha.Sl2.cgCoefficient_eq_zero_of_ne (by norm_num) (by norm_num) (by norm_num)
    (by simpa using h)

/-- **D1 branching ratios from Clebsch–Gordan coefficients.** The row of `d1Branching` used by
the pumped level is the squared Clebsch–Gordan coefficient `⟨½ m; 1 q | ½ ½⟩²` of physlib, with
ground index `j` (`m = j − 1/2`), `a = 1 − j` and photon index `b = j` (`q = 1 − b`). -/
theorem d1Branching_eq_cg_sq (j : Fin 2) :
    d1Branching 0 j = PhyslibAlpha.Sl2.cgCoefficient 1 2 1 0 (1 - j.val) j.val ^ 2 := by
  fin_cases j
  · simp [d1Branching, d1_cg_sq_bright]
  · simp [d1Branching, d1_cg_sq_dark]

/-! ### Time evolution `p(t) = exp(t L) p₀` and convergence to the steady state -/

section Dynamics

open scoped Matrix.Norms.Operator

variable {d : ℕ}

/-- Power series of `exp(t A) v`. -/
theorem exp_smul_mulVec_hasSum (A : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) (v : Fin d → ℝ) :
    HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹ * t ^ n) • (A ^ n).mulVec v)
      ((NormedSpace.exp (t • A)).mulVec v) := by
  have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • A)
  let g : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] (Fin d → ℝ) :=
    { toFun := fun M => M.mulVec v
      map_add' := fun M N => Matrix.add_mulVec M N v
      map_smul' := fun c M => Matrix.smul_mulVec c M v }
  have h2 := h.map g (LinearMap.continuous_of_finiteDimensional g)
  convert h2 using 1
  · funext n
    simp only [Function.comp_apply, g, LinearMap.coe_mk, AddHom.coe_mk, smul_pow,
      Matrix.smul_mulVec, smul_smul]
  · rfl

/-- If all powers of `A` and `B` agree on `v`, so do `exp(t A)` and `exp(t B)`. -/
theorem exp_smul_mulVec_congr {A B : Matrix (Fin d) (Fin d) ℝ} {v : Fin d → ℝ}
    (h : ∀ n : ℕ, (A ^ n).mulVec v = (B ^ n).mulVec v) (t : ℝ) :
    (NormedSpace.exp (t • A)).mulVec v = (NormedSpace.exp (t • B)).mulVec v := by
  have hA := exp_smul_mulVec_hasSum A t v
  simp_rw [h] at hA
  exact hA.unique (exp_smul_mulVec_hasSum B t v)

/-- `exp(t A) v = e^{tμ} v` for an eigenvector `A v = μ v`. -/
theorem exp_smul_mulVec_of_eigen {A : Matrix (Fin d) (Fin d) ℝ} {v : Fin d → ℝ} {μ : ℝ}
    (h : A.mulVec v = μ • v) (t : ℝ) :
    (NormedSpace.exp (t • A)).mulVec v = Real.exp (t * μ) • v := by
  have hpow : ∀ n : ℕ, (A ^ n).mulVec v = μ ^ n • v := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, h, smul_smul, pow_succ]
  have hA := exp_smul_mulVec_hasSum A t v
  simp_rw [hpow, smul_smul] at hA
  have hR : HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ * t ^ n * μ ^ n) (Real.exp (t * μ)) := by
    have := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t * μ)
    rw [← Real.exp_eq_exp_ℝ] at this
    convert this using 1
    funext n
    rw [smul_eq_mul, mul_pow, mul_assoc]
  exact hA.unique (hR.smul_const v)

/-- `exp(s · 1) = e^s · 1`. -/
theorem exp_smul_one (s : ℝ) :
    NormedSpace.exp (s • (1 : Matrix (Fin d) (Fin d) ℝ)) = Real.exp s • 1 := by
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun v => ?_
  change (NormedSpace.exp (s • (1 : Matrix (Fin d) (Fin d) ℝ))).mulVec v =
    (Real.exp s • (1 : Matrix (Fin d) (Fin d) ℝ)).mulVec v
  rw [Matrix.smul_mulVec, Matrix.one_mulVec]
  have h := exp_smul_mulVec_of_eigen (A := 1) (v := v) (μ := 1)
    (by rw [Matrix.one_mulVec, one_smul]) s
  rwa [mul_one] at h

/-- If the columns of `Q` sum to zero, the columns of `exp(t Q)` sum to one. -/
theorem exp_smul_colSum {Q : Matrix (Fin d) (Fin d) ℝ} (hCol : ∀ k, ∑ j, Q j k = 0) (t : ℝ)
    (k : Fin d) : ∑ j, NormedSpace.exp (t • Q) j k = 1 := by
  have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • Q)
  let g : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M => ∑ j, M j k
      map_add' := fun M N => by simp [Finset.sum_add_distrib]
      map_smul' := fun c M => by simp [Finset.mul_sum] }
  have h2 := h.map g (LinearMap.continuous_of_finiteDimensional g)
  have hterm : ∀ n : ℕ, g (((n.factorial : ℝ)⁻¹) • (t • Q) ^ n) = if n = 0 then 1 else 0 := by
    intro n
    cases n with
    | zero => simp [g, Matrix.one_apply]
    | succ n =>
      simp only [g, LinearMap.coe_mk, AddHom.coe_mk, Matrix.smul_apply, smul_eq_mul,
        ← Finset.mul_sum, pow_succ', Matrix.mul_apply]
      rw [Finset.sum_comm]
      simp [← Finset.sum_mul, ← Finset.mul_sum, hCol]
  have h3 : HasSum (fun n : ℕ => if n = 0 then (1 : ℝ) else 0) 1 := hasSum_ite_eq 0 1
  simp only [Function.comp_def, hterm] at h2
  exact h2.unique h3

/-- If the off-diagonal entries of `Q` are nonnegative, `exp(t Q)` is entrywise nonnegative for
`t ≥ 0`. -/
theorem exp_smul_nonneg {Q : Matrix (Fin d) (Fin d) ℝ} (hOff : ∀ j k, j ≠ k → 0 ≤ Q j k)
    {t : ℝ} (ht : 0 ≤ t) (j k : Fin d) : 0 ≤ NormedSpace.exp (t • Q) j k := by
  set c : ℝ := ∑ i, |Q i i| with hc
  set N : Matrix (Fin d) (Fin d) ℝ := Q + c • 1 with hNdef
  have hN : ∀ i l, 0 ≤ N i l := by
    intro i l
    by_cases hil : i = l
    · subst hil
      have hle : |Q i i| ≤ c :=
        Finset.single_le_sum (f := fun x => |Q x x|) (fun x _ => abs_nonneg _) (Finset.mem_univ i)
      simp only [hNdef, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
        mul_one]
      linarith [neg_abs_le (Q i i)]
    · simp only [hNdef, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hil,
        smul_eq_mul, mul_zero, add_zero]
      exact hOff i l hil
  have hpow : ∀ n : ℕ, ∀ i l, 0 ≤ ((t • N) ^ n) i l := by
    intro n
    induction n with
    | zero =>
      intro i l
      rw [pow_zero, Matrix.one_apply]
      split_ifs <;> norm_num
    | succ n ih =>
      intro i l
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun x _ =>
        mul_nonneg (ih i x) (by rw [Matrix.smul_apply, smul_eq_mul]; exact mul_nonneg ht (hN x l))
  have hexpN : 0 ≤ NormedSpace.exp (t • N) j k := by
    have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • N)
    let g : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] ℝ :=
      { toFun := fun M => M j k
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have h2 := h.map g (LinearMap.continuous_of_finiteDimensional g)
    refine h2.nonneg fun n => ?_
    simp only [Function.comp_apply, g, LinearMap.coe_mk]
    exact mul_nonneg (by positivity) (hpow n j k)
  have hsplit : t • Q = t • N + (-(t * c)) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    rw [hNdef, smul_add, smul_smul, neg_smul, mul_comm]
    abel
  rw [hsplit, Matrix.exp_add_of_commute _ _ ((Commute.one_right _).smul_right _), exp_smul_one,
    Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul]
  exact mul_nonneg (Real.exp_pos _).le hexpN

/-- A column-stochastic matrix does not increase the `ℓ¹` norm. -/
theorem l1_mulVec_le {P : Matrix (Fin d) (Fin d) ℝ} (hP : ∀ j k, 0 ≤ P j k)
    (hCol : ∀ k, ∑ j, P j k = 1) (v : Fin d → ℝ) :
    ∑ j, |P.mulVec v j| ≤ ∑ k, |v k| := by
  calc ∑ j, |P.mulVec v j| ≤ ∑ j, ∑ k, P j k * |v k| := by
        refine Finset.sum_le_sum fun j _ => ?_
        simp only [Matrix.mulVec, dotProduct]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [abs_mul, abs_of_nonneg (hP j k)]
    _ = ∑ k, (∑ j, P j k) * |v k| := by
        rw [Finset.sum_comm]
        simp [Finset.sum_mul]
    _ = ∑ k, |v k| := by simp [hCol]

/-- A matrix with zero column sums maps every vector to a vector of total sum zero. -/
theorem sum_mulVec_of_colSum {Q : Matrix (Fin d) (Fin d) ℝ} (hCol : ∀ k, ∑ j, Q j k = 0)
    (v : Fin d → ℝ) : ∑ j, Q.mulVec v j = 0 := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm]
  simp [← Finset.sum_mul, hCol]

/-- On vectors of total sum zero, uniform relaxation acts as `−1`, so the powers of `Q + γ R`
agree with those of `Q − γ`. -/
theorem relax_pow_mulVec_of_sum_zero {Q : Matrix (Fin d) (Fin d) ℝ}
    (hCol : ∀ k, ∑ j, Q j k = 0) (γ : ℝ) {v : Fin d → ℝ} (hv : ∑ i, v i = 0) (n : ℕ) :
    ((Q + γ • relaxGenerator d) ^ n).mulVec v = ((Q - γ • 1) ^ n).mulVec v ∧
      ∑ i, ((Q - γ • 1) ^ n).mulVec v i = 0 := by
  induction n with
  | zero => simpa using hv
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih
    set w := ((Q - γ • 1) ^ n).mulVec v
    have hR : (relaxGenerator d).mulVec w = -w := by
      funext j
      rw [relaxGenerator_mulVec, ih2]
      simp
    refine ⟨?_, ?_⟩
    · rw [pow_succ', pow_succ', ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ih1]
      change (Q + γ • relaxGenerator d).mulVec w = (Q - γ • 1).mulVec w
      rw [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, hR,
        Matrix.one_mulVec, smul_neg, sub_eq_add_neg]
    · rw [pow_succ', ← Matrix.mulVec_mulVec]
      change ∑ i, ((Q - γ • 1).mulVec w) i = 0
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
        ← Finset.mul_sum, sum_mulVec_of_colSum hCol, ih2]
      simp

/-- `exp(t (Q − γ)) v = e^{−γt} exp(t Q) v`. -/
theorem exp_smul_sub_mulVec (Q : Matrix (Fin d) (Fin d) ℝ) (γ t : ℝ) (v : Fin d → ℝ) :
    (NormedSpace.exp (t • (Q - γ • 1))).mulVec v =
      Real.exp (-(γ * t)) • (NormedSpace.exp (t • Q)).mulVec v := by
  have hsplit : t • (Q - γ • 1) = t • Q + (-(γ * t)) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    rw [smul_sub, smul_smul, sub_eq_add_neg, neg_smul, mul_comm]
  rw [hsplit, Matrix.exp_add_of_commute _ _ ((Commute.one_right _).smul_right _), exp_smul_one,
    Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mulVec]

/-- **Exponential contraction.** For a Markov generator `Q` (nonnegative off-diagonal entries,
zero column sums) with uniform relaxation at rate `γ`, the solution started at `p₀` approaches a
stationary vector `p∞` of the same total population at least as fast as `e^{−γt}` in `ℓ¹`. -/
theorem rateEvolution_l1_contraction (Q : Matrix (Fin d) (Fin d) ℝ)
    (hOff : ∀ j k, j ≠ k → 0 ≤ Q j k) (hCol : ∀ k, ∑ j, Q j k = 0) (γ : ℝ)
    (p₀ pInf : Fin d → ℝ) (hStat : IsStationary (Q + γ • relaxGenerator d) pInf)
    (hMass : ∑ i, p₀ i = ∑ i, pInf i) {t : ℝ} (ht : 0 ≤ t) :
    ∑ j, |rateEvolution (Q + γ • relaxGenerator d) t p₀ j - pInf j| ≤
      Real.exp (-(γ * t)) * ∑ j, |p₀ j - pInf j| := by
  set L := Q + γ • relaxGenerator d with hL
  have he : ∑ i, (p₀ - pInf) i = 0 := by
    simp [Finset.sum_sub_distrib, hMass]
  have hfix : (NormedSpace.exp (t • L)).mulVec pInf = pInf := by
    rw [exp_smul_mulVec_of_eigen (μ := 0) (by rw [zero_smul]; exact hStat)]
    simp
  have hsplit : rateEvolution L t p₀ - pInf =
      Real.exp (-(γ * t)) • (NormedSpace.exp (t • Q)).mulVec (p₀ - pInf) := by
    rw [rateEvolution, ← exp_smul_sub_mulVec, ← exp_smul_mulVec_congr
      (fun n => (relax_pow_mulVec_of_sum_zero hCol γ he n).1), Matrix.mulVec_sub, hfix]
  have hP := l1_mulVec_le (exp_smul_nonneg hOff ht) (exp_smul_colSum hCol t) (p₀ - pInf)
  calc ∑ j, |rateEvolution L t p₀ j - pInf j|
      = ∑ j, |(rateEvolution L t p₀ - pInf) j| := rfl
    _ = Real.exp (-(γ * t)) * ∑ j, |(NormedSpace.exp (t • Q)).mulVec (p₀ - pInf) j| := by
        rw [hsplit, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    _ ≤ Real.exp (-(γ * t)) * ∑ j, |(p₀ - pInf) j| :=
        mul_le_mul_of_nonneg_left hP (Real.exp_pos _).le
    _ = Real.exp (-(γ * t)) * ∑ j, |p₀ j - pInf j| := rfl

/-- `t ↦ exp(t L) p₀` solves `dp/dt = L p`. -/
theorem rateEvolution_hasDerivAt (L : Matrix (Fin d) (Fin d) ℝ) (p₀ : Fin d → ℝ) (t : ℝ) :
    HasDerivAt (fun s => rateEvolution L s p₀) (L.mulVec (rateEvolution L t p₀)) t := by
  have h := hasDerivAt_exp_smul_const' (𝕂 := ℝ) L t
  let g : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] (Fin d → ℝ) :=
    { toFun := fun M => M.mulVec p₀
      map_add' := fun M N => Matrix.add_mulVec M N p₀
      map_smul' := fun c M => Matrix.smul_mulVec c M p₀ }
  have h2 := (LinearMap.toContinuousLinearMap g).hasFDerivAt.comp_hasDerivAt t h
  have h3 : HasDerivAt (fun s => rateEvolution L s p₀)
      ((L * NormedSpace.exp (t • L)).mulVec p₀) t := h2
  rwa [← Matrix.mulVec_mulVec] at h3

/-- `exp(0 · L) p₀ = p₀`. -/
theorem rateEvolution_zero (L : Matrix (Fin d) (Fin d) ℝ) (p₀ : Fin d → ℝ) :
    rateEvolution L 0 p₀ = p₀ := by
  simp [rateEvolution]

/-- Every solution of `dp/dt = L p` on `t ≥ 0` is `exp(t L) p(0)`. -/
theorem rateEvolution_unique (L : Matrix (Fin d) (Fin d) ℝ) (p : ℝ → Fin d → ℝ)
    (hp : ∀ t, 0 ≤ t → HasDerivAt p (L.mulVec (p t)) t) {t : ℝ} (ht : 0 ≤ t) :
    p t = rateEvolution L t (p 0) := by
  let F : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) := LinearMap.toContinuousLinearMap (Matrix.mulVecLin L)
  have hLip : ∀ s ∈ Set.Ico (0 : ℝ) t,
      LipschitzOnWith ‖F‖₊ (fun x : Fin d → ℝ => L.mulVec x) Set.univ := fun _ _ =>
    (F.lipschitzWith).lipschitzOnWith
  have key := ODE_solution_unique_of_mem_Icc_right (v := fun _ x => L.mulVec x)
    (s := fun _ => Set.univ) (K := ‖F‖₊) (f := p) (g := fun s => rateEvolution L s (p 0))
    (a := 0) (b := t) hLip
    (fun s hs => (hp s hs.1).continuousAt.continuousWithinAt)
    (fun s hs => (hp s hs.1).hasDerivWithinAt) (fun _ _ => Set.mem_univ _)
    (fun s _ => (rateEvolution_hasDerivAt L (p 0) s).continuousAt.continuousWithinAt)
    (fun s _ => (rateEvolution_hasDerivAt L (p 0) s).hasDerivWithinAt)
    (fun _ _ => Set.mem_univ _) (rateEvolution_zero L (p 0)).symm
  exact key ⟨ht, le_rfl⟩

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
  rw [rateEvolution_unique _ p hp ht]
  exact rateEvolution_l1_contraction (pumpGenerator Γ b)
    (fun _ _ hjk => pumpGenerator_offDiag_nonneg Γ b hRate hNonneg hjk)
    (pumpGenerator_colSum Γ b hSum) γ (p 0) pInf hStat hMass ht

/-- **Convergence `p(t) → p∞`.** With relaxation `γ > 0`, every solution of the optical-pumping
rate equation converges to the stationary vector of the same total population. -/
theorem pumpRelax_tendsto {d : ℕ} (Γ : Fin d → ℝ) (b : Fin d → Fin d → ℝ) (γ : ℝ)
    (hRate : ∀ i, 0 ≤ Γ i) (hNonneg : ∀ i j, 0 ≤ b i j) (hSum : ∀ i, ∑ j, b i j = 1)
    (hRelax : 0 < γ) (p : ℝ → Fin d → ℝ)
    (hp : ∀ t, 0 ≤ t → HasDerivAt p ((pumpRelaxGenerator Γ b γ).mulVec (p t)) t)
    (pInf : Fin d → ℝ) (hStat : IsStationary (pumpRelaxGenerator Γ b γ) pInf)
    (hMass : ∑ i, p 0 i = ∑ i, pInf i) :
    Tendsto p atTop (𝓝 pInf) := by
  set C := ∑ j, |p 0 j - pInf j|
  have hexp : Tendsto (fun t : ℝ => Real.exp (-(γ * t)) * C) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => -(γ * t)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hRelax)
    simpa using (Real.tendsto_exp_atBot.comp h1).mul_const C
  refine tendsto_pi_nhds.2 fun j => ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hexp
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [Real.norm_eq_abs]
  exact (Finset.single_le_sum (f := fun i => |p t i - pInf i|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ j)).trans
    (pumpRelax_l1_contraction Γ b γ hRate hNonneg hSum p hp pInf hStat hMass ht)

/-- **D1 time evolution.** On the D1 line every solution relaxes to the stationary vector as a
single exponential with rate `Γp/3 + γ`: `p(t) = p∞ + e^{−(Γp/3 + γ)t} (p₀ − p∞)`. -/
theorem d1_evolution (Γp γ : ℝ) (p₀ pInf : Fin 2 → ℝ)
    (hStat : IsStationary (pumpRelaxGenerator (d1PumpRate Γp) d1Branching γ) pInf)
    (hMass : ∑ i, p₀ i = ∑ i, pInf i) (t : ℝ) :
    rateEvolution (pumpRelaxGenerator (d1PumpRate Γp) d1Branching γ) t p₀ =
      pInf + Real.exp (-((Γp / 3 + γ) * t)) • (p₀ - pInf) := by
  set L := pumpRelaxGenerator (d1PumpRate Γp) d1Branching γ
  have hMass' : p₀ 0 + p₀ 1 = pInf 0 + pInf 1 := by
    rwa [Fin.sum_univ_two, Fin.sum_univ_two] at hMass
  have hEig : L.mulVec (p₀ - pInf) = (-(Γp / 3 + γ)) • (p₀ - pInf) := by
    funext j
    rw [pumpRelaxGenerator_mulVec]
    fin_cases j
    · simp [Fin.sum_univ_two, d1PumpRate, d1Branching]
      linear_combination (γ / 2) * hMass'
    · simp [Fin.sum_univ_two, d1PumpRate, d1Branching]
      linear_combination (γ / 2 + Γp / 3) * hMass'
  have hfix : (NormedSpace.exp (t • L)).mulVec pInf = pInf := by
    rw [exp_smul_mulVec_of_eigen (μ := 0) (by rw [zero_smul]; exact hStat)]
    simp
  have hdecomp : p₀ = pInf + (p₀ - pInf) := by abel
  have hμ : t * -(Γp / 3 + γ) = -((Γp / 3 + γ) * t) := by ring
  rw [rateEvolution, hdecomp, Matrix.mulVec_add, hfix, exp_smul_mulVec_of_eigen hEig, hμ,
    add_sub_cancel_left]

end Coelestis.AMOPhysics
