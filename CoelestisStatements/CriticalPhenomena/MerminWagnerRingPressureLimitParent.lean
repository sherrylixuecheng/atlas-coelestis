import CoelestisStatements.CriticalPhenomena.MerminWagnerPressureParent
import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Subadditive
import Mathlib.Order.Interval.Finset.Nat

/-!
# CP-11 · Thermodynamic pressure of finite-range quantum rings

Retargeting finitely many bonds changes the log Gibbs partition by a
controlled boundary cost. Two independent fragments factorize even
when the operators inside either fragment fail to commute. Together
these facts give an almost-subadditive pressure sequence.
-/

set_option autoImplicit false
open Filter Matrix Set
open scoped BigOperators ComplexConjugate Kronecker Topology

namespace Coelestis.CriticalPhenomena

/-- A disjoint pair of finite site sets, with shifts acting separately on
each part, embedded in a common site type. -/
def mwSplitRingShift {V W S D : Type*} (e : V ⊕ W ≃ S)
    (s : V → D → V) (t : W → D → W) (x : S) (j : D) : S :=
  e (Sum.map (fun v => s v j) (fun w => t w j) (e.symm x))

/-- The total log partition of a positive-length periodic ring, extended
by zero at length zero for the subadditivity argument. -/
noncomputable def mwPeriodicRingLogPartition {D : Type*} [Fintype D]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ) (β b : ℝ) (n : ℕ) : ℝ :=
  if hn : n = 0 then 0 else
    letI : NeZero n := ⟨hn⟩
    Real.log (mwQuantumPartition
      (mw_finite_range_hermitian q (fun (x : ZMod n) j => x + (r j : ZMod n)) J (fun _ => 1) b) β)

/-- Changing the target of selected finite-range bonds changes the
unnormalized log partition by at most the exchange-weighted number of
changed bonds times the uniform spin Casimir bound. -/
theorem mw_retargeted_log_partition_bound {V D : Type*}
    [Fintype V] [DecidableEq V] [Nonempty V] [Fintype D]
    (q : ℕ) (s t : V → D → V) (J : D → ℝ) (σ : V → ℝ) (β b : ℝ) :
    let hS := mw_finite_range_hermitian q s J σ b
    let hT := mw_finite_range_hermitian q t J σ b
    |Real.log (mwQuantumPartition hS β) - Real.log (mwQuantumPartition hT β)| ≤
      (2 * |β| * mwHigherSpinCasimir q) *
        ∑ j, |J j| * ((Finset.univ.filter (fun i : V => s i j ≠ t i j)).card : ℝ) := by
  sorry

/-- Exact Gibbs partition factorization for two independent Hermitian
fragments. -/
theorem mw_quantum_partition_kronecker_sum {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hS : (A ⊗ₖ (1 : Matrix κ κ ℂ) + (1 : Matrix ι ι ℂ) ⊗ₖ B).IsHermitian) (β : ℝ) :
    mwQuantumPartition hS β = mwQuantumPartition hA β * mwQuantumPartition hB β := by
  sorry

/-- Uniform bounded additivity defect gives an intensive real limit. -/
theorem mw_almost_additive_ring_pressure (g : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hZero : g 0 = 0)
    (h : ∀ m n, 0 < m → 0 < n → |g (m + n) - (g m + g n)| ≤ C) :
    ∃ p : ℝ, Tendsto (fun n => g n / (n : ℝ)) atTop (𝓝 p) := by
  sorry

/-- The concrete signed-field Hamiltonian of two independent site
sets with fixed uniform source has a factorized Gibbs partition. -/
theorem mw_split_ring_partition {V W S : Type} {D : Type*}
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    [Fintype S] [DecidableEq S] [Fintype D]
    (e : V ⊕ W ≃ S) (q : ℕ) (s : V → D → V) (t : W → D → W) (J : D → ℝ) (β b : ℝ) :
    mwQuantumPartition (mw_finite_range_hermitian q (mwSplitRingShift e s t) J (fun _ => 1) b) β =
      mwQuantumPartition (mw_finite_range_hermitian q s J (fun _ => 1) b) β *
      mwQuantumPartition (mw_finite_range_hermitian q t J (fun _ => 1) b) β := by
  sorry


/-- Periodic rings with fixed uniform source have bounded additivity
defect. Only the bonds passing a cut can change their target. -/
theorem mw_periodic_ring_log_partition_defect {D : Type*} [Fintype D]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ) (β b : ℝ) (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    let g := mwPeriodicRingLogPartition q J r β b
    |g (m + n) - (g m + g n)| ≤
      (2 * |β| * mwHigherSpinCasimir q) * ∑ a, |J a| * (2 * (r a).natAbs : ℕ) := by
  sorry

/-- The thermodynamic pressure of the arbitrary-spin, finite-range
periodic Heisenberg ring exists at each fixed uniform field. -/
theorem mw_periodic_ring_pressure_exists {D : Type*} [Fintype D]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ) (β b : ℝ) :
    ∃ p : ℝ, Tendsto (fun n : ℕ => mwFiniteRangePressure q
      (fun (x : ZMod (n + 1)) a => x + (r a : ZMod (n + 1))) J (fun _ => 1) β b)
      atTop (𝓝 p) := by
  sorry

/-- At positive inverse temperature the actual thermodynamic pressure of
the uniformly sourced finite-range ring has zero derivative at zero. -/
theorem mw_periodic_ring_pressure_zero_field {D : Type*} [Fintype D]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ) (β : ℝ) (hβ : 0 < β) :
    ∃ P : ℝ → ℝ,
      (∀ b, Tendsto (fun n : ℕ => mwFiniteRangePressure q
        (fun (x : ZMod (n + 1)) a => x + (r a : ZMod (n + 1))) J (fun _ => 1) β b)
        atTop (𝓝 (P b))) ∧ HasDerivAt P 0 0 := by
  sorry


end Coelestis.CriticalPhenomena
