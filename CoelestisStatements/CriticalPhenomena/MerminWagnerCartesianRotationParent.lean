import CoelestisStatements.CriticalPhenomena.MerminWagnerOpenBoundaryResponseParent
import LeanCondensedMatter.Math.Analysis.Calculus.ExponentialConjugation
import Mathlib.Analysis.CStarAlgebra.Exponential

/-!
# CP-11 · Global quarter-turns and Cartesian pressure

The actual tensor-product spin matrices transform under the exponentials
of total spin. Quarter-turns send the longitudinal spin to either transverse
component, leave isotropic exchange invariant, and identify the finite
Gibbs pressure for each Cartesian direction.
-/

set_option autoImplicit false
open Filter Set Matrix CertifiedGaps Coelestis.CondensedMatter NormedSpace
open scoped BigOperators Topology Matrix.Norms.L2Operator

namespace Coelestis.CriticalPhenomena

/-- The three Cartesian components, in the order X, Y, Z. -/
noncomputable def mwCartesianSite {V : Type*} [Fintype V] [DecidableEq V]
    (q : ℕ) (a : Fin 3) (x : V) : Matrix (V → Fin (q + 1)) (V → Fin (q + 1)) ℂ :=
  ![mwHigherSpinSite x (mwHigherSpinX q), mwHigherSpinSite x (mwHigherSpinY q),
    mwHigherSpinSite x (mwHigherSpinZ q)] a

/-- The signed total spin along a Cartesian direction. -/
noncomputable def mwCartesianObservable {V : Type*} [Fintype V] [DecidableEq V]
    (q : ℕ) (σ : V → ℝ) (a : Fin 3) : Matrix (V → Fin (q + 1)) (V → Fin (q + 1)) ℂ :=
  ∑ x, (σ x : ℂ) • mwCartesianSite q a x

/-- The two global quarter-turns, about Y and X respectively, are
exponentials of total spin and send Z to X and Y at every site. -/
theorem mw_global_spin_quarter_turns {V : Type*} [Fintype V] [DecidableEq V] (q : ℕ) :
    let X (x : V) := mwCartesianSite q 0 x
    let Y (x : V) := mwCartesianSite q 1 x
    let Z (x : V) := mwCartesianSite q 2 x
    let M := Matrix (V → Fin (q + 1)) (V → Fin (q + 1)) ℂ
    ∃ u v : unitary M,
      (u : M) = exp ((Real.pi / 2 : ℝ) • ((-Complex.I) • mwCartesianObservable q (fun _ : V => 1) 1)) ∧
      (v : M) = exp ((Real.pi / 2 : ℝ) • (Complex.I • mwCartesianObservable q (fun _ : V => 1) 0)) ∧
      (∀ x, Unitary.conjStarAlgAut ℂ M u (X x) = -Z x ∧
        Unitary.conjStarAlgAut ℂ M u (Y x) = Y x ∧ Unitary.conjStarAlgAut ℂ M u (Z x) = X x) ∧
      (∀ x, Unitary.conjStarAlgAut ℂ M v (X x) = X x ∧
        Unitary.conjStarAlgAut ℂ M v (Y x) = -Z x ∧ Unitary.conjStarAlgAut ℂ M v (Z x) = Y x) := by
  sorry

/-- Isotropic exchange and a Cartesian source obtained from the longitudinal
source are related to the original Hamiltonian by unitary conjugation. -/
theorem mw_cartesian_hamiltonian_conjugate {V D : Type*} [Fintype V] [DecidableEq V] [Fintype D]
    (q : ℕ) (s : V → D → V) (J : D → ℝ) (σ : V → ℝ) (a : Fin 3) :
    let M := Matrix (V → Fin (q + 1)) (V → Fin (q + 1)) ℂ
    ∃ u : unitary M, ∀ b : ℝ,
      Unitary.conjStarAlgAut ℂ M u (mwFiniteRangeHamiltonian q s J σ b) =
        mwFiniteRangeHamiltonian q s J σ 0 - (b : ℂ) • mwCartesianObservable q σ a := by
  sorry

/-- Finite Hermitian Gibbs partitions are invariant under unitary conjugation. -/
theorem mw_unitary_gibbs_partition {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (u : unitary (Matrix ι ι ℂ)) (hA : A.IsHermitian)
    (hU : (Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) u A).IsHermitian) (β : ℝ) :
    mwQuantumPartition hU β = mwQuantumPartition hA β := by
  sorry

/-- The actual finite pressure for any Cartesian source equals the original
longitudinal pressure. -/
theorem mw_cartesian_pressure_eq {V D : Type*} [Fintype V] [DecidableEq V] [Fintype D]
    (q : ℕ) (s : V → D → V) (J : D → ℝ) (σ : V → ℝ) (a : Fin 3) (β b : ℝ)
    (h : (mwFiniteRangeHamiltonian q s J σ 0 - (b : ℂ) • mwCartesianObservable q σ a).IsHermitian) :
    Real.log (mwQuantumPartition h β) / (Fintype.card V : ℝ) =
      mwFiniteRangePressure q s J σ β b := by
  sorry

end Coelestis.CriticalPhenomena
