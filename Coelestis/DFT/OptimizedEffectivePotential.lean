import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.BigOperators.Field

/-!
# DF-20 · Exchange-only optimized effective potential on a finite lattice

Consider a single spin channel with real occupied and virtual Kohn–Sham orbitals on a finite
lattice, with counting measure. Use separate index types for occupied and virtual orbitals.
`transition i a x` represents the product of the two orbitals at site `x`. The local potential
acts by sitewise multiplication, while `exchange a i` represents the occupied-to-virtual matrix
element of the nonlocal Fock exchange operator. The off-diagonal Fock matrix element is therefore
the exchange matrix element minus the local exchange matrix element in this basis.

Assume a local minimum of the exact-exchange energy with respect to the local exchange potential.
The hypotheses specify the first-order occupied-to-virtual orbital response for each local
perturbation and the energy derivative obtained by contracting that response with the Fock
matrix elements. With nonzero occupied–virtual gaps, eliminating the orbital response and
varying one site at a time gives the lattice version of the OEP integral equation.
Existence of the orbitals, derivation of their differentiable response and of the energy
derivative from a microscopic Hamiltonian, existence and uniqueness of a minimizing potential,
and the continuum integral equation are outside this statement.
-/

namespace Coelestis.DFT

open scoped BigOperators

variable {S O A : Type*} [Fintype S] [Fintype O] [Fintype A]

/-- Occupied-to-virtual matrix element of a local lattice potential. -/
def oepLocalElement (transition : O → A → S → ℝ) (v : S → ℝ) (i : O) (a : A) : ℝ :=
  ∑ x, transition i a x * v x

/-- The independent-particle density response kernel in one real spin channel. -/
noncomputable def oepKernel (transition : O → A → S → ℝ) (εocc : O → ℝ) (εvirt : A → ℝ)
    (x y : S) : ℝ :=
  ∑ i, ∑ a, 2 * transition i a x * transition i a y / (εocc i - εvirt a)

/-- The exchange source in the lattice OEP equation. -/
noncomputable def oepExchangeSource (transition : O → A → S → ℝ) (εocc : O → ℝ)
    (εvirt : A → ℝ) (exchange : A → O → ℝ) (x : S) : ℝ :=
  ∑ i, ∑ a, 2 * transition i a x * exchange a i / (εocc i - εvirt a)

/-- A minimizing local exchange potential satisfies the OEP response equation at every site. -/
theorem oep_equation_of_isLocalMin
    (transition : O → A → S → ℝ) (εocc : O → ℝ) (εvirt : A → ℝ)
    (exchange : A → O → ℝ) (energy : (S → ℝ) → ℝ) (v : S → ℝ)
    (response : (S → ℝ) → O → A → ℝ) (hmin : IsLocalMin energy v)
    (hgap : ∀ i a, εocc i - εvirt a ≠ 0)
    (hresponse : ∀ w i a, response w i a * (εocc i - εvirt a) =
      oepLocalElement transition w i a)
    (henergy : ∀ w, HasDerivAt (fun t : ℝ => energy (v + t • w))
      (∑ i, ∑ a, 2 * response w i a * (exchange a i - oepLocalElement transition v i a)) 0) :
    ∀ x, ∑ y, oepKernel transition εocc εvirt x y * v y =
      oepExchangeSource transition εocc εvirt exchange x := by
  classical
  intro x
  let w : S → ℝ := Pi.single x 1
  have hcontinuous : ContinuousAt (fun t : ℝ => v + t • w) 0 := by fun_prop
  have hmin' : IsLocalMin (fun t : ℝ => energy (v + t • w)) 0 :=
    IsLocalMin.comp_continuous (by simpa using hmin) hcontinuous
  have hstationary := (henergy w).deriv.symm.trans hmin'.deriv_eq_zero
  have hresponse' (i : O) (a : A) : response w i a =
      transition i a x / (εocc i - εvirt a) := by
    apply (eq_div_iff (hgap i a)).mpr
    simpa [oepLocalElement, w, Pi.single_apply, mul_ite] using hresponse w i a
  have hkernel : ∑ y, oepKernel transition εocc εvirt x y * v y =
      ∑ i, ∑ a, 2 * transition i a x * oepLocalElement transition v i a /
        (εocc i - εvirt a) := by
    simp only [oepKernel, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [oepLocalElement, Finset.mul_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro y _
    ring
  have hresidual : oepExchangeSource transition εocc εvirt exchange x -
      (∑ y, oepKernel transition εocc εvirt x y * v y) =
      ∑ i, ∑ a, 2 * response w i a * (exchange a i - oepLocalElement transition v i a) := by
    rw [hkernel, oepExchangeSource, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rw [hresponse']
    ring
  exact (sub_eq_zero.mp (hresidual.trans hstationary)).symm

end Coelestis.DFT
