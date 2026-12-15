import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Data.Fin.VecNotation
import CoelestisStatements.ExcitedStates.NonCrossing

/-!
# OR-03 · Orbital and state correlation in a finite electrocyclic model

A continuous unit eigenvector of one fixed symmetry operator with eigenvalues ±1 has a
constant symmetry sign, for an orbital or a state. Its sign is the continuous expectation
value of the symmetry operator, so a sign change would require a zero by the IVT.

For butadiene to cyclobutene, take as input the four frontier orbital labels under the
preserved twofold rotation or mirror, ordered within each endpoint by energy. The product
orbitals are ordered σ, π, π*, σ*. Correlate orbitals by symmetry and within-sector order
(the no-crossing assumption). The conrotatory diagram preserves closed-shell filling,
whereas in the disrotatory diagram the reactant HOMO cannot correlate to an occupied
product orbital.

At state level, two continuous diabatic configuration energies with reversed order at
the endpoints necessarily meet. A real symmetric two-state model with nonzero coupling
has distinct eigenvalues there. The endpoint labels, paths, and coupling are model inputs.
No molecular Hamiltonian, quantitative barrier, or general pericyclic selection rule is derived.
The orbital correlation follows Woodward and Hoffmann (1968), and the state distinction
follows Longuet-Higgins and Abrahamson (1965). Catalogue id OR-03.
-/

namespace Coelestis.Organic

open Set Coelestis.ExcitedStates
open scoped RealInnerProductSpace

/-- A continuous normalized orbital or state branch cannot switch symmetry sign. -/
theorem correlation_sign_constant
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (symmetry : V →L[ℝ] V) (branch : ℝ → V) (sign : ℝ → ℝ)
    (hBranch : ContinuousOn branch (Icc 0 1))
    (hUnit : ∀ t ∈ Icc (0 : ℝ) 1, ‖branch t‖ = 1)
    (hSign : ∀ t ∈ Icc (0 : ℝ) 1, sign t = 1 ∨ sign t = -1)
    (hEigen : ∀ t ∈ Icc (0 : ℝ) 1, symmetry (branch t) = sign t • branch t)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    sign t = sign 0 := by
  sorry

/-- Symmetric (`true`) or antisymmetric (`false`) butadiene orbital labels, in energy order. -/
def butadieneCorrelationSign (conrotatory : Bool) : Fin 4 → Bool :=
  if conrotatory then ![false, true, false, true] else ![true, false, true, false]

/-- Cyclobutene labels in energy order σ, π, π*, σ*; true means symmetric. -/
def cyclobuteneCorrelationSign (conrotatory : Bool) : Fin 4 → Bool :=
  if conrotatory then ![true, false, true, false] else ![true, true, false, false]

/-- The branch map preserves labels and order among orbitals of a common label. -/
def IsElectrocyclicCorrelation (conrotatory : Bool) (link : Equiv.Perm (Fin 4)) : Prop :=
  (∀ i, butadieneCorrelationSign conrotatory i =
    cyclobuteneCorrelationSign conrotatory (link i)) ∧
  (∀ i j, i < j → butadieneCorrelationSign conrotatory i =
    butadieneCorrelationSign conrotatory j → link i < link j)

/-- There is an ordered correlation preserving both occupied orbitals exactly in the
conrotatory case. Four independent electrons doubly occupy the two lowest orbitals. -/
theorem butadiene_closed_shell_correlation (conrotatory : Bool) :
    (∃ link, IsElectrocyclicCorrelation conrotatory link ∧
      ∀ i : Fin 4, i < 2 → link i < 2) ↔ conrotatory = true := by
  sorry

/-- The disrotatory orbital diagram connects the reactant HOMO to the product LUMO. -/
theorem butadiene_disrotatory_correlation :
    IsElectrocyclicCorrelation false (Equiv.swap (1 : Fin 4) 2) := by
  sorry

/-- Reversed diabatic state ordering forces a crossing. Nonzero state coupling removes it. -/
theorem electrocyclic_state_avoided_crossing
    (a d : ℝ → ℝ) (coupling : ℝ)
    (ha : ContinuousOn a (Icc 0 1)) (hd : ContinuousOn d (Icc 0 1))
    (hReactant : a 0 < d 0) (hProduct : d 1 < a 1) (hCoupling : coupling ≠ 0) :
    ∃ t ∈ Ioo (0 : ℝ) 1, a t = d t ∧
      realLower (a t) coupling (d t) < realUpper (a t) coupling (d t) := by
  sorry

end Coelestis.Organic
