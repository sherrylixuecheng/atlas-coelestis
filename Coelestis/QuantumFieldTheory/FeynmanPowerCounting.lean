import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-!
# Superficial ultraviolet degree of a connected Feynman graph (QF-30)

Separate the internal and external lines by field species. The momentum degree assigns
(d) powers per loop measure, subtracts a propagator's species-dependent falloff degree
for each internal line, and adds the counted derivative powers at each vertex.
The two graph inputs are the connected Euler loop count and the half-edge count by species.
Substituting these counts gives a sum of vertex contributions and external-line contributions.
In four-dimensional spinor QED and scalar φ⁴ theory the vertex contributions vanish.
The degree concerns uniform scaling of the loop momenta. Convergence under independent
subgraph scalings, symmetry cancellations and the construction of counterterms are outside scope.
-/

set_option autoImplicit false

open scoped BigOperators

namespace Coelestis.QuantumFieldTheory

/-- The integer degree assigned by superficial power counting. -/
def superficialDegree {S V : Type*} [Fintype S] [Fintype V]
    (dimension : ℤ) (loops : ℕ) (internal : S → ℕ) (falloff : S → ℤ)
    (derivativeOrder : V → ℕ) : ℤ :=
  dimension * (loops : ℤ) - (∑ s, falloff s * (internal s : ℤ)) +
    ∑ v, (derivativeOrder v : ℤ)

/-- Twice the superficial degree, expressed through vertex valences and external lines.
The half-edge equation counts both ends of each internal line, including a self-loop. -/
theorem superficialDegree_eq_external_and_vertices {S V : Type*} [Fintype S] [Fintype V]
    (dimension : ℤ) (loops : ℕ) (internal external : S → ℕ) (falloff : S → ℤ)
    (valence : V → S → ℕ) (derivativeOrder : V → ℕ)
    (hLoops : loops + Fintype.card V = (∑ s, internal s) + 1)
    (hIncidence : ∀ s, (∑ v, valence v s) = 2 * internal s + external s) :
    2 * superficialDegree dimension loops internal falloff derivativeOrder =
      2 * dimension - (∑ s, (dimension - falloff s) * (external s : ℤ)) +
        ∑ v, (2 * ((derivativeOrder v : ℤ) - dimension) +
          ∑ s, (dimension - falloff s) * (valence v s : ℤ)) := by
  have hLoop' : (loops : ℤ) + Fintype.card V = (∑ s, (internal s : ℤ)) + 1 := by
    exact_mod_cast hLoops
  have hIncidence' (s : S) :
      (∑ v, (valence v s : ℤ)) = 2 * (internal s : ℤ) + (external s : ℤ) := by
    exact_mod_cast hIncidence s
  have hWeight : (∑ v, ∑ s, (dimension - falloff s) * (valence v s : ℤ)) =
      2 * (dimension * (∑ s, (internal s : ℤ)) -
        ∑ s, falloff s * (internal s : ℤ)) +
      ∑ s, (dimension - falloff s) * (external s : ℤ) := calc
    _ = ∑ s, (dimension - falloff s) * (∑ v, (valence v s : ℤ)) := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = ∑ s, (2 * (dimension * (internal s : ℤ) - falloff s * (internal s : ℤ)) +
        (dimension - falloff s) * (external s : ℤ)) := by
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [hIncidence']
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
  unfold superficialDegree
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hWeight]
  rw [← sub_eq_zero] at hLoop'
  linear_combination 2 * dimension * hLoop'

/-- In four-dimensional spinor QED, species 0 is the photon and species 1 is the
fermion. A derivative-free QED vertex has one photon and two fermion half-edges.
Twice the nominal degree is (8-2E_A-3E_ψ). -/
theorem qed_superficialDegree_four {V : Type*} [Fintype V]
    (loops : ℕ) (internal external : Fin 2 → ℕ)
    (hLoops : loops + Fintype.card V = internal 0 + internal 1 + 1)
    (hPhoton : Fintype.card V = 2 * internal 0 + external 0)
    (hFermion : 2 * Fintype.card V = 2 * internal 1 + external 1) :
    2 * superficialDegree 4 loops internal ![2, 1] (fun _ : V => 0) =
      8 - 2 * (external 0 : ℤ) - 3 * (external 1 : ℤ) := by
  have hLoops' : (loops : ℤ) + Fintype.card V =
      (internal 0 : ℤ) + (internal 1 : ℤ) + 1 := by exact_mod_cast hLoops
  have hPhoton' : (Fintype.card V : ℤ) = 2 * (internal 0 : ℤ) + (external 0 : ℤ) := by
    exact_mod_cast hPhoton
  have hFermion' : 2 * (Fintype.card V : ℤ) = 2 * (internal 1 : ℤ) + (external 1 : ℤ) := by
    exact_mod_cast hFermion
  simp [superficialDegree, Fin.sum_univ_two]
  linarith

/-- A derivative-free scalar φ⁴ vertex has four scalar half-edges. In dimension
four the degree is (4-E), with (E) the number of external scalar lines. -/
theorem phi4_superficialDegree_four {V : Type*} [Fintype V]
    (loops internal external : ℕ)
    (hLoops : loops + Fintype.card V = internal + 1)
    (hScalar : 4 * Fintype.card V = 2 * internal + external) :
    superficialDegree 4 loops (fun _ : Fin 1 => internal) (fun _ => 2)
      (fun _ : V => 0) = 4 - (external : ℤ) := by
  have hLoops' : (loops : ℤ) + Fintype.card V = (internal : ℤ) + 1 := by
    exact_mod_cast hLoops
  have hScalar' : 4 * (Fintype.card V : ℤ) = 2 * (internal : ℤ) + (external : ℤ) := by
    exact_mod_cast hScalar
  simp [superficialDegree]
  linarith

end Coelestis.QuantumFieldTheory
