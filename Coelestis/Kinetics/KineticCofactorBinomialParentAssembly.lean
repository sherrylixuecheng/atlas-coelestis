import Coelestis.Kinetics.KineticTreeCofactorParent
import CRNT.Deficiency.TerminalKernelDimension
import CRNT.Equilibria.TreeConstantCriterion

/-!
# KN-14 · Determinantal binomial criterion for complex balance

For a finite weakly reversible mass-action network with positive rates, an arbitrary
positive concentration is complex balanced exactly when the within-linkage-class
mass-action binomials vanish with the rooted kinetic cofactors as coefficients.
Each cofactor is computed by deleting its root from the linkage block of the negative
transpose of the kinetic Laplacian. Parallel reaction channels contribute separately.

The proof substitutes the directed matrix-tree identity into the CRNT tree-constant
criterion. The result gives a pointwise characterization on the positive concentration
domain. The imported terminal-class basis and dimension results apply to arbitrary
finite networks, including those without weak reversibility.

Catalogue id: KN-14. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.Kinetics

open scoped Classical

variable {S : Type} [DecidableEq S] [Fintype S]

/-- Positive complex balance is equivalent to the binomial equations with linkage-class
kinetic cofactors as coefficients. -/
theorem complexBalanced_iff_kineticCofactorBinomials (N : CRNT.Network S)
    (κ : N.RateConstants) (hwr : N.WeaklyReversible)
    (x : CRNT.Concentration S) (hx : x.Positive) :
    N.IsComplexBalanced κ x ↔
      ∀ i j : N.ComplexIdx, N.Linked i.1 j.1 →
        (kineticTreeMinor N κ j).det * N.complexMonomial x i =
          (kineticTreeMinor N κ i).det * N.complexMonomial x j := by
  rw [N.complexBalanced_iff_treeConstantBinomials κ hwr hx]
  simp only [CRNT.Network.SatisfiesTreeConstantBinomials, kinetic_tree_cofactor]

end Coelestis.Kinetics
