import CoelestisStatements.QuantumFieldTheory.ScalarFieldFiniteModes
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Cutoff-independent scalar commutator matrix elements (QF-01 supplement)

Square-summable mode profiles give absolutely summable mixed coefficient
pairings. Combining their Hilbert inner-product sums with the finite-mode
CCR shows that every algebraic matrix element of the commutator has the
same cutoff-independent limit. The net ranges over all finite mode sets.
Construction of the unbounded field operators themselves and identification
of the one-particle pairing with the Klein–Gordon causal distribution remain
open.
-/

open BosonicLean.Fock Filter
open scoped BigOperators ComplexConjugate InnerProductSpace Topology

attribute [local instance] LieRing.ofAssociativeRing

namespace Coelestis.QuantumFieldTheory

set_option autoImplicit false


/-- Matrix elements of the finite-mode commutator converge along the directed
net of all finite cutoffs, with the antisymmetric one-particle pairing. -/
theorem scalarFieldModes_commutator_limit {ι : Type*} [DecidableEq ι]
    (z w : lp (fun _ : ι => ℂ) 2)
    (ψ : FormalFock ι ℂ) (observe : FormalFock ι ℂ →ₗ[ℂ] ℂ) :
    Tendsto (fun s : Finset ι => observe (⁅scalarFieldModes s z, scalarFieldModes s w⁆ ψ))
      atTop (𝓝 ((⟪w, z⟫_ℂ - ⟪z, w⟫_ℂ) * observe ψ)) := by
  sorry

end Coelestis.QuantumFieldTheory
