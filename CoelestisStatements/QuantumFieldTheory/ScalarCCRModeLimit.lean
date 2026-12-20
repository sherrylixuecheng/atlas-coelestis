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
  have hTerm (i : ι) :
      ⟪w i, z i⟫_ℂ - ⟪z i, w i⟫_ℂ = z i * conj (w i) - conj (z i) * w i := by
    rw [RCLike.inner_apply, RCLike.inner_apply']
  have hSum : HasSum (fun i => z i * conj (w i) - conj (z i) * w i)
      (⟪w, z⟫_ℂ - ⟪z, w⟫_ℂ) := by
    rw [← funext hTerm]
    exact (lp.hasSum_inner (𝕜 := ℂ) (G := fun _ : ι => ℂ) w z).sub
      (lp.hasSum_inner (𝕜 := ℂ) (G := fun _ : ι => ℂ) z w)
  have hTendsto : Tendsto (fun s : Finset ι =>
      ∑ i ∈ s, (z i * conj (w i) - conj (z i) * w i)) atTop
      (𝓝 (⟪w, z⟫_ℂ - ⟪z, w⟫_ℂ)) := hSum
  have hLimit : Tendsto (fun s : Finset ι =>
      (∑ i ∈ s, (z i * conj (w i) - conj (z i) * w i)) * observe ψ)
      atTop (𝓝 ((⟪w, z⟫_ℂ - ⟪z, w⟫_ℂ) * observe ψ)) := hTendsto.mul tendsto_const_nhds
  refine hLimit.congr' (Eventually.of_forall fun s => ?_)
  change _ = observe (⁅scalarFieldModes s z, scalarFieldModes s w⁆ ψ)
  rw [scalarFieldModes_commutator s (⇑z) (⇑w)]
  simp [LinearMap.smul_apply, smul_eq_mul]
end Coelestis.QuantumFieldTheory

end Coelestis.QuantumFieldTheory
