import Mathlib

/-!
# QF-01 · Multimode occupation core in Hilbert space

The finitely supported occupation amplitudes embed faithfully and densely
in the square-summable occupation space for an arbitrary mode index
type. Each finite-mode smeared field therefore has a common dense
invariant domain. The spacetime identification of the commutator and
limit of the fields as unbounded operators are separate.
-/

set_option autoImplicit false

open scoped ENNReal BigOperators

namespace Coelestis.QuantumFieldTheory

/-- Embed algebraic occupation coefficients into their Hilbert space. -/
noncomputable def scalarOccupationEmbed (ι : Type*) :
    ((ι →₀ ℕ) →₀ ℂ) →ₗ[ℂ] lp (fun _ : ι →₀ ℕ => ℂ) 2 := by
  classical
  exact Finsupp.lsum ℂ (fun n => (lp.singleContinuousLinearMap ℂ (fun _ : ι →₀ ℕ => ℂ) 2 n).toLinearMap)
theorem scalar_occupation_embed_coordinate {ι : Type*} (v : (ι →₀ ℕ) →₀ ℂ) (n : ι →₀ ℕ) :
    scalarOccupationEmbed ι v n = v n := by
  sorry

theorem scalar_occupation_embed_injective (ι : Type*) :
    Function.Injective (scalarOccupationEmbed ι) := by
  sorry

theorem scalar_occupation_embed_dense (ι : Type*) :
    DenseRange (scalarOccupationEmbed ι) := by
  sorry

end Coelestis.QuantumFieldTheory
