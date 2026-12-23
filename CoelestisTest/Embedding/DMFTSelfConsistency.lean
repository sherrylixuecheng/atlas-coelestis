import Coelestis.Embedding.DMFTSelfConsistency

/-!
# Tests for EM-07 · DMFT self-consistency, finite-bath form

1. **The hypotheses can hold** (the statements are not vacuous): `z = i` has `Im z > 0`, and a
   two-momentum lattice is a nonempty finite `K`.
2. **Known answer for the definitions**: one bath level `ε = 0` with coupling `V = 1` and `μ = 0`
   gives `Δ(i) = 1/i = −i`, `𝒢₀(i)⁻¹ = 2i`, so by EM-07.3 the impurity entry of `(i − H)⁻¹` for
   `H = [[0, 1], [1, 0]]` is `1/(2i) = −i/2` (directly: `z/(z² − 1)` at `z = i`).
3. **A noninteracting self-consistent example that can be checked by hand**: the two-site dimer
   dispersion with band energies `±1` (hopping 1), at `μ = 0` and without interactions, has
   `G_loc(z) = ½[1/(z − 1) + 1/(z + 1)] = 1/(z − 1/z)`. This is exactly the Weiss function of the
   one-level bath of test 2 (`Δ(z) = 1/z`), so that bath with the noninteracting impurity solver
   satisfies the self-consistency `IsDMFTSelfConsistent` on the whole set `Im z ≠ 0`.
-/

namespace Coelestis.Embedding.DMFTTest

open Coelestis.Embedding

/-- One bath level at energy `0`. -/
private def ε₁ : Unit → ℝ := fun _ => 0

/-- Unit coupling of the impurity to that level. -/
private def V₁ : Unit → ℂ := fun _ => 1

/-- Two momenta with band energies `+1` and `−1`. -/
private def εk₂ : Fin 2 → ℝ := ![1, -1]

/-- Test 1: the hypotheses `0 < Im z` and `Nonempty K` can hold. -/
example : 0 < Complex.I.im ∧ Nonempty (Fin 2) := ⟨by simp, ⟨0⟩⟩

/-- Test 2a: `Δ(i) = −i` for the one-level bath. -/
private theorem hyb_I : hybridization ε₁ V₁ Complex.I = -Complex.I := by
  simp [hybridization, ε₁, V₁]

/-- Test 2b: `𝒢₀(i)⁻¹ = 2i`. -/
private theorem weissInv_I : weissInv 0 ε₁ V₁ Complex.I = 2 * Complex.I := by
  rw [weissInv, hyb_I]; push_cast; ring

/-- Test 2c: the impurity entry of `(i − H)⁻¹` is `−i/2`. -/
private theorem resolvent_I :
    (Complex.I • (1 : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℂ) - andersonMatrix 0 ε₁ V₁)⁻¹
      (Sum.inl ()) (Sum.inl ()) = -Complex.I / 2 := by
  rw [impurity_resolvent_entry 0 ε₁ V₁ (by simp), weissInv_I]
  field_simp
  simp

/-- Test 3: the one-level bath with the noninteracting solver is a DMFT fixed point for the
two-momentum lattice with band energies `±1`, on all frequencies off the real axis. -/
private theorem twoSite_selfConsistent :
    IsDMFTSelfConsistent {z : ℂ | z.im ≠ 0} 0 ε₁ V₁ εk₂
      (fun z => (z • (1 : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℂ) - andersonMatrix 0 ε₁ V₁)⁻¹
        (Sum.inl ()) (Sum.inl ())) := by
  rw [selfConsistent_noninteracting_iff _ (fun z hz => hz)]
  intro z hz
  have hz0 : z ≠ 0 := fun h => hz (by simp [h])
  have hz1 : z - 1 ≠ 0 := fun h => hz (by simpa using congrArg Complex.im h)
  have hz2 : z + 1 ≠ 0 := fun h => hz (by simpa using congrArg Complex.im h)
  simp [weissInv, hybridization, localGreen, ε₁, V₁, εk₂, Fin.sum_univ_two]
  rw [show z - z⁻¹ = (z - 1) * (z + 1) / z by field_simp; ring]
  rw [inv_div]
  field_simp
  ring

end Coelestis.Embedding.DMFTTest
