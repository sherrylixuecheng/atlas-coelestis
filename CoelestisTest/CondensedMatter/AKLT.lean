import Coelestis.CondensedMatter.AKLT

/-!
# Tests for CD-13 · AKLT model

1. **The hypotheses can hold together**: on the three-site ring (`L = 3`) the valence-bond-solid
   state is nonzero, has zero energy, and the quadratic form is nonnegative.
2. **Known answers for the two-site definitions**: on `|+1, +1⟩`, `S·S` has diagonal entry
   `m₁ m₂ = 1`; the flip-flop entry `⟨0, +1| S·S |+1, 0⟩` is `1`; and `P₂` has diagonal entry `1`
   on `|+1, +1⟩` (which is purely spin 2) and `0` on `|0, 0⟩ ↔ |+1, +1⟩`.
3. **Known answers for the state**: on the two-site ring,
   `ψ(+1, −1) = Tr(A^{+1} A^{−1}) = −2/3` and `ψ(+1, +1) = Tr((A^{+1})²) = 0`.
4. **Explicit zero-energy check at `L = 2`**: the bond projector `P₂(0, 1)` annihilates the
   two-site state at the configuration `(+1, −1)`, computed directly from the definitions; the
   state itself is nonzero there (test 3).
-/

namespace Coelestis.CondensedMatter.AKLTTest

open Coelestis.CondensedMatter Matrix
open scoped ComplexOrder

/-- Test 1: the three-site ring satisfies `L ≥ 2`, and the VBS state is a zero-energy ground state. -/
example : akltState 3 ≠ 0 ∧ akltHam 3 (akltState 3) = 0 ∧
    ∀ ψ : SpinOneConfig 3 → ℂ, 0 ≤ ∑ s, star (ψ s) * akltHam 3 ψ s :=
  akltState_groundState (by norm_num)

/-- Test 2: `⟨+1, +1| S·S |+1, +1⟩ = 1`. -/
example : spinOneDot (0, 0) (0, 0) = 1 := by
  simp [spinOneDot, spinOne, Fin.sum_univ_three, kroneckerMap_apply]

/-- Test 2: `⟨+1, 0| S·S |0, +1⟩ = 1` (the flip-flop term `½ (S⁺S⁻ + S⁻S⁺)`). -/
example : spinOneDot (0, 1) (1, 0) = 1 := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  simp [spinOneDot, spinOne, Fin.sum_univ_three, kroneckerMap_apply]
  ring_nf
  rw [inv_pow, h2, Complex.I_sq]; norm_num

/-- Test 2: `⟨+1, +1| P₂ |+1, +1⟩ = 1`. -/
example : spinTwoProj (0, 0) (0, 0) = 1 := by
  simp [spinTwoProj, spinTwoVec, Fin.sum_univ_five, vecMulVec_apply]

/-- Test 2: `⟨0, 0| P₂ |+1, +1⟩ = 0` (different `M`). -/
example : spinTwoProj (1, 1) (0, 0) = 0 := by
  simp [spinTwoProj, spinTwoVec, Fin.sum_univ_five, vecMulVec_apply]

/-- Test 3: `ψ(+1, −1) = −2/3` on the two-site ring. -/
example : akltState 2 ![0, 2] = -(2 / 3) := by
  simp [akltState, List.ofFn_succ, akltA, Matrix.trace_fin_two]
  rw [div_mul_div_comm, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num),
    Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- Test 3: `ψ(+1, +1) = 0` on the two-site ring. -/
example : akltState 2 ![0, 0] = 0 := by
  simp [akltState, List.ofFn_succ, akltA, Matrix.trace_fin_two]

/-- Test 4: `P₂(0, 1)` annihilates the two-site state at `(+1, −1)`, computed by hand from the
definitions (not from the theorem): `(1/6)(ψ(+1,−1) + ψ(−1,+1)) + (2/6) ψ(0,0)
= (1/6)(−2/3 − 2/3) + (1/3)(2/3) = 0`. -/
example : akltBondOp (0 : Fin 2) 1 spinTwoProj (akltState 2) ![0, 2] = 0 := by
  simp [akltBondOp, spinTwoProj, spinTwoVec, Fin.sum_univ_five, Fin.sum_univ_three, vecMulVec_apply,
    akltState, List.ofFn_succ, akltA, Matrix.trace_fin_two, Function.update_apply, Pi.single_apply]
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  ring_nf
  rw [h2, map_ofNat]
  ring

/-- Test 4: the same bond annihilation from the general theorem, at `L = 2`. -/
example : akltBondOp (0 : Fin 2) (finRotate 2 0) spinTwoProj (akltState 2) = 0 :=
  akltBondOp_akltState le_rfl 0

end Coelestis.CondensedMatter.AKLTTest

-- ==== appended: R-CD10-CD13 (Claude Opus 5.5 medium, 2026-12-25) ====

namespace Coelestis.CondensedMatter.AKLTTest

open Coelestis.CondensedMatter

/-- Non-vacuity of the uniqueness theorem: on the three-site ring the valence-bond-solid state
itself satisfies the hypothesis `⟨ψ, H ψ⟩ = 0`. -/
example : ∃ c : ℂ, akltState 3 = c • akltState 3 :=
  akltState_unique le_rfl _ (by simp [akltHam_akltState (by norm_num : 2 ≤ 3)])

/-- Known answer: the fully polarised state `|+1, +1, +1⟩` (total spin 3) is not annihilated by
the three-site AKLT Hamiltonian, since the valence-bond-solid amplitude
`Tr((A^{+1})³)` of that configuration vanishes. -/
example : akltHam 3 (Pi.single (fun _ => 0) 1) ≠ 0 := by
  intro h
  obtain ⟨c, hc⟩ := (akltHam_eq_zero_iff le_rfl _).mp h
  have h0 := congrFun hc fun _ => 0
  simp [akltState, List.ofFn_succ, akltA, Matrix.trace_fin_two] at h0

end Coelestis.CondensedMatter.AKLTTest
