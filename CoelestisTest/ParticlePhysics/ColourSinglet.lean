import Coelestis.ParticlePhysics.ColourSinglet

/-!
# Tests for PP-07 · Colour-singlet states

1. **The hypotheses can hold together**: the identity and a signed colour swap lie in
   `Matrix.specialUnitaryGroup (Fin 3) ℂ`, so the invariance results apply to nontrivial elements.
2. **Known answer**: `ε_{012} = 1`, `ε_{102} = −1`, `ε_{112} = 0`.
3. **Known answer**: for `q = q̄ = (1, 0, 0)` the `q q̄` pairing is `1`, also after the swap.
4. **Known answer**: the scalar matrix `2 · 1` scales `ε` by `det = 8`.
5. **Contrast (unitary, not special)**: `diag(i, 1, 1)` is unitary with `det = i`, and `ε` is not
   invariant under it, so the restriction to `SU(3)` cannot be dropped.
6. **Known answer**: the `SU(3)`-invariant space in `3 ⊗ 3 ⊗ 3` has dimension `1`.
-/

namespace Coelestis.ParticlePhysics.Test

open Matrix Coelestis.ParticlePhysics

/-- Test 1: the hypotheses are satisfiable. -/
example : (1 : Matrix (Fin 3) (Fin 3) ℂ) ∈ specialUnitaryGroup (Fin 3) ℂ :=
  Submonoid.one_mem _

example : colourSwap01 ∈ specialUnitaryGroup (Fin 3) ℂ := colourSwap01_mem

example : colourTripleAct colourSwap01 colourEpsilon = colourEpsilon :=
  (colourEpsilon_invariant_iff_special
    (mem_specialUnitaryGroup_iff.mp colourSwap01_mem).1).mpr colourSwap01_mem

/-- Test 2: values of the colour symbol. -/
example : colourEpsilon 0 1 2 = 1 := by rw [colourEpsilon_eq_det, det_fin_three]; simp
example : colourEpsilon 1 0 2 = -1 := by rw [colourEpsilon_eq_det, det_fin_three]; simp
example : colourEpsilon 1 1 2 = 0 := by rw [colourEpsilon_eq_det, det_fin_three]; simp

/-- Test 3: the `q q̄` pairing of `(1, 0, 0)` with itself is `1`, before and after a swap. -/
example : ∑ i, (colourSwap01 *ᵥ ![1, 0, 0]) i * star ((colourSwap01 *ᵥ ![1, 0, 0]) i)
    = (1 : ℂ) := by
  rw [colourPairing_unitary (mem_specialUnitaryGroup_iff.mp colourSwap01_mem).1]
  simp [Fin.sum_univ_three]

/-- Test 4: `2 · 1` scales `ε` by `det (2 · 1) = 8`. -/
example : colourTripleAct (2 : Matrix (Fin 3) (Fin 3) ℂ) colourEpsilon
    = (8 : ℂ) • colourEpsilon := by
  rw [colourTripleAct_epsilon]
  congr 1
  rw [det_fin_three]
  simp [Matrix.ofNat_apply]
  norm_num

/-- Test 5: `diag(i, 1, 1)` is unitary but `ε` is not invariant under it. -/
example : diagonal ![Complex.I, 1, 1] ∈ unitaryGroup (Fin 3) ℂ ∧
    colourTripleAct (diagonal ![Complex.I, 1, 1]) colourEpsilon ≠ colourEpsilon := by
  refine ⟨mem_unitaryGroup_iff.mpr ?_, ?_⟩
  · ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Matrix.star_apply, diagonal_apply]
  · rw [Ne, colourTripleAct_epsilon_eq_self_iff, det_fin_three]
    intro h
    have hre := congrArg Complex.re h
    simp at hre

/-- Test 6: the invariant space is one-dimensional. -/
example : Module.finrank ℂ (Submodule.span ℂ {T : Fin 3 → Fin 3 → Fin 3 → ℂ |
    ∀ U ∈ specialUnitaryGroup (Fin 3) ℂ, colourTripleAct U T = T}) = 1 :=
  finrank_colourInvariants

end Coelestis.ParticlePhysics.Test
