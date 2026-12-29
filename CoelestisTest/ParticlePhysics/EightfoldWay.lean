import Coelestis.ParticlePhysics.EightfoldWay

/-!
# Tests for PP-03 · Eightfold way

1. **The hypotheses can hold together**: the identity and `U = diag(i, i, -1)` lie in
   `Matrix.specialUnitaryGroup (Fin 3) ℂ`, so the `SU(3)` statements apply; the traceless matrix
   `λ₃ = diag(1, -1, 0)` is in the octet and stays there under `U`.
2. **Known answer (dimension count)**: `8 + 1 = 9`, `6 + 3 = 9` and `10 + 8 + 8 + 1 = 27`.
3. **Known answer (`3̄` law)**: for `U = diag(i, i, -1)` and `v = (1, 0, 0)` the `(1, 2)` entry of
   `U [v]_ε Uᵀ` is `-i`, the first component of `Ū v`.
4. **Known answer (baryon states)**: the flavour tensor `uuu` (the `Δ⁺⁺`) lies in the decuplet, and
   the mixed-antisymmetric proton-type tensor `(ud - du) u` lies in `M_A`.
5. **Irreducibility is not vacuous**: the line through `uuu` is a non-zero proper subspace of the
   decuplet, so by `flavourDecuplet_irreducible` some `U ∈ SU(3)` moves `uuu` off that line.
6. **Known answer (octet isomorphisms)**: `Φ` sends the matrix unit `E₀₂` to `(ud - du) u`, and `Ψ`
   sends `(ud - du) u` to the mixed-symmetric proton-type tensor `(ud + du) u - 2 uud`.
-/

namespace Coelestis.ParticlePhysics.Test

open Matrix Module

/-- `diag(i, i, -1)`, a non-trivial element of `SU(3)`. -/
private noncomputable def testU : FlavourMat := Matrix.diagonal ![Complex.I, Complex.I, -1]

private theorem testU_mem : testU ∈ specialUnitaryGroup (Fin 3) ℂ := by
  rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · rw [testU, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal,
      ← diagonal_one]
    congr 1
    funext i
    fin_cases i <;> simp
  · rw [testU, det_diagonal, Fin.prod_univ_three]
    simp

/-- Test 1: the hypotheses are satisfiable. -/
example : (1 : FlavourMat) ∈ specialUnitaryGroup (Fin 3) ℂ := Submonoid.one_mem _

/-- `λ₃ = diag(1, -1, 0)` is in the octet. -/
private theorem lambda3_mem : (Matrix.diagonal ![1, -1, 0] : FlavourMat) ∈ flavourOctet := by
  simp [flavourOctet, Fin.sum_univ_three]

example : flavourMesonAct testU (Matrix.diagonal ![1, -1, 0]) ∈ flavourOctet :=
  flavourOctet_invariant testU_mem lambda3_mem

/-- Test 2: the dimension counts. -/
example : finrank ℂ flavourOctet + finrank ℂ flavourSinglet = 9 := by
  rw [finrank_flavourOctet, finrank_flavourSinglet]

example : finrank ℂ flavourSextet + finrank ℂ flavourAntitriplet = 9 := by
  rw [finrank_flavourSextet, finrank_flavourAntitriplet]

example : finrank ℂ flavourDecuplet + finrank ℂ flavourMixedS + finrank ℂ flavourMixedA +
    finrank ℂ flavourBaryonSinglet = 27 := by
  rw [finrank_flavourDecuplet, finrank_flavourMixedS, finrank_flavourMixedA,
    finrank_flavourBaryonSinglet]

/-- Test 3: the `3̄` law on an explicit element. -/
example : flavourDiquarkAct testU (flavourEpsMat ![1, 0, 0]) 1 2 = -Complex.I := by
  rw [flavourDiquarkAct_flavourEpsMat testU_mem]
  simp [flavourEpsMat, testU, mulVec, dotProduct, Fin.sum_univ_three]

example : flavourDiquarkAct testU (flavourEpsMat ![1, 0, 0]) 1 2 = -Complex.I := by
  simp [flavourDiquarkAct, flavourEpsMat, testU, Matrix.mul_apply, Fin.sum_univ_three]

/-- The flavour tensor `uuu`. -/
private def tensorUUU : FlavourTensor3 := fun i j k => if i = 0 ∧ j = 0 ∧ k = 0 then 1 else 0

/-- The mixed-antisymmetric tensor `(ud - du) u`. -/
private def tensorMA : FlavourTensor3 := fun i j k =>
  if k = 0 then (if i = 0 ∧ j = 1 then 1 else 0) - (if i = 1 ∧ j = 0 then 1 else 0) else 0

/-- Test 4: `uuu` is in the decuplet. -/
example : tensorUUU ∈ flavourDecuplet := by
  intro i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [tensorUUU]

/-- Test 4: `(ud - du) u` is in the mixed-antisymmetric octet. -/
example : tensorMA ∈ flavourMixedA := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · change flavourSymmetrizer tensorMA = 0
    funext i j k
    rw [flavourSymmetrizer_apply]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [tensorMA]
  · change flavourAntisymmetrizer tensorMA = 0
    funext i j k
    rw [flavourAntisymmetrizer_apply]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [tensorMA]
  · intro i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [tensorMA]

/-- Test 4: `(ud - du) u` is not zero, so `M_A` is not trivially satisfied. -/
example : tensorMA 0 1 0 = 1 := by simp [tensorMA]

-- ==== appended: R-PP03 (Claude Opus 5.5 medium, 2026-12-25) ====

private theorem tensorUUU_mem : tensorUUU ∈ flavourDecuplet := by
  intro i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [tensorUUU]

private theorem tensorUUU_ne_zero : tensorUUU ≠ 0 := fun h => by
  simpa [tensorUUU] using congrFun (congrFun (congrFun h 0) 0) 0

/-- Test 5: the line through `uuu` is not `SU(3)`-invariant. -/
example : ¬ ∀ U ∈ specialUnitaryGroup (Fin 3) ℂ, ∀ T ∈ Submodule.span ℂ {tensorUUU},
    flavourBaryonAct U T ∈ Submodule.span ℂ {tensorUUU} := by
  intro hinv
  have hle : Submodule.span ℂ {tensorUUU} ≤ flavourDecuplet := by
    rw [Submodule.span_le, Set.singleton_subset_iff]
    exact tensorUUU_mem
  rcases flavourDecuplet_irreducible.2 _ hle hinv with h | h
  · rw [Submodule.span_singleton_eq_bot] at h
    exact tensorUUU_ne_zero h
  · have h1 := finrank_span_singleton (K := ℂ) tensorUUU_ne_zero
    rw [h, finrank_flavourDecuplet] at h1
    exact absurd h1 (by norm_num)

/-- The mixed-symmetric tensor `(ud + du) u - 2 uud`. -/
private def tensorMS : FlavourTensor3 := fun i j k =>
  (if (i = 0 ∧ j = 1 ∧ k = 0) ∨ (i = 1 ∧ j = 0 ∧ k = 0) then 1 else 0) -
    (if i = 0 ∧ j = 0 ∧ k = 1 then 2 else 0)

/-- Test 6: `Φ (E₀₂) = (ud - du) u`. -/
example : flavourOctetToMixedA (Matrix.of fun i j => if i = 0 ∧ j = 2 then 1 else 0) =
    tensorMA := by
  funext a b k
  fin_cases a <;> fin_cases b <;> fin_cases k <;>
    simp [flavourOctetToMixedA, flavourEpsMat, tensorMA]

/-- Test 6: `Ψ ((ud - du) u) = (ud + du) u - 2 uud`. -/
example : flavourMixedAToMixedS tensorMA = tensorMS := by
  funext a b k
  fin_cases a <;> fin_cases b <;> fin_cases k <;>
    simp [flavourMixedAToMixedS, tensorMA, tensorMS]
  norm_num

end Coelestis.ParticlePhysics.Test
