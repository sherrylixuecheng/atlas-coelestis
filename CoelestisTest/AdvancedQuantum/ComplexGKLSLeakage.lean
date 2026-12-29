import Coelestis.AdvancedQuantum.ComplexGKLSLeakage

open Coelestis.AdvancedQuantum

open Matrix
open scoped Matrix ComplexOrder

example : 0 ≤ (trace ((0 : Matrix Unit Unit ℂ) *
    gklsSingleChannel 1 1 ((1 : Matrix Unit Unit ℂ) * (1 : Matrix Unit Unit ℂ)ᴴ))).re :=
  (complex_gkls_single_leakage 0 1 1 (1 : Matrix Unit Unit ℂ) (by simp) (by simp)
    (by simp) (by simp)).2

-- A jump from |0⟩ to the orthogonal |1⟩ support has unit leakage.
private def targetSupport : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, 1]
private def sourceFactor : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
private def unitJump : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]

example : trace (targetSupport * gklsSingleChannel 0 unitJump
    (sourceFactor * sourceFactorᴴ)) = 1 := by
  have hQ : targetSupport * targetSupport = targetSupport := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [targetSupport, Matrix.mul_apply, Fin.sum_univ_two]
  have hHerm : targetSupportᴴ = targetSupport := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [targetSupport, Matrix.conjTranspose_apply]
  have hLeft : targetSupport * (sourceFactor * sourceFactorᴴ) = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [targetSupport, sourceFactor, Matrix.mul_apply, Matrix.vecMul_apply, dotProduct, Fin.sum_univ_two,
        Matrix.conjTranspose_apply]
  have hRight : sourceFactor * sourceFactorᴴ * targetSupport = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [targetSupport, sourceFactor, Matrix.mul_apply, Matrix.vecMul_apply, dotProduct, Fin.sum_univ_two,
        Matrix.conjTranspose_apply]
  rw [(complex_gkls_single_leakage targetSupport 0 unitJump sourceFactor hQ hHerm hLeft hRight).1]
  norm_num [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMul_apply, dotProduct, Fin.sum_univ_two,
    Matrix.conjTranspose_apply, targetSupport, sourceFactor, unitJump]

-- ==== appended: R-QI22-QI63-QA32 (Claude Opus 5.5 medium, 2026-12-25) ==== QA-32

private lemma targetSupport_idem : targetSupport * targetSupport = targetSupport := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [targetSupport, Matrix.mul_apply, Fin.sum_univ_two]

private lemma targetSupport_herm : targetSupportᴴ = targetSupport := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [targetSupport, Matrix.conjTranspose_apply]

private lemma source_left : targetSupport * (sourceFactor * sourceFactorᴴ) = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [targetSupport, sourceFactor, Matrix.mul_apply, Matrix.vecMul_apply, dotProduct,
      Fin.sum_univ_two, Matrix.conjTranspose_apply]

private lemma source_right : sourceFactor * sourceFactorᴴ * targetSupport = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [targetSupport, sourceFactor, Matrix.mul_apply, Matrix.vecMul_apply, dotProduct,
      Fin.sum_univ_two, Matrix.conjTranspose_apply]

-- Known answer: rates 2 and 5, the second jump is zero; the leakage is 2 · 1 = 2.
example : trace (targetSupport * gklsMultiChannel 0 ![2, 5] ![unitJump, 0]
    (sourceFactor * sourceFactorᴴ)) = 2 := by
  rw [complex_gkls_multi_leakage targetSupport 0 sourceFactor ![2, 5] ![unitJump, 0]
    targetSupport_idem targetSupport_herm source_left source_right]
  norm_num [Fin.sum_univ_two, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.conjTranspose_apply, targetSupport, sourceFactor, unitJump]

-- Zero-leakage criterion with P = Rinv = R = |0⟩⟨0|: the jump |0⟩ → |1⟩ leaks.
example : trace (targetSupport * gklsMultiChannel 0 ![1] ![unitJump]
    (sourceFactor * sourceFactorᴴ)) ≠ 0 := by
  have hRinv : sourceFactor * sourceFactor = sourceFactor := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [sourceFactor, Matrix.mul_apply, Fin.sum_univ_two]
  rw [Ne, complex_gkls_multi_leakage_zero_iff sourceFactor targetSupport 0 sourceFactor
    sourceFactor ![1] ![unitJump] targetSupport_idem targetSupport_herm source_left
    source_right (fun j => by fin_cases j; norm_num) hRinv hRinv]
  intro hAll
  have h := congrFun (congrFun (hAll 0 (by norm_num)) 1) 0
  norm_num [targetSupport, sourceFactor, unitJump, Matrix.mul_apply, Fin.sum_univ_two] at h

-- Nonnegativity holds for any nonnegative rates.
example (γ : Fin 2 → ℝ) (hγ : ∀ j, 0 ≤ γ j) (L : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) :
    0 ≤ trace (targetSupport * gklsMultiChannel 0 γ L (sourceFactor * sourceFactorᴴ)) :=
  complex_gkls_multi_leakage_nonneg targetSupport 0 sourceFactor γ L targetSupport_idem
    targetSupport_herm source_left source_right hγ

-- ==== appended: R-QI22-QI63-QA32 tests (Claude Opus 5.5 medium, 2026-12-25) ==== QA-32 finite time

private def groundProj : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
private def decayJump : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
private def leakyJump : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 0, 0]

-- Known answer: for amplitude damping `L = |0⟩⟨1|` with unit rate and `K = 0`,
-- `K_eff = −(i/2)|1⟩⟨1|`.
example : gklsEffHam (0 : Matrix (Fin 2) (Fin 2) ℂ) ![1] ![decayJump] =
    (-(Complex.I / 2)) • !![0, 0; 0, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [gklsEffHam, decayJump, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]

-- Non-vacuity: amplitude damping keeps the ground state `|0⟩⟨0|` supported in `P = |0⟩⟨0|`
-- for every time.
example (t : ℝ) :
    (1 - groundProj) * gklsEvolution 0 ![1] ![decayJump] t groundProj = 0 ∧
      gklsEvolution 0 ![1] ![decayJump] t groundProj * (1 - groundProj) = 0 := by
  have hIdem : groundProj * groundProj = groundProj := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [groundProj, Matrix.mul_apply, Fin.sum_univ_two]
  have hHerm : groundProjᴴ = groundProj := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [groundProj, Matrix.conjTranspose_apply]
  have hLeft : (1 - groundProj) * groundProj = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, hIdem, sub_self]
  have hRight : groundProj * (1 - groundProj) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, hIdem, sub_self]
  refine gkls_evolution_preserves_support groundProj 0 groundProj ![1] ![decayJump] hIdem hHerm
    (by simp) (fun j => ?_) ?_ hLeft hRight t
  · fin_cases j
    ext i k; fin_cases i <;> fin_cases k <;>
      simp [groundProj, decayJump, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  · ext i k; fin_cases i <;> fin_cases k <;>
      simp [gklsEffHam, groundProj, decayJump, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.one_apply, Matrix.conjTranspose_apply]

-- The effective-Hamiltonian condition cannot be dropped. `L = |0⟩(⟨0| + ⟨1|)` satisfies
-- `(1 − P) L P = 0` and `K = 0`, yet `(1 − P) K_eff P ≠ 0`, and the second-order Taylor
-- coefficient of the excited population, `⟨1|𝓛²(|0⟩⟨0|)|1⟩`, is `1/2`.
example : (1 - groundProj) * leakyJump * groundProj = 0 := by
  ext i k; fin_cases i <;> fin_cases k <;>
    simp [groundProj, leakyJump, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

example : (1 - groundProj) * gklsEffHam 0 ![1] ![leakyJump] * groundProj ≠ 0 := by
  intro h
  have h10 := congrFun (congrFun h 1) 0
  simp [gklsEffHam, groundProj, leakyJump, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.one_apply, Matrix.conjTranspose_apply] at h10

example : gklsMultiChannel 0 ![1] ![leakyJump]
    (gklsMultiChannel 0 ![1] ![leakyJump] groundProj) 1 1 = 1 / 2 := by
  have hH : leakyJumpᴴ = !![1, 0; 1, 0] := by
    ext i k; fin_cases i <;> fin_cases k <;> simp [leakyJump, Matrix.conjTranspose_apply]
  have h1 : gklsMultiChannel 0 ![1] ![leakyJump] groundProj = !![0, -1 / 2; -1 / 2, 0] := by
    simp only [gklsMultiChannel, Fin.sum_univ_one, Matrix.cons_val_zero, Complex.ofReal_one,
      one_smul, Matrix.zero_mul, Matrix.mul_zero, sub_zero, smul_zero, zero_add, hH]
    ext i k; fin_cases i <;> fin_cases k <;> simp [groundProj, leakyJump] <;> norm_num
  rw [h1]
  simp only [gklsMultiChannel, Fin.sum_univ_one, Matrix.cons_val_zero, Complex.ofReal_one,
    one_smul, Matrix.zero_mul, Matrix.mul_zero, sub_zero, smul_zero, zero_add, hH]
  simp [leakyJump]

-- Known answer for the evolution: at `t = 0` it is the identity.
example (K ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    gklsEvolution K ![1] ![decayJump] 0 ρ = ρ := by
  ext i j
  simp [gklsEvolution, NormedSpace.exp_zero]

-- Known answer: `𝓛(|0⟩⟨0|)` for the leaky jump has zero trace, computed entrywise.
example : trace (gklsMultiChannel 0 ![1] ![leakyJump] groundProj) = 0 := by
  have hH : leakyJumpᴴ = !![1, 0; 1, 0] := by
    ext i k; fin_cases i <;> fin_cases k <;> simp [leakyJump, Matrix.conjTranspose_apply]
  simp only [gklsMultiChannel, Fin.sum_univ_one, Matrix.cons_val_zero, Complex.ofReal_one,
    one_smul, Matrix.zero_mul, Matrix.mul_zero, sub_zero, smul_zero, zero_add, hH]
  simp [Matrix.trace, groundProj, leakyJump, Fin.sum_univ_two]
  norm_num

-- Known answer: under amplitude damping the evolved ground state has trace `1` at every time.
example (t : ℝ) : trace (gklsEvolution 0 ![1] ![decayJump] t groundProj) = 1 := by
  rw [gkls_evolution_trace]
  simp [Matrix.trace, groundProj, Fin.sum_univ_two]

-- Hermiticity preservation: the evolved ground state stays Hermitian.
example (t : ℝ) : (gklsEvolution 0 ![1] ![decayJump] t groundProj)ᴴ =
    gklsEvolution 0 ![1] ![decayJump] t groundProj := by
  have hHerm : groundProjᴴ = groundProj := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [groundProj, Matrix.conjTranspose_apply]
  rw [gkls_evolution_conjTranspose 0 ![1] ![decayJump] (by simp) t groundProj, hHerm]

-- BEGIN QA-32 finite-time invariance tests (Claude Opus 5.5 medium, 2026-12-25)

-- Witness: support |0⟩, jump |1⟩ → |0⟩ (into the support), diagonal Hamiltonian.
private def returnJump : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
private def diagK : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 2]

/-- All hypotheses hold together with a nonzero jump, and the stationary state `|0⟩⟨0|` solves
the master equation; the theorem then confirms it stays on the support. -/
example (t : ℝ) (ht : 0 ≤ t) :
    sourceFactor * (fun _ : ℝ => sourceFactor) t * sourceFactor =
      (fun _ : ℝ => sourceFactor) t := by
  have hGen : gklsMultiChannel diagK ![1] ![returnJump] sourceFactor = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [gklsMultiChannel, diagK, returnJump, sourceFactor, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.vecMul, dotProduct]
  refine complex_gkls_support_invariant sourceFactor targetSupport diagK ![1] ![returnJump]
    ?_ ?_ ?_ ?_ ?_ ?_ (fun _ : ℝ => sourceFactor) continuousOn_const ?_ ?_ t ht
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [sourceFactor, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [sourceFactor, Matrix.conjTranspose_apply]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [sourceFactor, targetSupport]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [diagK, Matrix.conjTranspose_apply]
  · intro j _
    fin_cases j
    ext i k; fin_cases i <;> fin_cases k <;>
      simp [targetSupport, returnJump, sourceFactor, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [targetSupport, returnJump, sourceFactor, diagK, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.conjTranspose_apply, Matrix.vecMul, dotProduct]
  · intro s _
    rw [hGen]
    let _ : NormedAddCommGroup (Matrix (Fin 2) (Fin 2) ℂ) := Matrix.normedAddCommGroup
    let _ : NormedSpace ℝ (Matrix (Fin 2) (Fin 2) ℂ) := Matrix.normedSpace
    exact hasDerivWithinAt_const _ _ _
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [sourceFactor, Matrix.mul_apply, Fin.sum_univ_two]
-- END QA-32 finite-time invariance tests
