import Coelestis.QuantumInformation.DiagonalRelativeEntropyBoundary

open Coelestis.QuantumInformation

example : diagonalRelativeTerm 0 0 = 0 := by simp [diagonalRelativeTerm]
example : diagonalRelativeTerm 1 1 = 0 := by simp [diagonalRelativeTerm]

example (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    diagonalRelativeTerm ((1 - t) * 0 + t * 0) ((1 - t) * 0 + t * 0) ≤
      (1 - t) * diagonalRelativeTerm 0 0 + t * diagonalRelativeTerm 0 0 :=
  diagonal_relative_term_joint_convex (by norm_num) (by norm_num) ht ht'
    (Or.inr ⟨rfl, rfl, rfl, rfl⟩)

example : diagonalRelativeTerm ((1 - (1 / 2 : ℝ)) * 1 + 1 / 2 * 2)
      ((1 - (1 / 2 : ℝ)) * 1 + 1 / 2 * 2) ≤
    (1 - (1 / 2 : ℝ)) * diagonalRelativeTerm 1 1 + 1 / 2 * diagonalRelativeTerm 2 2 :=
  diagonal_relative_term_joint_convex (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Or.inl ⟨by norm_num, by norm_num⟩)

-- ==== appended: R-QI01-18-19-56 (Claude Opus 5.5 medium, 2026-12-25) ====

open scoped InnerProductSpace RealInnerProductSpace

/-- An equal split of a single pair is a mixture of that pair. -/
private theorem half_split (X : HermitianMat (Fin 2) ℂ) :
    X = ∑ i : Fin 2, (fun _ : Fin 2 => (1 / 2 : ℝ)) i • (fun _ : Fin 2 => X) i := by
  simp only [Fin.sum_univ_two, ← add_smul]
  norm_num

/-- Witness: the hypotheses hold for every pair of qubit states, including rank-deficient pure
states and pairs with `𝐃 = ⊤`, e.g. `ρ = |0⟩⟨0|`, `σ = |1⟩⟨1|`. -/
example (ρ σ : MState (Fin 2)) :
    𝐃(ρ‖σ) ≤ ∑ i : Fin 2, ENNReal.ofReal ((fun _ : Fin 2 => (1 / 2 : ℝ)) i) *
      𝐃((fun _ : Fin 2 => ρ) i‖(fun _ : Fin 2 => σ) i) :=
  qRelativeEnt_jointly_convex (fun _ => ρ) (fun _ => σ) (fun _ => 1 / 2)
    (fun _ => by norm_num) (by norm_num [Fin.sum_univ_two]) ρ σ (half_split ρ.M) (half_split σ.M)

example : 𝐃(MState.pure (Ket.basis (0 : Fin 2))‖MState.pure (Ket.basis (1 : Fin 2))) ≤
    ∑ i : Fin 2, ENNReal.ofReal ((fun _ : Fin 2 => (1 / 2 : ℝ)) i) *
      𝐃((fun _ : Fin 2 => MState.pure (Ket.basis (0 : Fin 2))) i‖
        (fun _ : Fin 2 => MState.pure (Ket.basis (1 : Fin 2))) i) :=
  qRelativeEnt_jointly_convex _ _ (fun _ => 1 / 2) (fun _ => by norm_num)
    (by norm_num [Fin.sum_univ_two]) _ _ (half_split _) (half_split _)

/-- Known answer through the bridge: `D(X‖X) = 0` on both sides. -/
example (X : HermitianMat (Fin 2) ℂ) :
    ContinuousLinearMap.quantumRelativeEntropy
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) X.mat)
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) X.mat) = 0 := by
  rw [← inner_log_sub_log_eq_quantumRelativeEntropy, sub_self, inner_zero_right]
