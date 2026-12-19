import Coelestis.QuantumInformation.StabilizerSampling

/-!
# Preparing computational-basis stabilizer inputs (QI-25)

Generate any computational basis state from the zero state by one X gate for
each occupied coordinate. Implement X by HSSH using the simulator's supported
Clifford gates. The preparation takes at most four gates per qubit and can be
fed directly into the sequential Pauli simulation. Proof by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Matrix
namespace Coelestis.QuantumInformation

variable {n : ℕ}

def gkBitFlipCircuit (j : Fin n) : List (GkGate n) :=
  [.h j, .s j, .s j, .h j]

def gkBasisPrep (a : Fin n → Fin 2) : List (GkGate n) :=
  ((List.finRange n).filter (fun j => a j = 1)).flatMap gkBitFlipCircuit

private theorem gkSingle_mul_on_site (j : Fin n) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    gkSingle j A * gkSingle j B = gkSingle j (A * B) := by
  rw [gkSingle, gkSingle, gkSingle, gkTensor_mul]
  congr 1
  funext i
  by_cases h : i = j <;> simp [h, Function.update]

private theorem gkBitFlip_mat (j : Fin n) :
    gkCircuitMat (gkBitFlipCircuit j) = gkSingle j (gkSigma 1) := by
  simp only [gkBitFlipCircuit, gkCircuitMat, gkGateMat, one_mul, gkSingle_mul_on_site]
  congr 1
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hc : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast h
  have hn : (Real.sqrt 2 : ℂ) ≠ 0 := by positivity
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [gkHad, gkPhaseGate, gkSigma, Matrix.mul_apply, Fin.sum_univ_two,
      Complex.I_mul_I, ← pow_two, hc, hn] <;>
    field_simp <;> norm_num [hc, Complex.I_sq]

private theorem gkPrep_append (A B : List (GkGate n)) :
    gkCircuitMat (A ++ B) = gkCircuitMat B * gkCircuitMat A := by
  induction A with
  | nil => simp [gkCircuitMat]
  | cons g A ih => simp [gkCircuitMat, ih, mul_assoc]

private theorem gkFlip_apply (j : Fin n) (a : Fin n → Fin 2) :
    gkSingle j (gkSigma 1) * (Matrix.single a 0 1 : GkOp n) =
      Matrix.single (Function.update a j (1 - a j)) 0 1 := by
  ext u v
  by_cases hv : v = 0
  · subst v
    rw [Matrix.mul_single_apply_same, mul_one]
    change (∏ i, (Function.update (fun _ : Fin n => (1 : Matrix (Fin 2) (Fin 2) ℂ))
      j (gkSigma 1)) i (u i) (a i)) = _
    have he (i : Fin n) :
        (Function.update (fun _ : Fin n => (1 : Matrix (Fin 2) (Fin 2) ℂ))
          j (gkSigma 1)) i (u i) (a i) =
          if u i = Function.update a j (1 - a j) i then 1 else 0 := by
      by_cases hij : i = j
      · subst i
        simp only [Function.update_self]
        generalize u j = x
        generalize a j = y
        fin_cases x <;> fin_cases y <;> rfl
      · simp [Function.update_of_ne hij, Matrix.one_apply]
    simp_rw [he]
    rw [Finset.prod_ite_zero]
    have hiff : (∀ i, u i = Function.update a j (1 - a j) i) ↔
        Function.update a j (1 - a j) = u :=
      ⟨fun h => (funext h).symm, fun h i => congrFun h.symm i⟩
    simp [Matrix.single, hiff]
  · rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hv]
    exact (Matrix.single_apply_of_col_ne _ _ (fun h => hv h.symm) _).symm

private theorem gkPrep_from (S : List (Fin n)) (hS : S.Nodup) (a : Fin n → Fin 2)
    (ha : ∀ j ∈ S, a j = 0) :
    gkCircuitMat (S.flatMap gkBitFlipCircuit) * Matrix.single a 0 1 =
      Matrix.single (fun j => if j ∈ S then 1 else a j) 0 1 := by
  induction S generalizing a with
  | nil => simp [gkCircuitMat]
  | cons j S ih =>
    have h := List.nodup_cons.mp hS
    have hj := ha j (List.mem_cons_self)
    rw [List.flatMap_cons, gkPrep_append, mul_assoc, gkBitFlip_mat, gkFlip_apply, hj, sub_zero]
    rw [ih h.2 _ (by
      intro i hi
      have hij : i ≠ j := fun e => h.1 (e ▸ hi)
      rw [Function.update_of_ne hij]
      exact ha i (List.mem_cons_of_mem _ hi))]
    congr 1
    funext i
    by_cases hi : i = j
    · subst i; simp [h.1]
    · simp [List.mem_cons, hi]

/-- A computational basis stabilizer state has a preparation of length at most
four times the qubit count in the supported Clifford gates. -/
theorem gk_basis_preparation (a : Fin n → Fin 2) :
    gkCircuitMat (gkBasisPrep a) * gkZeroCol n = Matrix.single a 0 1 ∧
      (gkBasisPrep a).length ≤ 4 * n := by
  let S := (List.finRange n).filter (fun j => decide (a j = 1))
  have hS : S.Nodup := (List.nodup_finRange n).filter _
  have he : (fun j => if j ∈ S then (1 : Fin 2) else 0) = a := by
    funext j
    simp only [S, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
    generalize a j = b
    fin_cases b <;> rfl
  refine ⟨(gkPrep_from S hS 0 (by simp)).trans
    (congrArg (fun b => Matrix.single b 0 1) he), ?_⟩
  have hlen : (S.flatMap gkBitFlipCircuit).length = 4 * S.length := by
    induction S with
    | nil => rfl
    | cons j S ih => simp [gkBitFlipCircuit, Nat.mul_succ, ih]
  change (S.flatMap gkBitFlipCircuit).length ≤ _
  rw [hlen]
  apply Nat.mul_le_mul_left
  simpa [S] using List.length_filter_le (fun j => decide (a j = 1)) (List.finRange n)

/-- A computational basis input followed by a Clifford circuit has a sampler
with the preparation cost charged to its Pauli propagation bound. -/
theorem gk_basis_input_sampling (a : Fin n → Fin 2) (P : List (GkGate n))
    (xs : List (GkObs n × Bool)) :
    let C := gkDecoder (gkBasisPrep a ++ P)
    let r := gkRun C [] xs
    r.1.length = xs.length ∧
    r.2.2 ≤ xs.length * (9 * (4 * n + P.length) + 2 * xs.length * (n + 1)) ∧
    ∃ V : GkOp n, gkProjected xs r.1 (gkCircuitMat P * Matrix.single a 0 1) = V * gkZeroCol n ∧
      (∑ i, star (V i 0) * V i 0) = (gkPathWeight C [] xs 1 : ℂ) := by
  dsimp only
  obtain ⟨hlen, hcost, V, hV, hweight⟩ := gkPrepared_sampling (gkBasisPrep a ++ P) xs
  obtain ⟨ha, hb⟩ := gk_basis_preparation a
  rw [gkPrep_append, mul_assoc, ha] at hV
  refine ⟨hlen, hcost.trans ?_, V, hV, hweight⟩
  rw [List.length_append]
  gcongr

end Coelestis.QuantumInformation
