import AsymptoticMagic.GeneralLowerBound
import Coelestis.QuantumInformation.QubitPauliSpectrumWitness

/-!
# Tensor-Pauli Welch equality for positive qubit count · QI-58

For a normalized pure state in the imported tensor-Pauli model the Welch
value is attained in exactly the one- and three-qubit cases. The familiar
Hoggar vector supplies the latter witness. Character orthogonality computes
its overlaps and the Welch excess identity turns their flatness into equality.
The existing gap for all other positive qubit counts remains quantitative.
-/

set_option autoImplicit false

namespace Coelestis.QuantumInformation

open AsymptoticMagic
open scoped BigOperators

/-- The Hoggar vector with its distinguished component at the zero string. -/
noncomputable def hoggarTensorPauliState : QState 3 :=
  ((Real.sqrt 12 : ℂ)⁻¹ : ℂ) • (fun x => 1 + if x = 0 then -2 + 2 * Complex.I else 0)

private noncomputable def hoggarShift : ℂ := -2 + 2 * Complex.I

private noncomputable def rawHoggar : QState 3 :=
  fun x => 1 + if x = 0 then hoggarShift else 0

private theorem sum_sign_single {n : ℕ} (a b : F2 n) (z : ℂ) :
    (∑ x : F2 n, (chi b x : ℂ) * (if x = a then z else 0)) = (chi b a : ℂ) * z := by
  classical
  rw [Finset.sum_eq_single a]
  · simp
  · intro x _ h
    simp [h]
  · simp

private theorem sum_sign_complex (b : F2 3) :
    (∑ x : F2 3, (chi b x : ℂ)) = if b = 0 then 8 else 0 := by
  classical
  calc
    _ = ((∑ x : F2 3, chi x b : ℤ) : ℂ) := by
      rw [Int.cast_sum]
      exact Finset.sum_congr rfl fun x _ => by rw [chi_comm b x]
    _ = _ := by rw [sum_chi]; split <;> norm_num

private theorem raw_hoggar_overlap (a b : F2 3) :
    innerProd rawHoggar (pauliApply (a, b) rawHoggar) =
      pauliPh (a, b) * ((if b = 0 then 8 else 0) + star hoggarShift +
        (chi b a : ℂ) * hoggarShift +
        (if a = 0 then star hoggarShift * hoggarShift else 0)) := by
  classical
  have hShift (x : F2 3) : x + a = 0 ↔ x = a := by
    constructor
    · intro hx
      calc
        x = (x + a) + a := (f2_add_cancel_right x a).symm
        _ = a := by rw [hx, zero_add]
    · intro hx
      rw [hx, f2_add_self]
  let z := hoggarShift
  have hStar (x : F2 3) : star (rawHoggar x) = 1 + if x = 0 then star z else 0 := by
    by_cases hx : x = 0 <;> simp [rawHoggar, z, hx]
  have hCross (x : F2 3) :
      (if x = 0 then star z else 0) * (if x = a then z else 0) =
        if x = 0 then (if a = 0 then star z * z else 0) else 0 := by
    by_cases hx : x = 0
    · subst x
      by_cases ha : a = 0 <;> simp [ha, eq_comm]
    · simp [hx]
  calc
    _ = pauliPh (a, b) * ∑ x : F2 3,
        ((chi b x : ℂ) + (chi b x : ℂ) * (if x = 0 then star z else 0) +
          (chi b x : ℂ) * (if x = a then z else 0) +
          (chi b x : ℂ) * (if x = 0 then (if a = 0 then star z * z else 0) else 0)) := by
      rw [Finset.mul_sum]
      unfold innerProd
      apply Finset.sum_congr rfl
      intro x _
      rw [hStar]
      change (1 + (if x = 0 then star z else 0)) *
        (pauliPh (a, b) * (chi b x : ℂ) * rawHoggar (x + a)) = _
      rw [show rawHoggar (x + a) = 1 + if x = a then z else 0 by simp [rawHoggar, hShift, z],
        ← hCross]
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, sum_sign_complex, sum_sign_single,
        chi_zero_right, Int.cast_one, one_mul, z]

private theorem raw_hoggar_norm : innerProd rawHoggar rawHoggar = 12 := by
  have h := raw_hoggar_overlap 0 0
  change innerProd rawHoggar (pauliApply 0 rawHoggar) = _ at h
  rw [pauliApply_zero] at h
  rw [h]
  apply Complex.ext <;>
    norm_num [pauliPh, hoggarShift, dot_zero_left, chi_zero_left, Complex.star_def,
      Complex.mul_re, Complex.mul_im]

private theorem raw_hoggar_overlap_norm {p : PauliIdx 3} (hp : p ≠ 0) :
    Complex.normSq (innerProd rawHoggar (pauliApply p rawHoggar)) = 16 := by
  obtain ⟨a, b⟩ := p
  rw [raw_hoggar_overlap, Complex.normSq_mul, pauliPh_normSq, one_mul]
  by_cases ha : a = 0
  · subst a
    have hb : b ≠ 0 := fun h => hp (Prod.ext rfl h)
    simp only [ite_eq_right hb, chi_zero_right, Int.cast_one, one_mul, zero_add]
    norm_num [hoggarShift, Complex.normSq_apply, Complex.star_def, Complex.mul_re, Complex.mul_im]
  · rw [ite_eq_right ha, add_zero]
    by_cases hb : b = 0
    · subst b
      simp only [chi_zero_left, Int.cast_one, one_mul]
      norm_num [hoggarShift, Complex.normSq_apply, Complex.star_def, Complex.mul_re, Complex.mul_im]
    · rw [ite_eq_right hb, zero_add]
      rcases chi_eq_one_or_neg_one b a with hs | hs <;>
        simp only [hs, Int.cast_one, Int.cast_neg, one_mul, neg_mul] <;>
        norm_num [hoggarShift, Complex.normSq_apply, Complex.star_def, Complex.mul_re, Complex.mul_im]

private theorem real_smul_inner {n : ℕ} (r : ℝ) (φ ψ : QState n) :
    innerProd ((r : ℂ) • φ) ((r : ℂ) • ψ) = (((r ^ 2 : ℝ) : ℂ) * innerProd φ ψ) := by
  rw [innerProd_smul_left, innerProd_smul_right, Complex.star_def, Complex.conj_ofReal,
    Complex.ofReal_pow]
  ring

/-- The normalized explicit three-qubit state has flat squared Pauli overlaps. -/
theorem pauli_hoggar_witness :
    IsUnitState hoggarTensorPauliState ∧
      ∀ p : PauliIdx 3, p ≠ 0 →
        Complex.normSq (innerProd hoggarTensorPauliState (pauliApply p hoggarTensorPauliState)) =
          1 / 9 := by
  let r : ℝ := (Real.sqrt 12)⁻¹
  have hr : r ^ 2 = 1 / 12 := by
    dsimp [r]
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hs : hoggarTensorPauliState = (r : ℂ) • rawHoggar := by
    unfold hoggarTensorPauliState r rawHoggar hoggarShift
    rw [Complex.ofReal_inv]
  constructor
  · rw [IsUnitState, hs, real_smul_inner, raw_hoggar_norm, hr]
    norm_num
  · intro p hp
    rw [hs, pauliApply_smul, real_smul_inner, hr, Complex.normSq_mul, Complex.normSq_ofReal,
      raw_hoggar_overlap_norm hp]
    norm_num

private def oneBit : F2 1 := eVec 0

private theorem one_bit_ne_zero : oneBit ≠ 0 := by
  intro h
  have hh := congrFun h (0 : Fin 1)
  simp [oneBit, eVec, Pi.single_apply] at hh

private theorem one_bit_cases (x : F2 1) : x = 0 ∨ x = oneBit := by
  rcases zmod2_cases (x 0) with h | h
  · left
    funext i
    fin_cases i
    exact h
  · right
    funext i
    fin_cases i
    simpa [oneBit, eVec, Pi.single_apply] using h

private theorem one_bit_sum (f : F2 1 → ℂ) : (∑ x, f x) = f 0 + f oneBit := by
  classical
  have hEnum : (Finset.univ : Finset (F2 1)) = {0, oneBit} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact one_bit_cases x
  rw [hEnum, Finset.sum_insert (by simpa using Ne.symm one_bit_ne_zero), Finset.sum_singleton]

private noncomputable def singleQubitState (a b c : ℝ) : QState 1 :=
  fun x => if x = 0 then (a : ℂ) else (b : ℂ) + (c : ℂ) * Complex.I

private theorem single_qubit_overlaps (a b c : ℝ) :
    let ψ := singleQubitState a b c
    innerProd ψ ψ = (((a ^ 2 + b ^ 2 + c ^ 2 : ℝ) : ℂ)) ∧
      innerProd ψ (pauliApply (oneBit, 0) ψ) = ((2 * a * b : ℝ) : ℂ) ∧
      innerProd ψ (pauliApply (oneBit, oneBit) ψ) = ((-(2 * a * c) : ℝ) : ℂ) ∧
      innerProd ψ (pauliApply (0, oneBit) ψ) = ((a ^ 2 - b ^ 2 - c ^ 2 : ℝ) : ℂ) := by
  have hDot : dot oneBit oneBit = 1 := by
    rw [show oneBit = eVec 0 from rfl, dot_eVec_left]
    simp [eVec]
  have hChi : chi oneBit oneBit = -1 := by simp [chi, hDot]
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    rw [innerProd, one_bit_sum] <;>
    apply Complex.ext <;>
    simp [singleQubitState, pauliApply, pauliPh, hDot, hChi, one_bit_ne_zero,
      dot_zero_right, dot_zero_left, chi_zero_right, chi_zero_left, f2_add_self,
      pow_two, Complex.mul_re, Complex.mul_im] <;> ring

private theorem single_qubit_flat :
    ∃ ψ : QState 1, IsUnitState ψ ∧
      ∀ p : PauliIdx 1, p ≠ 0 → Complex.normSq (innerProd ψ (pauliApply p ψ)) = 1 / 3 := by
  obtain ⟨a, b, c, hn, hx, hy, hz⟩ := qubit_equal_squared_pauli_witness
  obtain ⟨hN, hX, hY, hZ⟩ := single_qubit_overlaps a b c
  refine ⟨singleQubitState a b c, ?_, ?_⟩
  · rw [IsUnitState, hN, hn]
    norm_num
  · rintro ⟨u, v⟩ hp
    rcases one_bit_cases u with rfl | rfl <;> rcases one_bit_cases v with rfl | rfl
    · cases hp rfl
    · rw [hZ, Complex.normSq_ofReal, ← pow_two, hz]
    · rw [hX, Complex.normSq_ofReal, ← pow_two, hx]
    · rw [hY, Complex.normSq_ofReal, ← pow_two, neg_sq, hy]

private theorem moment_eq_of_flat {n : ℕ} {ψ : QState n} (hUnit : IsUnitState ψ)
    (hFlat : ∀ p : PauliIdx n, p ≠ 0 →
      Complex.normSq (innerProd ψ (pauliApply p ψ)) = 1 / ((2 : ℝ) ^ n + 1)) :
    pauliMoment4 n ψ = 2 * (2 : ℝ) ^ n / ((2 : ℝ) ^ n + 1) := by
  apply sub_eq_zero.mp
  have h := pauliMoment4_sub_welch hUnit
  dsimp only at h
  rw [h]
  apply Finset.sum_eq_zero
  intro p hp
  rw [← innerProd_pauliApply_self_normSq, hFlat p (Finset.ne_of_mem_erase hp), sub_self]
  norm_num

/-- Among positive numbers of qubits, the tensor-Pauli Welch value is attained
exactly for one or three qubits. -/
theorem tensor_pauli_welch_attainable_iff {n : ℕ} (hn : 0 < n) :
    (∃ ψ : QState n, IsUnitState ψ ∧
      pauliMoment4 n ψ = 2 * (2 : ℝ) ^ n / ((2 : ℝ) ^ n + 1)) ↔ n = 1 ∨ n = 3 := by
  constructor
  · rintro ⟨ψ, hUnit, hEq⟩
    by_contra h
    have hStrict := pauliMoment4_gt_welch (n := n) (by omega) hUnit
    exact hStrict.ne hEq.symm
  · rintro (rfl | rfl)
    · obtain ⟨ψ, hUnit, hFlat⟩ := single_qubit_flat
      refine ⟨ψ, hUnit, moment_eq_of_flat hUnit (fun p hp => ?_)⟩
      convert hFlat p hp using 1 <;> norm_num
    · refine ⟨hoggarTensorPauliState, pauli_hoggar_witness.1,
        moment_eq_of_flat pauli_hoggar_witness.1 (fun p hp => ?_)⟩
      convert pauli_hoggar_witness.2 p hp using 1 <;> norm_num

end Coelestis.QuantumInformation
