import Coelestis.AdvancedQuantum.ComplexGKLSLeakage

/-!
# QA-32 · Instantaneous leakage for several complex GKLS channels

Setting: finite matrices over `ℂ`, a coherent term `K`, finitely many jump matrices `L k` (rates
absorbed into them), a Hermitian projection `Q` and a state `R Rᴴ` supported off `Q`.

* `complex_gkls_multi_leakage`: the `Q`-trace of the generator is `∑ₖ tr((Q Lₖ R)(Q Lₖ R)ᴴ)`.
* `complex_gkls_multi_zero_leakage_iff`: it vanishes exactly when every `Q Lₖ R` is zero.
* `leakage_second_order`: with no jumps the first-order leakage is zero while the second-order one
  can be nonzero. The coherent term is therefore invisible to the instantaneous criterion.

Proof idea: apply the one-channel identity `complex_gkls_single_leakage` to each jump with `K = 0`
and to the coherent term with `L = 0`; a finite sum of nonnegative reals vanishes only termwise.

Catalogue id QA-32. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.AdvancedQuantum

open Matrix
open scoped Matrix ComplexOrder

/-- The GKLS generator with coherent term `K` and finitely many jumps `L k`. -/
noncomputable def gklsMultiChannel {n κ : Type*} [Fintype n] [Fintype κ]
    (K : Matrix n n ℂ) (L : κ → Matrix n n ℂ) (ρ : Matrix n n ℂ) : Matrix n n ℂ :=
  gklsSingleChannel K 0 ρ + ∑ k, gklsSingleChannel 0 (L k) ρ

/-- The generator written out: commutator plus the sum of the dissipators. -/
theorem gklsMultiChannel_eq {n κ : Type*} [Fintype n] [Fintype κ]
    (K : Matrix n n ℂ) (L : κ → Matrix n n ℂ) (ρ : Matrix n n ℂ) :
    gklsMultiChannel K L ρ = (-Complex.I) • (K * ρ - ρ * K) +
      ∑ k, (L k * ρ * (L k)ᴴ - (1 / 2 : ℂ) • ((L k)ᴴ * L k * ρ + ρ * ((L k)ᴴ * L k))) := by
  simp [gklsMultiChannel, gklsSingleChannel]

/-- **QA-32 · Leakage identity for several complex channels.** -/
theorem complex_gkls_multi_leakage {n κ : Type*} [Fintype n] [Fintype κ]
    (Q K : Matrix n n ℂ) (L : κ → Matrix n n ℂ) (R : Matrix n n ℂ)
    (hQ : Q * Q = Q) (hHerm : Qᴴ = Q) (hLeft : Q * (R * Rᴴ) = 0) (hRight : R * Rᴴ * Q = 0) :
    trace (Q * gklsMultiChannel K L (R * Rᴴ)) =
      ∑ k, trace ((Q * L k * R) * (Q * L k * R)ᴴ) := by
  have hCoherent := (complex_gkls_single_leakage Q K 0 R hQ hHerm hLeft hRight).1
  have hJump (k : κ) := (complex_gkls_single_leakage Q 0 (L k) R hQ hHerm hLeft hRight).1
  rw [gklsMultiChannel, Matrix.mul_add, trace_add, hCoherent, Finset.mul_sum, trace_sum]
  simp only [hJump, Matrix.mul_zero, Matrix.zero_mul, trace_zero, zero_add]

/-- **QA-32 · Zero instantaneous leakage.** The leakage vanishes if and only if no jump maps the
support vector matrix `R` into the range of `Q`. The coherent term does not enter. -/
theorem complex_gkls_multi_zero_leakage_iff {n κ : Type*} [Fintype n] [Fintype κ]
    (Q K : Matrix n n ℂ) (L : κ → Matrix n n ℂ) (R : Matrix n n ℂ)
    (hQ : Q * Q = Q) (hHerm : Qᴴ = Q) (hLeft : Q * (R * Rᴴ) = 0) (hRight : R * Rᴴ * Q = 0) :
    trace (Q * gklsMultiChannel K L (R * Rᴴ)) = 0 ↔ ∀ k, Q * L k * R = 0 := by
  rw [complex_gkls_multi_leakage Q K L R hQ hHerm hLeft hRight,
    Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
      (posSemidef_self_mul_conjTranspose (Q * L k * R)).trace_nonneg]
  simp only [Finset.mem_univ, true_imp_iff, trace_mul_conjTranspose_self_eq_zero_iff]

private theorem leakage_second_order_aux :
    let Q : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, 1]
    let K : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
    let L : Fin 0 → Matrix (Fin 2) (Fin 2) ℂ := fun _ => 0
    let ρ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
    trace (Q * gklsMultiChannel K L ρ) = 0 ∧
      trace (Q * gklsMultiChannel K L (gklsMultiChannel K L ρ)) = 2 := by
  intro Q K L ρ
  have hGen (M : Matrix (Fin 2) (Fin 2) ℂ) :
      gklsMultiChannel K L M = (-Complex.I) • (K * M - M * K) := by
    rw [gklsMultiChannel_eq]
    simp
  have hFirst : gklsMultiChannel K L ρ = !![0, Complex.I; -Complex.I, 0] := by
    rw [hGen]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [K, ρ, Matrix.mul_apply, Fin.sum_univ_two]
  constructor
  · rw [hFirst]
    simp [Q, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  · have hSecond : gklsMultiChannel K L (!![0, Complex.I; -Complex.I, 0]) = !![-2, 0; 0, 2] := by
      rw [hGen]
      ext i j
      fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
        norm_num [K, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hFirst, hSecond]
    simp [Q, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]

/-- **QA-32 · Zero instantaneous leakage does not give finite-time confinement.** For the swap
Hamiltonian on one qubit, no jumps and the state `|0⟩⟨0|`, the first derivative of the
excited population is zero and the second derivative is two. -/
theorem leakage_second_order :
    trace ((!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) *
        gklsMultiChannel !![0, 1; 1, 0] (fun _ : Fin 0 => 0) !![1, 0; 0, 0]) = 0 ∧
      trace ((!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) *
        gklsMultiChannel !![0, 1; 1, 0] (fun _ : Fin 0 => 0)
          (gklsMultiChannel !![0, 1; 1, 0] (fun _ : Fin 0 => 0) !![1, 0; 0, 0])) = 2 := by
  exact leakage_second_order_aux

end Coelestis.AdvancedQuantum
