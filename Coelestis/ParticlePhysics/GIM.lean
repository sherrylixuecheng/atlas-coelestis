import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# PP-11 · GIM mechanism: no tree-level flavour-changing neutral currents (proof)

Proofs of the statements in `CoelestisStatements/ParticlePhysics/GIM.lean`, under the same names.
Catalogue id PP-11.

**Proof sketch.** The neutral current is `star (V d) ⬝ᵥ (V d)`; moving `V` across the dot product
with `star (V d) = star d ᵥ* Vᴴ` gives `star d ⬝ᵥ ((Vᴴ V) d)`. Unitarity in Mathlib's form
`star V * V = 1` is exactly `Vᴴ V = 1`, so every off-diagonal coefficient vanishes and the current
is `Σⱼ d̄ⱼ dⱼ`. The Cabibbo rotation is unitary by `cos² θ + sin² θ = 1`. For the single row,
`(vᴴ v)₀₁ = cos θ · sin θ = sin (2θ) / 2`, which vanishes exactly when `2θ = kπ`, i.e.
`θ = k π / 2`.
-/

namespace Coelestis.ParticlePhysics

open Matrix

/-- The flavour part of the neutral-current bilinear `Σᵢ d̄′ᵢ d′ᵢ` for weak eigenstates
`d′ = V d`, evaluated on mass-basis amplitudes `d`. -/
def neutralCurrent {m n : ℕ} (V : Matrix (Fin m) (Fin n) ℂ) (d : Fin n → ℂ) : ℂ :=
  ∑ i, star ((V *ᵥ d) i) * (V *ᵥ d) i

/-- The coefficient matrix `Vᴴ V` of the neutral current in the mass basis. -/
def ncCoeff {m n : ℕ} (V : Matrix (Fin m) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Vᴴ * V

/-- The two-flavour Cabibbo rotation `[[cos θ, sin θ], [−sin θ, cos θ]]`, rows `(d′, s′)`. -/
noncomputable def cabibboMatrix (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.cos θ : ℂ), (Real.sin θ : ℂ); -(Real.sin θ : ℂ), (Real.cos θ : ℂ)]

/-- The single Cabibbo-rotated state `d_C = cos θ d + sin θ s` (the pre-GIM neutral current). -/
noncomputable def cabibboRow (θ : ℝ) : Matrix (Fin 1) (Fin 2) ℂ :=
  !![(Real.cos θ : ℂ), (Real.sin θ : ℂ)]

/-- `ncCoeff V` is the coefficient matrix of the neutral current in the mass basis:
`Σᵢ d̄′ᵢ d′ᵢ = d̄ · (Vᴴ V) d`. -/
theorem neutralCurrent_eq_coeff {m n : ℕ} (V : Matrix (Fin m) (Fin n) ℂ) (d : Fin n → ℂ) :
    neutralCurrent V d = star d ⬝ᵥ (ncCoeff V *ᵥ d) := by
  have hdot : neutralCurrent V d = star (V *ᵥ d) ⬝ᵥ (V *ᵥ d) := rfl
  rw [hdot, star_mulVec, ← dotProduct_mulVec, ncCoeff, mulVec_mulVec]

/-- **GIM.** For a unitary mixing of `n` generations the coefficient matrix is the identity. -/
theorem ncCoeff_eq_one {n : ℕ} (V : Matrix (Fin n) (Fin n) ℂ)
    (hUnitary : V ∈ Matrix.unitaryGroup (Fin n) ℂ) : ncCoeff V = 1 :=
  (Matrix.mem_unitaryGroup_iff').mp hUnitary

/-- **GIM, no FCNC.** For a unitary mixing every flavour-changing coefficient vanishes. -/
theorem ncCoeff_offDiag_eq_zero {n : ℕ} (V : Matrix (Fin n) (Fin n) ℂ)
    (hUnitary : V ∈ Matrix.unitaryGroup (Fin n) ℂ) {j k : Fin n} (hjk : j ≠ k) :
    ncCoeff V j k = 0 := by
  rw [ncCoeff_eq_one V hUnitary, one_apply_ne hjk]

/-- **GIM, flavour-diagonal current.** For a unitary mixing the neutral current equals
`Σⱼ d̄ⱼ dⱼ` in the mass basis. -/
theorem neutralCurrent_eq_diag {n : ℕ} (V : Matrix (Fin n) (Fin n) ℂ)
    (hUnitary : V ∈ Matrix.unitaryGroup (Fin n) ℂ) (d : Fin n → ℂ) :
    neutralCurrent V d = ∑ j, star (d j) * d j := by
  rw [neutralCurrent_eq_coeff, ncCoeff_eq_one V hUnitary, one_mulVec]
  rfl

/-- The Cabibbo rotation is unitary. -/
theorem cabibboMatrix_mem_unitaryGroup (θ : ℝ) :
    cabibboMatrix θ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  have hpyth : (Real.cos θ : ℂ) * Real.cos θ + Real.sin θ * Real.sin θ = 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
    simp [← sq, Real.cos_sq_add_sin_sq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cabibboMatrix, Matrix.mul_apply, Fin.sum_univ_two, star_eq_conjTranspose,
      -Complex.ofReal_cos, -Complex.ofReal_sin, Complex.conj_ofReal] <;>
    first | linear_combination hpyth | ring

/-- **GIM, two flavours.** With both Cabibbo-rotated states in the current, the `d̄ s`
coefficient vanishes for every angle. -/
theorem ncCoeff_cabibboMatrix (θ : ℝ) : ncCoeff (cabibboMatrix θ) = 1 :=
  ncCoeff_eq_one _ (cabibboMatrix_mem_unitaryGroup θ)

/-- **Pre-GIM.** With only `d_C` in the current, the `d̄ s` coefficient is `sin θ cos θ`. -/
theorem ncCoeff_cabibboRow_offDiag (θ : ℝ) :
    ncCoeff (cabibboRow θ) 0 1 = (Real.sin θ * Real.cos θ : ℝ) := by
  simp [ncCoeff, cabibboRow, Matrix.mul_apply, -Complex.ofReal_cos, -Complex.ofReal_sin,
    Complex.conj_ofReal, mul_comm]

/-- **Pre-GIM FCNC.** The `d̄ s` coefficient of the single-state current is nonzero exactly when
`θ` is not an integer multiple of `π / 2`. -/
theorem ncCoeff_cabibboRow_offDiag_ne_zero_iff (θ : ℝ) :
    ncCoeff (cabibboRow θ) 0 1 ≠ 0 ↔ ∀ k : ℤ, θ ≠ k * (Real.pi / 2) := by
  rw [ncCoeff_cabibboRow_offDiag, Ne, Complex.ofReal_eq_zero]
  have hdouble : Real.sin θ * Real.cos θ = Real.sin (2 * θ) / 2 := by
    rw [Real.sin_two_mul]; ring
  rw [hdouble, div_eq_zero_iff, Real.sin_eq_zero_iff]
  simp only [OfNat.ofNat_ne_zero, or_false, not_exists]
  refine forall_congr' fun k => not_congr ?_
  constructor
  · intro hk; linarith
  · intro hk; rw [hk]; ring

end Coelestis.ParticlePhysics
