import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# QD-13 · Wigner–Moyal dynamics on the one-qubit phase space

Use the four Wootters phase-point matrices on the two-by-two grid, with the first
coordinate labeling the Z-basis and the second labeling the X-basis. The Weyl symbol
is the trace pairing with a phase-point matrix, and the Wigner function of a state
is half its symbol. We check the correspondence by expanding the four terms, then
transport the von Neumann equation through the trace pairing. The star product is
defined by quantization, matrix multiplication, and taking the Weyl symbol.

The theorem is exact on this grid. Continuous phase space and the semiclassical limit
are outside this construction. See Wootters (1987), Ann. Phys. 176, 1–21.
-/

namespace Coelestis.QuantumDynamics

open scoped BigOperators

/-- The four-point grid for one qubit. -/
abbrev QubitPhasePoint := Fin 2 × Fin 2

/-- A complex Weyl symbol on the one-qubit grid. -/
abbrev QubitSymbol := QubitPhasePoint → ℂ

/-- The Wootters kernel (identity plus signed Pauli matrices, divided by two). -/
noncomputable def qubitPhaseKernel (u : QubitPhasePoint) : Matrix (Fin 2) (Fin 2) ℂ :=
  let q : ℂ := if u.1 = 0 then 1 else -1
  let p : ℂ := if u.2 = 0 then 1 else -1
  !![(1 + q) / 2, (p - q * p * Complex.I) / 2;
     (p + q * p * Complex.I) / 2, (1 - q) / 2]

/-- Weyl symbol obtained from the trace pairing with the phase-point kernel. -/
noncomputable def qubitWeylSymbol (A : Matrix (Fin 2) (Fin 2) ℂ) : QubitSymbol :=
  fun u => Matrix.trace (A * qubitPhaseKernel u)

/-- Discrete quantization by the four phase-point operators. -/
noncomputable def qubitWeylQuantize (f : QubitSymbol) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • ∑ q : Fin 2, ∑ p : Fin 2, f (q, p) • qubitPhaseKernel (q, p)

/-- For a density matrix this normalization makes the sum of the four weights one. -/
noncomputable def qubitWigner (ρ : Matrix (Fin 2) (Fin 2) ℂ) : QubitSymbol :=
  fun u => (1 / 2 : ℂ) * qubitWeylSymbol ρ u

/-- Product of symbols induced by the product of their quantizations. -/
noncomputable def qubitStarProduct (f g : QubitSymbol) : QubitSymbol :=
  qubitWeylSymbol (qubitWeylQuantize f * qubitWeylQuantize g)

/-- The star commutator divided by `i ℏ`. -/
noncomputable def qubitMoyalBracket (ℏ : ℝ) (f g : QubitSymbol) : QubitSymbol :=
  fun u => (Complex.I * (ℏ : ℂ))⁻¹ *
    (qubitStarProduct f g u - qubitStarProduct g f u)

private theorem qubitWeylSymbol_apply (A : Matrix (Fin 2) (Fin 2) ℂ) (u : QubitPhasePoint) :
    qubitWeylSymbol A u = A 0 0 * qubitPhaseKernel u 0 0 +
      A 0 1 * qubitPhaseKernel u 1 0 +
      (A 1 0 * qubitPhaseKernel u 0 1 + A 1 1 * qubitPhaseKernel u 1 1) := by
  simp [qubitWeylSymbol, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]

private theorem qubit_quantize_symbol (A : Matrix (Fin 2) (Fin 2) ℂ) :
    qubitWeylQuantize (qubitWeylSymbol A) = A := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qubitWeylQuantize, qubitWeylSymbol_apply, qubitPhaseKernel, Fin.sum_univ_two] <;>
    ring_nf <;> norm_num [pow_two, Complex.I_mul_I] <;> ring

private theorem qubit_symbol_quantize (f : QubitSymbol) :
    qubitWeylSymbol (qubitWeylQuantize f) = f := by
  funext u
  rcases u with ⟨q, p⟩
  fin_cases q <;> fin_cases p <;>
    simp [qubitWeylQuantize, qubitWeylSymbol_apply, qubitPhaseKernel, Fin.sum_univ_two] <;>
    ring_nf <;> norm_num [pow_two, Complex.I_mul_I] <;> ring

/-- Quantizing the normalized Wigner weights gives half of the density matrix. -/
theorem qubitWeylQuantize_wigner (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    qubitWeylQuantize (qubitWigner ρ) = (1 / 2 : ℂ) • ρ := by
  calc
    qubitWeylQuantize (qubitWigner ρ) = (1 / 2 : ℂ) • qubitWeylQuantize (qubitWeylSymbol ρ) := by
      simp only [qubitWeylQuantize, qubitWigner, Finset.smul_sum, smul_smul]
    _ = (1 / 2 : ℂ) • ρ := by rw [qubit_quantize_symbol]

/-- **QD-13.1.** Weyl quantization and the symbol map on the four-phase-point grid are inverse.
If the density curve obeys the matrix von Neumann equation at a given time, its Wigner weights
obey the Moyal equation at all four points at that time. The derivative identity is algebraic
and therefore extends to arbitrary complex matrix curves. -/
theorem qubit_weyl_moyal :
    Function.LeftInverse qubitWeylQuantize qubitWeylSymbol ∧
      Function.RightInverse qubitWeylQuantize qubitWeylSymbol ∧
      ∀ (ℏ : ℝ) (H : Matrix (Fin 2) (Fin 2) ℂ)
        (ρ : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (t : ℝ),
        ℏ ≠ 0 →
        (∀ i j, HasDerivAt (fun s => ρ s i j)
          (((Complex.I * (ℏ : ℂ))⁻¹ • (H * ρ t - ρ t * H)) i j) t) →
        HasDerivAt (fun s => qubitWigner (ρ s))
          (qubitMoyalBracket ℏ (qubitWeylSymbol H) (qubitWigner (ρ t))) t := by
  refine ⟨qubit_quantize_symbol, qubit_symbol_quantize, ?_⟩
  intro ℏ H ρ t _ hρ
  let dρ := (Complex.I * (ℏ : ℂ))⁻¹ • (H * ρ t - ρ t * H)
  apply hasDerivAt_pi.mpr
  intro u
  have hu : HasDerivAt (fun s => qubitWigner (ρ s) u) (qubitWigner dρ u) t := by
    simp only [qubitWigner, qubitWeylSymbol_apply]
    apply HasDerivAt.const_mul
    exact HasDerivAt.add
      (HasDerivAt.add ((hρ 0 0).mul_const _) ((hρ 0 1).mul_const _))
      (HasDerivAt.add ((hρ 1 0).mul_const _) ((hρ 1 1).mul_const _))
  convert hu using 1
  simp [dρ, qubitWigner, qubitMoyalBracket, qubitStarProduct, qubit_quantize_symbol,
    qubitWeylQuantize_wigner, qubitWeylSymbol, Matrix.sub_mul, Matrix.trace_smul,
    Matrix.trace_sub, mul_sub]
  ring

end Coelestis.QuantumDynamics
