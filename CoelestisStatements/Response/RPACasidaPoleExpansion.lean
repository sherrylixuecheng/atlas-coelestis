import CoelestisStatements.Response.RPADrivenPolarizability

/-!
# RS-09 · Spectral mode sum and residues of the real Casida response

For positive-definite supplied real RPA blocks, the weighted Casida
resolvent has a finite spectral mode sum away from its eigenvalues.
At a real mode energy, multiplication by μ − λ and passage to the
punctured limit gives the aggregate squared drive weight of all modes
at that energy. The result includes repeated eigenvalues.

The proof diagonalizes the real Casida matrix and takes scalar limits of
the finite sum. The spectral variable λ equals the square of the real
driving frequency when used with the preceding driven RPA equations.
-/

set_option autoImplicit false

open Filter Matrix
open scoped MatrixOrder Topology

namespace Coelestis.Response

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The weighted Casida resolvent, used at spectral parameters where its
shifted matrix is invertible. The matrix inverse supplies a totalized value. -/
noncomputable def rpaCasidaSpectralResponse (A B : Matrix m m ℝ) (b : m → ℝ) (shift : ℝ) : ℝ :=
  let c := CFC.sqrt (A - B) *ᵥ b
  4 * (c ⬝ᵥ ((QM.ManyBody.casidaMatrix A B - shift • (1 : Matrix m m ℝ))⁻¹ *ᵥ c))

/-- Away from all Casida eigenvalues the actual shifted inverse exists and
the response equals the weighted finite mode sum. -/
theorem rpaCasidaSpectralResponse_eq_mode_sum
    (A B : Matrix m m ℝ) (b : m → ℝ) (shift : ℝ)
    (hP : (A + B).PosDef) (hS : (A - B).PosDef) :
    let C := QM.ManyBody.casidaMatrix A B
    let hC := (QM.ManyBody.casidaMatrix_posDef hP hS).isHermitian
    let U : Matrix m m ℝ := hC.eigenvectorUnitary
    let w := Uᵀ *ᵥ (CFC.sqrt (A - B) *ᵥ b)
    (∀ i, hC.eigenvalues i ≠ shift) →
      IsUnit (C - shift • (1 : Matrix m m ℝ)) ∧
        rpaCasidaSpectralResponse A B b shift = 4 * ∑ i, (w i) ^ 2 / (hC.eigenvalues i - shift) := by
  sorry

/-- The punctured spectral residue is the total squared drive weight in
the whole eigenspace at μ, in the sign convention μ − λ. -/
theorem rpaCasidaSpectralResponse_residue
    (A B : Matrix m m ℝ) (b : m → ℝ) (μ : ℝ)
    (hP : (A + B).PosDef) (hS : (A - B).PosDef) :
    let hC := (QM.ManyBody.casidaMatrix_posDef hP hS).isHermitian
    let U : Matrix m m ℝ := hC.eigenvectorUnitary
    let w := Uᵀ *ᵥ (CFC.sqrt (A - B) *ᵥ b)
    Tendsto (fun shift => (μ - shift) * rpaCasidaSpectralResponse A B b shift)
      (𝓝[≠] μ) (𝓝 (4 * ∑ i, if hC.eigenvalues i = μ then (w i) ^ 2 else 0)) := by
  sorry

end Coelestis.Response
