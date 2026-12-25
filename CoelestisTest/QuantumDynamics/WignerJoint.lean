import Coelestis.QuantumDynamics.WignerJoint

/-!
# Tests for joint integrability of phase-space averages (QD-13)

* Known answer: for the constant symbol `1`, `∫_{ℝ²} W = ⟨ψ, ψ⟩` (the total phase-space mass is
  the squared norm), and this agrees with integrating the position marginal.
* Non-vacuity: the symbol `xp` with `ħ = 1` satisfies the hypotheses for any Schwartz state, and
  the joint integral equals both iterated integrals.
-/

set_option autoImplicit false

namespace CoelestisTest.QuantumDynamics.WignerJoint

open MeasureTheory SchwartzMap ComplexConjugate Coelestis.QuantumDynamics

/-- Known answer: the total phase-space integral of `W` is `⟨ψ, ψ⟩`. -/
example (ψ : 𝓢(ℝ, ℂ)) :
    ∫ z : ℝ × ℝ, MvPolynomial.eval ![(z.1 : ℂ), (z.2 : ℂ)] (1 : PhaseSym) * wigner 1 ψ z.1 z.2 =
      ∫ x, conj (ψ x) * ψ x := by
  rw [integral_prod_symbol_mul_wigner 1 one_pos ψ]
  have hOne : ccrWeylQuant posOpS (momOpS 1) (1 : PhaseSym) = 1 := by
    rw [show (1 : PhaseSym) = MvPolynomial.basisMonomials (Fin 2) ℂ 0 by simp, ccrWeylQuant,
      Module.Basis.constr_basis]
    simp [ccrWeylMono, ccrWeylSum]
  rw [hOne]
  rfl

/-- Known answer: the same total mass from the position marginal `∫ W dp = |ψ(x)|²`. -/
example (ψ : 𝓢(ℝ, ℂ)) :
    ∫ z : ℝ × ℝ, MvPolynomial.eval ![(z.1 : ℂ), (z.2 : ℂ)] (1 : PhaseSym) * wigner 1 ψ z.1 z.2 =
      ∫ x, ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
  rw [(integral_symbol_mul_wigner_prod 1 one_pos ψ 1).1]
  simp_rw [map_one, one_mul, integral_wigner_momentum 1 one_pos ψ]

/-- Non-vacuity: `x p W` is integrable on `ℝ²` and Fubini applies in both orders. -/
example (ψ : 𝓢(ℝ, ℂ)) :
    Integrable (fun z : ℝ × ℝ => (z.1 : ℂ) * z.2 * wigner 1 ψ z.1 z.2) ∧
      ∫ x : ℝ, ∫ p : ℝ, (x : ℂ) * p * wigner 1 ψ x p =
        ∫ p : ℝ, ∫ x : ℝ, (x : ℂ) * p * wigner 1 ψ x p := by
  have hI := integrable_symbol_mul_wigner 1 one_pos ψ (MvPolynomial.X 0 * MvPolynomial.X 1)
  have hJ := integral_symbol_mul_wigner_prod 1 one_pos ψ (MvPolynomial.X 0 * MvPolynomial.X 1)
  simp only [map_mul, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at hI hJ
  exact ⟨hI, hJ.1.symm.trans hJ.2⟩

end CoelestisTest.QuantumDynamics.WignerJoint
