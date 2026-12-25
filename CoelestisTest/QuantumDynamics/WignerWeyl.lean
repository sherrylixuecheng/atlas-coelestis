import Coelestis.QuantumDynamics.WignerWeyl

/-!
# Tests for the Weyl correspondence and Moyal evolution of Wigner functions (QD-13)

* Known answers: McCoy's ordering of `xp` is `(PX + XP)/2` in any algebra; `x̂` multiplies by `x`.
* Non-vacuity: the swap identity applies to the Schwartz pair `(x̂, p̂)`; the Weyl
  correspondence holds for the symbol `xp` and `ħ = 1`; the evolution hypotheses hold for the
  zero solution of the Schrödinger equation with any polynomial potential.
-/

set_option autoImplicit false

namespace CoelestisTest.QuantumDynamics.WignerWeyl

open MeasureTheory SchwartzMap ComplexConjugate Filter Topology Coelestis.QuantumDynamics

/-- Known answer: the Weyl ordering of `xp` is the symmetrised product `(PX + XP)/2`. -/
example {A : Type*} [Ring A] [Algebra ℂ A] (X P : A) :
    ccrWeylMono X P 1 1 = (2 : ℂ)⁻¹ • (P * X + X * P) := by
  simp [ccrWeylMono, ccrWeylSum, Finset.sum_range_succ]

/-- Known answer: `x̂` acts by multiplication by `x`. -/
example (ψ : 𝓢(ℝ, ℂ)) : posOpS ψ 3 = 3 * ψ 3 := by
  rw [posOpS_apply]; norm_num

/-- Non-vacuity: the swap identity for the Schwartz-space pair `(x̂, p̂)`. -/
example (ħ : ℝ) (a b : ℕ) :
    ccrWeylMono posOpS (momOpS ħ) a b = ccrWeylMono (momOpS ħ) posOpS b a :=
  ccrWeylMono_eq_swap posOpS (momOpS ħ) (Complex.I * ħ) (posOpS_momOpS_commutator ħ) a b

/-- Non-vacuity: the Weyl correspondence for the symbol `xp` with `ħ = 1`, where
`Ŵ(xp) = (p̂x̂ + x̂p̂)/2`. -/
example (ψ : 𝓢(ℝ, ℂ)) :
    ∫ x : ℝ, ∫ p : ℝ, (x : ℂ) * p * wigner 1 ψ x p =
      ∫ x, conj (ψ x) * (((2 : ℂ)⁻¹ • (momOpS 1 * posOpS + posOpS * momOpS 1)) ψ) x := by
  have h := integral_symbol_mul_wigner 1 one_pos ψ (MvPolynomial.X 0 * MvPolynomial.X 1)
  have hW : ccrWeylQuant posOpS (momOpS 1) (MvPolynomial.X 0 * MvPolynomial.X 1) =
      (2 : ℂ)⁻¹ • (momOpS 1 * posOpS + posOpS * momOpS 1) := by
    rw [show (MvPolynomial.X 0 * MvPolynomial.X 1 : PhaseSym) =
        MvPolynomial.basisMonomials (Fin 2) ℂ (Finsupp.single 0 1 + Finsupp.single 1 1) by
      simp [MvPolynomial.X], ccrWeylQuant, Module.Basis.constr_basis]
    simp [ccrWeylMono, ccrWeylSum, Finset.sum_range_succ]
  simpa [hW] using h

/-- Non-vacuity: the zero solution satisfies the hypotheses of `moyal_evolution_wigner`. -/
example (V : Polynomial ℝ) (t x p : ℝ) :
    HasDerivAt (fun s => wigner 1 ((fun _ : ℝ => (0 : 𝓢(ℝ, ℂ))) s) x p)
      (-((p / 1 : ℝ) : ℂ) * deriv (fun x' => wigner 1 (0 : 𝓢(ℝ, ℂ)) x' p) x +
        ∑ j ∈ Finset.range (V.natDegree + 1),
          (((Polynomial.hasseDeriv (2 * j + 1) V).eval x * (-((1 : ℝ) ^ 2 / 4)) ^ j : ℝ) : ℂ) *
            iteratedDeriv (2 * j + 1) (fun p' => wigner 1 (0 : 𝓢(ℝ, ℂ)) x p') p) t :=
  moyal_evolution_wigner 1 1 one_pos one_ne_zero V (fun _ => 0) (fun _ => 0) t
    (by simp) (by simp) x p

end CoelestisTest.QuantumDynamics.WignerWeyl
