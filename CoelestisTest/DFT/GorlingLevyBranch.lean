import Coelestis.DFT.GorlingLevyBranch

/-! # Görling–Levy coefficients from a branch: witness and known answer (DF-19.4–DF-19.6)

Two Kohn–Sham levels `e = (0, 1)`, reference `g = 0`, a diagonal interaction
`W = diag(2, 3)` and `U = C = 0`. The constant state `ψ(λ) = (1, 0)` with energy `E(λ) = 2λ` is an
exact intermediate-normalized eigenpair branch of `diag e + λW`, so every hypothesis of
DF-19.5 holds together, with `E'(0) = 2`. Known answer: `Re E'(0) + Re U_gg = Re W_gg = 2`. -/

set_option autoImplicit false

namespace CoelestisTest.DFT

open Coelestis.DFT

/-- Witness: the hypotheses of `gorlingLevy_exchange_of_branch` hold together. -/
example : ((fun _ : ℝ => (2 : ℂ)) 0).re + ((0 : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re =
    ((!![2, 0; 0, 3] : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re :=
  gorlingLevy_exchange_of_branch ![0, 1] !![2, 0; 0, 3] 0 0 0
    (fun _ => ![1, 0]) (fun _ => 0) 0 (fun μ => 2 * (μ : ℂ)) (fun _ => 2) 0
    (Filter.Eventually.of_forall fun μ i => by
      fin_cases i <;> simp [Fin.sum_univ_two] <;> ring)
    (Filter.Eventually.of_forall fun μ => by simp)
    (fun i => by fin_cases i <;> simp)
    (by simp)
    (Filter.Eventually.of_forall fun μ i => hasDerivAt_const μ _)
    (Filter.Eventually.of_forall fun μ => by
      simpa using ((hasDerivAt_id' μ).ofReal_comp).const_mul (2 : ℂ))
    (fun i => hasDerivAt_const 0 _)
    (hasDerivAt_const 0 (2 : ℂ))

/-- Known answer: the reference diagonal element of the interaction is `W_gg = 2`. -/
example : ((!![2, 0; 0, 3] : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re = 2 := by
  simp

end CoelestisTest.DFT
