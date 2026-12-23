import Coelestis.CondensedMatter.IsingOpenChainSpectrum

/-! # CD-23 tests

* A two-site open chain with fields `h = (1, 2)`, coupling `J = 3` on the bond `0 → 1`: the
  nearest-neighbour hypothesis is checked by `decide` and both headline theorems are applied.
  The coefficient matrix is checked entrywise against `[[-1, 0], [3, -2]]`.
* The original rank-deficient one-site chain (zero energy with multiplicity two) is kept. -/

set_option autoImplicit false
open Fermionic Matrix

namespace Coelestis.CondensedMatter

example :
    (0 : Matrix (FockIndex 1) (FockIndex 1) ℂ).charpoly = Polynomial.X ^ 2 := by
  let noBond : Fin (1 - 1) → Fin 1 := fun b => Fin.elim0 b
  have h := (ising_open_chain_spectrum (n := 1) (fun _ => 0) (fun _ => 0)
    noBond noBond (fun b => Fin.elim0 b) 0).2
  have hA : isingOpenChainCoefficients (n := 1) (fun _ => 0) (fun _ => 0) noBond noBond = 0 := by
    ext i k
    simp [isingOpenChainCoefficients]
  simp only [hA, map_zero, LinearMap.singularValues_zero, Finsupp.zero_apply,
    Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, Polynomial.C_0, sub_zero,
    zero_smul, add_zero] at h
  simpa [Fintype.card_fun, Finset.prod_const] using h

/-- Headline spectrum theorem for the two-site chain, every hypothesis discharged. -/
example (E : ℂ) :=
  ising_open_chain_spectrum (n := 2) ![1, 2] ![3] ![0] ![1] (by decide) E

/-- Headline factorization theorem on the same coefficient matrix. -/
example :=
  ising_real_coefficient_factorization (isingOpenChainCoefficients (n := 2) ![1, 2] ![3] ![0] ![1])

/-- Known answers: the coefficient matrix is `[[-1, 0], [3, -2]]`. -/
example : isingOpenChainCoefficients (n := 2) ![1, 2] ![3] ![0] ![1] 0 0 = -1 := by
  simp [isingOpenChainCoefficients]

example : isingOpenChainCoefficients (n := 2) ![1, 2] ![3] ![0] ![1] 1 1 = -2 := by
  simp [isingOpenChainCoefficients]

example : isingOpenChainCoefficients (n := 2) ![1, 2] ![3] ![0] ![1] 1 0 = 3 := by
  simp [isingOpenChainCoefficients]

example : isingOpenChainCoefficients (n := 2) ![1, 2] ![3] ![0] ![1] 0 1 = 0 := by
  simp [isingOpenChainCoefficients]

end Coelestis.CondensedMatter
