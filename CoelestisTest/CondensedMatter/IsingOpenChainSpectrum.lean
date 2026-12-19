import Coelestis.CondensedMatter.IsingOpenChainSpectrum

/-! CD-24 · The rank-deficient one-site chain has zero energy with multiplicity two. -/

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

end Coelestis.CondensedMatter
