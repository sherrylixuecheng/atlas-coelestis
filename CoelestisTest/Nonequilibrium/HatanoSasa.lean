import Coelestis.Nonequilibrium.HatanoSasa
import Mathlib.Data.Fintype.Fin

/-! NE-20 · Two-state protocol that changes its stationary law. -/

open scoped BigOperators

namespace CoelestisTest.Nonequilibrium

open Coelestis.Nonequilibrium

private noncomputable def law (n : ℕ) (i : Fin 2) : ℝ :=
  if n = 0 then 1 / 2 else if i = 0 then 1 / 4 else 3 / 4

private noncomputable def kernel (n : ℕ) (_ : Fin 2) (j : Fin 2) : ℝ := law (n + 1) j

private theorem law_pos (n : ℕ) (i : Fin 2) : 0 < law n i := by
  unfold law
  split_ifs <;> norm_num

private theorem law_mass (n : ℕ) : ∑ j, law n j = 1 := by
  by_cases h : n = 0 <;> norm_num [Fin.sum_univ_two, law, h]

private theorem kernel_stationary (n : ℕ) (j : Fin 2) :
    ∑ i, law (n + 1) i * kernel n i j = law (n + 1) j := by
  simp only [kernel, ← Finset.sum_mul, law_mass, one_mul]

example (n : ℕ) : ∑ j, hatanoSasaEndpoint law kernel n j = 1 :=
  hatanoSasa_exponential_average_eq_one law kernel law_pos law_mass
    (fun n _ j => (law_pos (n + 1) j).le) (fun n _ => law_mass (n + 1))
    kernel_stationary n

example : hatanoSasaEndpoint law kernel 1 (0 : Fin 2) = 1 / 4 := by
  rw [hatanoSasa_endpoint_eq_stationary law kernel law_pos kernel_stationary]
  norm_num [law]

end CoelestisTest.Nonequilibrium
