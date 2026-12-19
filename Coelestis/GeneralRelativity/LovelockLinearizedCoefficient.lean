import Mathlib

/-!
# GR-15 · Determining the Einstein coefficient on conformal metric jets

A linear candidate in the Ricci and scalar-metric span in dimension four
must be divergence-free on conformal perturbations. For h = 2φδ, its
linearized Ricci derivative is −2 times the symmetric third derivative
of φ, minus the trace gradient times δ. Contracting gives the factor
−3 for divergence of Ricci and −6 for the scalar gradient. Testing a
single cubic conformal jet enforces the Einstein ratio. Deriving the
Ricci/scalar span for all natural tensors and the nonlinear classification
remain separate.
-/

set_option autoImplicit false

namespace Coelestis.GeneralRelativity

/-- A component of the divergence of the conformally linearized candidate. -/
noncomputable def lovelockConformalDivergence (a b : ℝ)
    (T : Fin 4 → Fin 4 → Fin 4 → ℝ) (j : Fin 4) : ℝ :=
  ∑ i : Fin 4, (
    a * (-2 * T i i j - (if i = j then ∑ k : Fin 4, T i k k else 0)) +
      b * (if i = j then -6 * (∑ k : Fin 4, T i k k) else 0))
/-- A cubic in coordinate zero tests the scalar-metric coefficient. -/
theorem lovelock_linearized_einstein_ratio (a b : ℝ)
    (hDiv : ∀ T : Fin 4 → Fin 4 → Fin 4 → ℝ,
      (∀ i j k, T i j k = T j i k ∧ T i j k = T i k j) →
        lovelockConformalDivergence a b T 0 = 0) :
    b = -a / 2 := by
  let T : Fin 4 → Fin 4 → Fin 4 → ℝ :=
    fun i j k => if i = 0 ∧ j = 0 ∧ k = 0 then 1 else 0
  have hSym : ∀ i j k, T i j k = T j i k ∧ T i j k = T i k j := by
    intro i j k
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> by_cases hk : k = 0 <;>
      simp [T, hi, hj, hk]
  have h := hDiv T hSym
  norm_num [lovelockConformalDivergence, T, Fin.sum_univ_four] at h
  have hCard : (Finset.univ.filter (fun x : Fin 4 => x = 0)).card = 1 := by decide
  rw [hCard] at h
  norm_num at h
  linarith

end Coelestis.GeneralRelativity
