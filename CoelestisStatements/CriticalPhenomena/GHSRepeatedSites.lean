import CoelestisStatements.CriticalPhenomena.GriffithsInequalities

/-!
# Finite Ising third Ursell functions with repeated sites (CP-42)

Use the finite Boolean-spin Gibbs ensemble of CP-12 with dimensionless couplings.
When two arguments coincide, the squared spin is one, so
`u₃(i,i,k) = −2 ⟨σᵢ⟩ Cov(σᵢ,σₖ)`.
Nonnegative subset couplings make both factors nonnegative by GKS-I and GKS-II.
This includes ferromagnetic pair couplings and nonnegative site fields. The
three-distinct-site inequality and general field concavity remain open here.
-/

set_option autoImplicit false

open scoped BigOperators

namespace Coelestis.CriticalPhenomena

variable {N : ℕ}

/-- The third joint cumulant of three spins in the finite Gibbs state. -/
noncomputable def isingUrsell3 (J : Finset (Fin N) → ℝ) (i j k : Fin N) : ℝ :=
  let s := fun x : Fin N => spinProduct {x}
  gksExpect J (fun σ => s i σ * s j σ * s k σ)
    - gksExpect J (s i) * gksExpect J (fun σ => s j σ * s k σ)
    - gksExpect J (s j) * gksExpect J (fun σ => s i σ * s k σ)
    - gksExpect J (s k) * gksExpect J (fun σ => s i σ * s j σ)
    + 2 * gksExpect J (s i) * gksExpect J (s j) * gksExpect J (s k)

/-- Equal first and second indices reduce the third cumulant to a two-point covariance. -/
theorem isingUrsell3_repeat_eq (J : Finset (Fin N) → ℝ) (i k : Fin N) :
    isingUrsell3 J i i k =
      -2 * gksExpect J (spinProduct {i}) *
        (gksExpect J (fun σ => spinProduct {i} σ * spinProduct {k} σ) -
          gksExpect J (spinProduct {i}) * gksExpect J (spinProduct {k})) := by
  sorry

/-- The third Ursell function is nonpositive whenever two indices coincide. -/
theorem isingUrsell3_nonpos_of_repeat (J : Finset (Fin N) → ℝ)
    (hJ : ∀ A, 0 ≤ J A) (i j k : Fin N) (hRepeat : i = j ∨ i = k ∨ j = k) :
    isingUrsell3 J i j k ≤ 0 := by
  sorry

end Coelestis.CriticalPhenomena
