import Coelestis.CriticalPhenomena.GriffithsInequalities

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
  have hs (σ : Fin N → Bool) : spinProduct {i} σ * spinProduct {i} σ = 1 := by
    simp only [spinProduct, Finset.prod_singleton]
    cases h : σ i <;> norm_num [h, CondensedMatter.IsingModel.spin]
  have hZ : 0 < gksPartition J := by
    unfold gksPartition
    exact Finset.sum_pos (fun σ _ => Real.exp_pos _) Finset.univ_nonempty
  have hOne : gksExpect J (fun _ => 1) = 1 := by
    change (∑ σ, 1 * gksWeight J σ) / gksPartition J = 1
    simp only [one_mul]
    exact div_self hZ.ne'
  simp only [isingUrsell3, hs, hOne, one_mul, mul_one]
  ring

/-- The third Ursell function is nonpositive whenever two indices coincide. -/
theorem isingUrsell3_nonpos_of_repeat (J : Finset (Fin N) → ℝ)
    (hJ : ∀ A, 0 ≤ J A) (i j k : Fin N) (hRepeat : i = j ∨ i = k ∨ j = k) :
    isingUrsell3 J i j k ≤ 0 := by
  have hNonpos (x y : Fin N) : isingUrsell3 J x x y ≤ 0 := by
    rw [isingUrsell3_repeat_eq]
    have hMean := gks_first J hJ {x}
    have hCov := sub_nonneg.mpr (gks_second J hJ {x} {y})
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hMean) hCov
  rcases hRepeat with hij | hik | hjk
  · subst j
    exact hNonpos i k
  · subst k
    have hSym : isingUrsell3 J i j i = isingUrsell3 J i i j := by
      simp only [isingUrsell3, mul_comm, mul_left_comm, mul_assoc] <;> ring
    rw [hSym]
    exact hNonpos i j
  · subst k
    have hSym : isingUrsell3 J i j j = isingUrsell3 J j j i := by
      simp only [isingUrsell3, mul_comm, mul_left_comm, mul_assoc] <;> ring
    rw [hSym]
    exact hNonpos j i

end Coelestis.CriticalPhenomena
