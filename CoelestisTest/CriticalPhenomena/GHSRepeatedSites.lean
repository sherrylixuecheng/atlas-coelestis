import Coelestis.CriticalPhenomena.GHSRepeatedSites

/-!
# Checks for the repeated-site Ising cumulant

A single free spin with zero couplings is equally likely to be plus or minus.
Its third Ursell function is zero. This also witnesses the nonnegative-coupling
and repeated-index hypotheses at a valid site.
-/

set_option autoImplicit false

open scoped BigOperators

namespace Coelestis.CriticalPhenomena

private def zeroCouplings (_ : Finset (Fin 1)) : ℝ := 0

example : isingUrsell3 zeroCouplings 0 0 0 ≤ 0 :=
  isingUrsell3_nonpos_of_repeat zeroCouplings (fun _ => le_rfl) 0 0 0 (Or.inl rfl)

example : isingUrsell3 zeroCouplings 0 0 0 = 0 := by
  have hMean : gksExpect zeroCouplings (spinProduct {0}) = 0 := by
    have hSum : (∑ σ : Fin 1 → Bool, spinProduct {0} σ) = 0 := by
      calc
        _ = ∑ b : Bool, CondensedMatter.IsingModel.spin b := by
          apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool)
          intro σ
          simpa only [spinProduct, Finset.prod_singleton, Equiv.funUnique_apply] using
            congrArg (fun i : Fin 1 => CondensedMatter.IsingModel.spin (σ i))
              (Subsingleton.elim 0 default)
        _ = 0 := by norm_num [Fintype.sum_bool, CondensedMatter.IsingModel.spin]
    simp [gksExpect, gksWeight, zeroCouplings, hSum]
  rw [isingUrsell3_repeat_eq, hMean]
  simp

end Coelestis.CriticalPhenomena
