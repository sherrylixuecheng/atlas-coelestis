import Coelestis.CriticalPhenomena.GHSFiniteGraph
import Coelestis.CriticalPhenomena.GHSRepeatedSites

/-!
# CP-20 · The finite-graph GHS bound in the CP-42 Ursell convention

Group oriented bonds by their underlying unordered pair. With no diagonal
bonds this gives exactly the CP-12 subset Gibbs law. Thus the CP-42
third cumulant has the GHS sign for all triples, including distinct sites.
Nonuniform fields and nonuniform ferromagnetic bonds are allowed.
-/

set_option autoImplicit false
namespace Coelestis.CriticalPhenomena

variable {n : ℕ}

noncomputable def ghsSubsets (J : Fin n → Fin n → ℝ) (h : Fin n → ℝ)
    (A : Finset (Fin n)) : ℝ :=
  (∑ e : Fin n × Fin n, if A = {e.1,e.2} then J e.1 e.2 else 0) +
    ∑ i, if A = {i} then h i else 0

/-- Collecting singleton and pair terms recovers the original weight. -/
theorem ghs_subset_weight (J : Fin n → Fin n → ℝ) (h : Fin n → ℝ)
    (hj : ∀ i, J i i = 0) (s : Fin n → Bool) :
    gksWeight (ghsSubsets J h) s = Real.exp (ghsLogWeight J h s) := by
  have collect {I : Type} [Fintype I] (u : I → Finset (Fin n)) (a : I → ℝ) :
      (∑ A, (∑ i, if A = u i then a i else 0) * spinProduct A s) =
        ∑ i, a i * spinProduct (u i) s := by
    simp only [Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    simp
  unfold gksWeight ghsSubsets ghsLogWeight ghsField
  simp only [add_mul, Finset.sum_add_distrib]
  rw [collect (fun e : Fin n × Fin n => {e.1,e.2}) (fun e => J e.1 e.2),
    collect (fun i => {i}) h, Fintype.sum_prod_type]
  apply congrArg Real.exp
  apply congrArg₂ (· + ·)
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases he : i = j
    · subst j
      simp [hj]
    · rw [spinProduct, Finset.prod_insert (by simpa using he : i ∉ ({j} : Finset (Fin n))),
        Finset.prod_singleton] <;> rfl
  · apply Finset.sum_congr rfl
    intro i _
    rw [spinProduct, Finset.prod_singleton] <;> rfl

/-- The same third Ursell function used for the repeated-site theorem,
now with no equality assumption on the indices. -/
theorem ghs_ursell_all_sites (J : Fin n → Fin n → ℝ) (h : Fin n → ℝ)
    (hj : ∀ i, J i i = 0) (hJ : ∀ i j, 0 ≤ J i j) (hh : ∀ i, 0 ≤ h i)
    (i j k : Fin n) : isingUrsell3 (ghsSubsets J h) i j k ≤ 0 := by
  have H := ghs_three_sites J h hJ hh i j k
  have one (a : Fin n) : spinProduct {a} = fun s => ghsSpin (s a) := by
    funext s
    rw [spinProduct, Finset.prod_singleton] <;> rfl
  simpa only [isingUrsell3, one, gksExpect, gksPartition, ghs_subset_weight J h hj,
    ghsThird, ghsMean, zero_mul, add_zero] using H

end Coelestis.CriticalPhenomena
