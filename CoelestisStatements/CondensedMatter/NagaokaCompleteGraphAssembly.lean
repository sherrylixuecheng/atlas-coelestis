import CoelestisStatements.CondensedMatter.NagaokaOneHole

/-! CD-93 · Conditional complete-positive-graph specialization of the Tasaki one-hole theorem. -/
set_option autoImplicit false
open scoped BigOperators Matrix
namespace Coelestis.CondensedMatter
open QM.ManyBody
 theorem nagaoka_complete_positive_graph_ground_state
    {sites modes : ℕ} (e : Fin modes ≃ Fin sites × Bool)
    (horder : ∀ a b, (e a).1 < (e b).1 → a < b)
    (T : Fin sites → Fin sites → ℝ)
    (hsym : ∀ i j, T i j = T j i)
    (hpositive : ∀ i j, i ≠ j → 0 < T i j)
    (hdiag : ∀ i, T i i = 0)
    [Nonempty (Fin sites)] (N r : ℕ)
    [Nonempty (OneHoleDownSector (ι := Fin sites) r)]
    (enum : ∀ i : Fin sites, Fin N ≃ {j : Fin sites // j ≠ i}) :
    ∃ (k : ℝ) (p : Fin sites → ℝ), (∀ i, 0 < p i) ∧
      (∀ i, ∑ j, T i j * p j = k * p i) ∧
      ∀ v : OneHoleDownSector (ι := Fin sites) r → ℝ,
        let ψ := nagaokaState e v
        let E := star ψ ⬝ᵥ (nagaokaHamiltonian e T *ᵥ ψ)
        let n := ∑ s, ‖ψ s‖ ^ 2
        E.im = 0 ∧ -k * n ≤ E.re ∧
          (E.re = -k * n ↔ ∃ c : ℝ, ∀ x, v x = c * p x.1) ∧
          (E.re = -k * n → ∀ i,
            totalSpinSq (oneHoleFiberAmplitude v i (enum i)) =
              (((N : ℂ) / 2) * ((N : ℂ) / 2 + 1)) • oneHoleFiberAmplitude v i (enum i)) := by sorry

end Coelestis.CondensedMatter
