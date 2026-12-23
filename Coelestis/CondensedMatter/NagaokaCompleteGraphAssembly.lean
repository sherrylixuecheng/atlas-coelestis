import Coelestis.CondensedMatter.NagaokaOneHole
import Coelestis.CondensedMatter.OneHoleCompleteGraph

/-!
# CD-93 · Complete-positive-graph specialization of the one-hole theorem (part of CD-11)

This bridge discharges the configuration-connectivity premise of the Tasaki-form
one-hole result when every distinct pair of sites has positive hopping. The
remaining orbital-order and finite-sector hypotheses stay explicit.
-/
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
              (((N : ℂ) / 2) * ((N : ℂ) / 2 + 1)) • oneHoleFiberAmplitude v i (enum i)) := by
  have hsite : ∀ i j : Fin sites, Relation.ReflTransGen (fun a b => 0 < T a b) i j := by
    intro i j
    by_cases hij : i = j
    · subst j
      exact (Relation.ReflTransGen.refl :
        Relation.ReflTransGen (fun a b : Fin sites => 0 < T a b) i i)
    · exact Relation.ReflTransGen.single (hpositive i j hij)
  have hconn : ∀ x y : OneHoleDownSector (ι := Fin sites) r,
      Relation.ReflTransGen
        (fun a b : OneHoleDownSector (ι := Fin sites) r =>
          0 < T a.1 b.1 ∧ b.2.val = oneHoleSpinHop a.1 b.1 a.2.val) x y := by
    intro x y
    exact oneHole_complete_graph_sector_connected T hpositive r x y
  have hnonneg : ∀ i j, 0 ≤ T i j := by
    intro i j
    by_cases hij : i = j
    · subst j
      simp [hdiag i]
    · exact le_of_lt (hpositive i j hij)
  exact nagaoka_one_hole_ground_state e horder T hsym hnonneg
    hdiag N r enum hsite hconn

end Coelestis.CondensedMatter
