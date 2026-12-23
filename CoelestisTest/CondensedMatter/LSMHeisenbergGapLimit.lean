import Coelestis.CondensedMatter.LSMHeisenbergGapLimit

/-! CD-09 · Tests for `LSMHeisenbergGapLimit`.

* Known answer: on the two-site ring (`n = 1`, both bonds joining sites 0 and 1)
  the fully polarised state has Heisenberg energy `J · (1/4 + 1/4) = 1/2` at `J = 1`;
  the hopping terms vanish because no down–up bond configuration is occupied.
* A concrete two-site orthogonal excitation at zero exchange lies in the cost set.

Partial: no witness for `lsm_simple_ring_excitation_infimum_bound` is given. Its
hypotheses need a simple normalised ground vector (on two sites, the singlet with
`E = -3/2 J`), and checking `hGround`/`hSimple` for all `χ` needs a sum-of-squares
argument over the four configurations that is not attempted here. -/

set_option autoImplicit false
open scoped BigOperators

namespace CoelestisTest.CondensedMatter
open Coelestis.CondensedMatter

/-- Known answer: the all-up state on the two-site ring has energy `1/2` at `J = 1`. -/
example : lsmHeisenbergRingEnergy (n := 1) 1
    (fun σ => if σ = (fun _ => true) then (1 : ℂ) else 0) = 1 / 2 := by
  classical
  set up : LSMSiteConfig 1 := fun _ => true with hup
  have hHop (i : Fin 2) : lsmOrientedHopping (fun σ => if σ = up then (1 : ℂ) else 0)
      (lsmBondSwap i) (lsmBondDownUp i) = 0 := by
    unfold lsmOrientedHopping
    apply Finset.sum_eq_zero
    intro x hx
    have hne : x ≠ up := by
      rintro rfl
      simp [lsmBondDownUp, up] at hx
    simp [hne]
  have hDiag : (∑ σ : LSMSiteConfig 1, ‖(if σ = up then (1 : ℂ) else 0)‖ ^ 2 *
      ∑ i : Fin 2, (if σ i = σ (lsmSiteNext i) then (1 : ℝ) else -1) / 4) =
      ∑ i : Fin 2, (if up i = up (lsmSiteNext i) then (1 : ℝ) else -1) / 4 := by
    rw [Finset.sum_eq_single up]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  unfold lsmHeisenbergRingEnergy
  rw [hDiag]
  simp only [hHop, Complex.zero_re, Finset.sum_const_zero, add_zero]
  norm_num [up, Fin.sum_univ_two]

/-- A concrete two-site orthogonal excitation at zero exchange. -/
example : (0 : ℝ) ∈
    lsmOrthogonalExcitationCosts (n := 1) 0 (fun x => if x = (fun _ => false) then 1 else 0) := by
  classical
  let up : LSMSiteConfig 1 := fun _ => true
  let down : LSMSiteConfig 1 := fun _ => false
  have h : up ≠ down := by
    intro hEq
    have h0 := congrFun hEq (0 : Fin 2)
    simp [up, down] at h0
  change ∃ χ : LSMSiteConfig 1 → ℂ, (∑ σ, ‖χ σ‖ ^ 2) = 1 ∧
    (∑ σ, star (if σ = down then (1 : ℂ) else 0) * χ σ) = 0 ∧
    (0 : ℝ) = lsmHeisenbergRingEnergy 0 χ -
      lsmHeisenbergRingEnergy 0 (fun σ => if σ = down then 1 else 0)
  refine ⟨fun σ => if σ = up then 1 else 0, ?_, ?_, ?_⟩
  · simp only [apply_ite norm, norm_one, norm_zero, apply_ite (fun x : ℝ => x ^ 2),
      one_pow, zero_pow (by decide : 2 ≠ 0), Finset.sum_ite_eq', Finset.mem_univ, if_true]
  · apply Finset.sum_eq_zero
    intro σ _
    by_cases hσ : σ = up
    · simp [hσ, h]
    · simp [hσ]
  · simp [lsmHeisenbergRingEnergy]

end CoelestisTest.CondensedMatter
