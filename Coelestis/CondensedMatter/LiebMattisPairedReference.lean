import Mathlib

/-!
# CD-22 · A highest-weight Marshall reference from disjoint singlets

For two spin-half sublattices, index the smaller sublattice and its
chosen partners by the same finite type. Index the excess majority
sites separately. The product of paired singlets and up excess spins
is Marshall-nonnegative, has the magnetization of the excess spins,
and is killed by total raising. This constructs a reference state
without exchange-graph assumptions. Identifying the interacting
Hamiltonian sector ground states still requires the Marshall theorem
and the spin-operator identities in this basis.
-/

set_option autoImplicit false
open scoped BigOperators
open scoped Classical

namespace Coelestis.CondensedMatter

/-- The up occupation of a spin-half site. -/
def liebMattisUp (b : Bool) : ℝ := if b then 1 else 0

/-- Coordinate of a tensor product of unnormalized singlets and up spins. -/
noncomputable def liebMattisPairedReference {ι κ : Type*} [Fintype ι]
    (a b : ι → Bool) (c : κ → Bool) : ℝ :=
  (if ∀ k, c k = true then 1 else 0) *
    ∏ i, (liebMattisUp (a i) - liebMattisUp (b i))

/-- Marshall sign with the paired majority sites as the sign sublattice.
The excess majority sites are always up on the support of the state. -/
noncomputable def liebMattisPairedSign {ι : Type*} [Fintype ι]
    (a : ι → Bool) : ℝ :=
  ∏ i, (2 * liebMattisUp (a i) - 1)

theorem lieb_mattis_paired_sign_sq {ι : Type*} [Fintype ι] (a : ι → Bool) :
    liebMattisPairedSign a ^ 2 = 1 := by
  unfold liebMattisPairedSign
  rw [pow_two, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ => by cases a i <;> norm_num [liebMattisUp]

theorem lieb_mattis_paired_marshall {ι κ : Type*} [Fintype ι]
    (a b : ι → Bool) (c : κ → Bool) :
    0 ≤ liebMattisPairedSign a * liebMattisPairedReference a b c := by
  unfold liebMattisPairedSign liebMattisPairedReference
  rw [mul_left_comm, ← Finset.prod_mul_distrib]
  refine mul_nonneg (by split <;> norm_num) (Finset.prod_nonneg fun i _ => ?_)
  cases a i <;> cases b i <;> norm_num [liebMattisUp]

theorem lieb_mattis_paired_reference_value {ι κ : Type*} [Fintype ι] :
    liebMattisPairedReference (ι := ι) (κ := κ)
      (fun _ => true) (fun _ => false) (fun _ => true) = 1 := by
  simp [liebMattisPairedReference, liebMattisUp]

/-- On the support there is one up spin per pair, in addition to the
up excess spins. Subtracting half the site count gives magnetization
`card κ / 2`. -/
theorem lieb_mattis_paired_magnetization {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a b : ι → Bool) (c : κ → Bool) (h : liebMattisPairedReference a b c ≠ 0) :
    (∑ i, (liebMattisUp (a i) + liebMattisUp (b i))) +
      (∑ j, liebMattisUp (c j)) -
      ((2 * (Fintype.card ι : ℝ) + Fintype.card κ) / 2) =
      (Fintype.card κ : ℝ) / 2 := by
  classical
  have hc : ∀ j, c j = true := by
    by_contra hn
    exact h (by simp [liebMattisPairedReference, hn])
  have hab (i : ι) : a i ≠ b i := by
    intro he
    apply h
    unfold liebMattisPairedReference
    rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i),
      he, sub_self, mul_zero, mul_zero]
  have hp (i : ι) : liebMattisUp (a i) + liebMattisUp (b i) = 1 := by
    have hi := hab i
    cases ha : a i <;> cases hb : b i <;> simp_all [liebMattisUp]
  simp only [hp]
  simp [hc, liebMattisUp] <;> ring

/-- Total raising kills the reference. At each pair the two possible
up-spin outputs cancel, and no excess spin can be raised. -/
theorem lieb_mattis_paired_highest_weight {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (a b : ι → Bool) (c : κ → Bool) :
    (∑ i, ((if a i then liebMattisPairedReference (Function.update a i false) b c else 0) +
      (if b i then liebMattisPairedReference a (Function.update b i false) c else 0))) +
      (∑ j, if c j then liebMattisPairedReference a b (Function.update c j false) else 0) = 0 := by
  have hpair (i : ι) :
      (if a i then liebMattisPairedReference (Function.update a i false) b c else 0) +
        (if b i then liebMattisPairedReference a (Function.update b i false) c else 0) = 0 := by
    have hA : (∏ j ∈ Finset.univ.erase i,
        (liebMattisUp (Function.update a i false j) - liebMattisUp (b j))) =
        ∏ j ∈ Finset.univ.erase i, (liebMattisUp (a j) - liebMattisUp (b j)) := by
      apply Finset.prod_congr rfl
      intro j hj
      rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    have hB : (∏ j ∈ Finset.univ.erase i,
        (liebMattisUp (a j) - liebMattisUp (Function.update b i false j))) =
        ∏ j ∈ Finset.univ.erase i, (liebMattisUp (a j) - liebMattisUp (b j)) := by
      apply Finset.prod_congr rfl
      intro j hj
      rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    have hsplit (d e : ι → Bool) :
        (∏ j, (liebMattisUp (d j) - liebMattisUp (e j))) =
        (∏ j ∈ Finset.univ.erase i, (liebMattisUp (d j) - liebMattisUp (e j))) *
          (liebMattisUp (d i) - liebMattisUp (e i)) :=
      (Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i)).symm
    simp only [liebMattisPairedReference, hsplit, hA, hB, Function.update_self]
    cases ha : a i <;> cases hb : b i <;>
      simp [ha, hb, liebMattisUp] <;> ring
  have hexcess (j : κ) :
      (if c j then liebMattisPairedReference a b (Function.update c j false) else 0) = 0 := by
    have hj : ¬∀ k, Function.update c j false k = true := by
      intro h
      have hf := h j
      simp at hf
    simp [liebMattisPairedReference, hj]
  simp [hpair, hexcess]

end Coelestis.CondensedMatter
