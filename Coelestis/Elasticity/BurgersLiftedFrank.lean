import Mathlib
import Coelestis.Elasticity.DiscreteBurgersClosure

/-!
# EA-08 · Frank balance and line transport from periodic displacement samples

A tetrahedral link is sampled in the displacement quotient E/L. Each
oriented bond admits a short representative. No antisymmetry or node
balance is assumed. Relative to arbitrary lifts of the vertex samples,
the bond defects lie in L and have the same face circulations as the
short representatives. The lattice separation forces opposite bonds
to cancel, giving Frank balance and a telescoping transport identity.
The cell complex is supplied, not reconstructed from atom positions.
-/

set_option autoImplicit false
open Set Filter Topology
namespace Coelestis.Elasticity

/-- Short representatives determine compatible, lattice-valued face charges.
One incoming and one outgoing face carry the same directed charge if the
two remaining faces are clean. -/
theorem burgers_frank_from_samples {E V : Type*} [NormedAddCommGroup E]
    (L : AddSubgroup E) (r : ℝ)
    (hsep : ∀ a : E, a ∈ L → a ≠ 0 → 2 * r ≤ ‖a‖)
    (q : V → E ⧸ L) (e : V → V → E)
    (hs : ∀ i j, ‖e i j‖ < r)
    (hq : ∀ i j, QuotientAddGroup.mk' L (e i j) = q j - q i) :
    (∀ a b c, burgersTriangle e a b c ∈ L) ∧
    (∀ a b c d, burgersTriangle e b c d + burgersTriangle e a d c +
      burgersTriangle e a b d + burgersTriangle e a c b = 0) ∧
    (∀ a b c d, burgersTriangle e a b d = 0 → burgersTriangle e a c b = 0 →
      burgersTriangle e b c d = burgersTriangle e a c d) := by
  classical
  choose x hx using fun i => QuotientAddGroup.mk'_surjective L (q i)
  let defect := fun i j => e i j - (x j - x i)
  have hdefect (i j) : defect i j ∈ L := by
    apply (QuotientAddGroup.eq_zero_iff _).mp
    change QuotientAddGroup.mk' L (e i j - (x j - x i)) = 0
    simp only [map_sub, hq, hx, sub_self]
  have hface (a b c) : burgersTriangle e a b c ∈ L := by
    have hsum := L.add_mem (L.add_mem (hdefect a b) (hdefect b c)) (hdefect c a)
    convert hsum using 1
    unfold defect burgersTriangle
    abel
  have hpair (i j) : e i j + e j i = 0 := by
    have hclass : e i j + e j i ∈ L := by
      convert L.add_mem (hdefect i j) (hdefect j i) using 1
      unfold defect
      abel
    by_contra hne
    have hlarge := hsep (e i j + e j i) hclass hne
    have hshort := (norm_add_le (e i j) (e j i)).trans_lt (add_lt_add (hs i j) (hs j i))
    linarith
  have hreverse (i j) : e i j = -e j i := by
    calc
      _ = (e i j + e j i) - e j i := by abel
      _ = _ := by rw [hpair, zero_sub]
  have hbalance := burgersTriangle_frank_balance e hreverse
  refine ⟨hface, hbalance, fun a b c d hclean₁ hclean₂ => ?_⟩
  have hcancel (u v w : V) : burgersTriangle e u v w + burgersTriangle e u w v = 0 := by
    unfold burgersTriangle
    calc
      _ = (e u v + e v u) + (e v w + e w v) + (e w u + e u w) := by abel
      _ = _ := by simp only [hpair, add_zero]
  have hports : burgersTriangle e b c d + burgersTriangle e a d c = 0 := by
    simpa only [hclean₁, hclean₂, add_zero] using hbalance a b c d
  apply add_right_cancel (b := burgersTriangle e a d c)
  exact hports.trans (by simpa only [add_comm] using (hcancel a d c).symm)

/-- Adjacent circulation differences telescope to the difference between endpoint faces. -/
theorem burgers_transport_sampled_line {E V : Type*} [NormedAddCommGroup E]
    (L : AddSubgroup E) (r : ℝ)
    (hsep : ∀ a : E, a ∈ L → a ≠ 0 → 2 * r ≤ ‖a‖)
    (q : V → E ⧸ L) (e : V → V → E)
    (hs : ∀ i j, ‖e i j‖ < r)
    (hq : ∀ i j, QuotientAddGroup.mk' L (e i j) = q j - q i)
    (B : ℕ → E) (n : ℕ)
    (hlink : ∀ k < n, ∃ a b c d, B k = burgersTriangle e a c d ∧
      B (k+1) = burgersTriangle e b c d ∧ burgersTriangle e a b d = 0 ∧
      burgersTriangle e a c b = 0) : B n = B 0 := by
  have hlocal := (burgers_frank_from_samples L r hsep q e hs hq).2.2
  have hstep (k : ℕ) (hk : k < n) : B (k + 1) - B k = 0 := by
    obtain ⟨a, b, c, d, hstart, hend, had, hac⟩ := hlink k hk
    rw [hend, hstart, hlocal a b c d had hac, sub_self]
  apply sub_eq_zero.mp
  calc
    B n - B 0 = ∑ k ∈ Finset.range n, (B (k + 1) - B k) :=
      (Finset.sum_range_sub B n).symm
    _ = 0 := Finset.sum_eq_zero fun k hk => hstep k (Finset.mem_range.mp hk)

end Coelestis.Elasticity
