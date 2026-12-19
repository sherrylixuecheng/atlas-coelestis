import Mathlib

/-!
# EA-08 · Lattice-valued closure from a periodic displacement circuit

A lattice-periodic displacement is a point of the additive quotient
E/L. If each link of a sampled path admits a representative shorter
than half the lattice separation, this representative is unique.
Summing these representatives lifts the sampled path and a closed
circuit has lift displacement in L. No atomistic interpolation or
continuum defect-core model is assumed.
-/

set_option autoImplicit false
namespace Coelestis.Elasticity

open scoped BigOperators

/-- Uniqueness of short representatives in the displacement quotient. -/
theorem burgers_short_representative_unique {E : Type*} [NormedAddCommGroup E]
    (L : AddSubgroup E) (r : ℝ)
    (hSeparation : ∀ a : E, a ∈ L → a ≠ 0 → 2 * r ≤ ‖a‖)
    {u v : E} (hu : ‖u‖ < r) (hv : ‖v‖ < r)
    (hClass : (u : E ⧸ L) = (v : E ⧸ L)) : u = v := by
  have hMem : u - v ∈ L := QuotientAddGroup.eq_iff_sub_mem.mp hClass
  by_contra hne
  have hLower := hSeparation (u - v) hMem (sub_ne_zero.mpr hne)
  have hUpper := norm_sub_le u v
  linarith

/-- Short edge lifts give a lift of the sampled path and lattice-valued Burgers closure. -/
theorem burgers_periodic_circuit_lift {E : Type*} [NormedAddCommGroup E]
    (L : AddSubgroup E) (r : ℝ)
    (hSeparation : ∀ a : E, a ∈ L → a ≠ 0 → 2 * r ≤ ‖a‖)
    (q : ℕ → E ⧸ L) (m : ℕ) (hClosed : q m = q 0)
    (x₀ : E) (hStart : (x₀ : E ⧸ L) = q 0)
    (hShort : ∀ n : ℕ, ∃ e : E,
      ‖e‖ < r ∧ (e : E ⧸ L) = q (n + 1) - q n) :
    ∃ lift : ℕ → E,
      lift 0 = x₀ ∧ (∀ n, (lift n : E ⧸ L) = q n) ∧
      (∀ n, ∃! e : E, ‖e‖ < r ∧ (e : E ⧸ L) = q (n + 1) - q n ∧
        e = lift (n + 1) - lift n) ∧
      lift m - x₀ ∈ L := by
  classical
  choose e he using hShort
  let u := fun n => x₀ + ∑ k ∈ Finset.range n, e k
  have h0 : u 0 = x₀ := by simp [u]
  have hu (n : ℕ) : u (n + 1) = u n + e n := by
    simp [u, Finset.sum_range_succ, add_assoc]
  have hLift (n : ℕ) : (u n : E ⧸ L) = q n := by
    induction n with
    | zero => simpa only [h0] using hStart
    | succ n ih =>
      change QuotientAddGroup.mk' L (u (n + 1)) = q (n + 1)
      rw [hu, map_add]
      change (u n : E ⧸ L) + (e n : E ⧸ L) = q (n + 1)
      rw [ih, (he n).2]
      abel
  refine ⟨u, h0, hLift, ?_, ?_⟩
  · intro n
    refine ⟨e n, ⟨(he n).1, (he n).2, ?_⟩, ?_⟩
    · rw [hu]
      abel
    · intro z hz
      exact burgers_short_representative_unique L r hSeparation hz.1 (he n).1
        (hz.2.1.trans (he n).2.symm)
  · exact QuotientAddGroup.eq_iff_sub_mem.mp ((hLift m).trans (hClosed.trans hStart.symm))

end Coelestis.Elasticity
