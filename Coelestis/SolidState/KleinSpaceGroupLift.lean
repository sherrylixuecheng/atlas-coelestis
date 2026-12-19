import Mathlib

/-!
# SS-03 · Simultaneous affine relations for a Klein point group

For two commuting involutive point generators the affine lift relations
are two square conditions and a third commutator condition. Solving the
three conditions after lattice shifts is equivalent to choosing lifts
with a common fixed origin. The reverse implication uses the barycenter
of the four-point affine orbit. This gives a splitting criterion for
one noncyclic point group. It does not enumerate the crystallographic
lattices, classify the nonsplit extensions, or give the total count.
-/

set_option autoImplicit false
namespace Coelestis.SolidState

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- The square and commutator relations of a pair of point generators
reduce to explicit translation equations. -/
theorem klein_affine_relators (A B : V →ₗ[ℚ] V) (t u : V)
    (hA : ∀ x, A (A x) = x) (hB : ∀ x, B (B x) = x)
    (hAB : ∀ x, A (B x) = B (A x)) :
    let f := fun x => A x + t
    let g := fun x => B x + u
    ((∀ x, f (f x) = x) ∧ (∀ x, g (g x) = x) ∧ (∀ x, f (g x) = g (f x))) ↔
      A t + t = 0 ∧ B u + u = 0 ∧ A u + t = B t + u := by
  dsimp only
  constructor
  · rintro ⟨hf, hg, hfg⟩
    exact ⟨by simpa using hf 0, by simpa using hg 0, by simpa using hfg 0⟩
  · rintro ⟨ht, hu, htu⟩
    refine ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩
    · rw [map_add, hA, add_assoc, ht, add_zero]
    · rw [map_add, hB, add_assoc, hu, add_zero]
    · rw [map_add, map_add, hAB, add_assoc, add_assoc, htu]

/-- Lift relations for the two generators hold exactly when they
share a fixed origin. The assumptions on the linear parts are the
Klein-group relations. -/
theorem klein_affine_fixed_origin (A B : V →ₗ[ℚ] V) (t u : V)
    (hA : ∀ x, A (A x) = x) (hB : ∀ x, B (B x) = x)
    (hAB : ∀ x, A (B x) = B (A x)) :
    (∃ p : V, A p + t = p ∧ B p + u = p) ↔
      A t + t = 0 ∧ B u + u = 0 ∧ A u + t = B t + u := by
  constructor
  · rintro ⟨p, hp, hq⟩
    have ht : t = p - A p := by
      calc
        t = (A p + t) - A p := by abel
        _ = _ := congrArg (fun v => v - A p) hp
    have hu : u = p - B p := by
      calc
        u = (B p + u) - B p := by abel
        _ = _ := congrArg (fun v => v - B p) hq
    refine ⟨?_, ?_, ?_⟩
    · simp only [ht, map_sub, hA]
      abel
    · simp only [hu, map_sub, hB]
      abel
    · simp only [ht, hu, map_sub, hAB]
      abel
  · intro h
    let f := fun x => A x + t
    let g := fun x => B x + u
    obtain ⟨hf, hg, hfg⟩ := (klein_affine_relators A B t u hA hB hAB).2 h
    have havgA (x₁ x₂ x₃ x₄ : V) :
        f ((1 / 4 : ℚ) • (x₁ + x₂ + x₃ + x₄)) =
          (1 / 4 : ℚ) • (f x₁ + f x₂ + f x₃ + f x₄) := by
      simp only [f, map_smul, map_add]
      module
    have havgB (x₁ x₂ x₃ x₄ : V) :
        g ((1 / 4 : ℚ) • (x₁ + x₂ + x₃ + x₄)) =
          (1 / 4 : ℚ) • (g x₁ + g x₂ + g x₃ + g x₄) := by
      simp only [g, map_smul, map_add]
      module
    let p := (1 / 4 : ℚ) • (0 + f 0 + g 0 + f (g 0))
    change (∀ x, f (f x) = x) at hf
    change (∀ x, g (g x) = x) at hg
    change (∀ x, f (g x) = g (f x)) at hfg
    refine ⟨p, ?_, ?_⟩
    · change f p = p
      dsimp only [p]
      rw [havgA, hf, hf]
      congr 1
      abel
    · change g p = p
      dsimp only [p]
      rw [havgB, ← hfg 0, hg, ← hfg (g 0), hg]
      congr 1
      abel

/-- For an invariant translation lattice, simultaneous cancellation of
the three affine relators gives the origin-shift criterion for a split
Klein lift. No lattice correction is allowed in the resulting origin. -/
theorem klein_lattice_lift_split (A B : V →ₗ[ℚ] V) (L : AddSubgroup V) (t u : V)
    (hA : ∀ x, A (A x) = x) (hB : ∀ x, B (B x) = x)
    (hAB : ∀ x, A (B x) = B (A x)) :
    (∃ l m : L, ∃ p : V, A p + ((l : V) + t) = p ∧ B p + ((m : V) + u) = p) ↔
      ∃ l m : L,
        A ((l : V) + t) + ((l : V) + t) = 0 ∧
        B ((m : V) + u) + ((m : V) + u) = 0 ∧
        A ((m : V) + u) + ((l : V) + t) = B ((l : V) + t) + ((m : V) + u) := by
  exact exists_congr fun l => exists_congr fun m =>
    klein_affine_fixed_origin A B ((l : V) + t) ((m : V) + u) hA hB hAB

end Coelestis.SolidState
