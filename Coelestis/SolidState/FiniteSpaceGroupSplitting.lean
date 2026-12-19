import Mathlib

/-!
# SS-03 · Lattice correction and a fixed origin for finite point groups

For a finite point group acting linearly on a rational vector space,
affine shifts define a group action exactly when they obey the
translation cocycle relations. Such an affine action fixes the
barycenter of the orbit of zero. Conversely, any choice of shifts
fixing an origin obeys all relations. Applying both directions to
lattice corrections gives a splitting criterion simultaneously for
all point-group relations. This does not enumerate extension classes
or crystallographic lattices.
-/

set_option autoImplicit false
namespace Coelestis.SolidState

open scoped BigOperators

/-- Finite affine actions have a common fixed origin, obtained by averaging an orbit. -/
theorem finite_affine_shift_fixed_origin {G V : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℚ V] (A : G → V →ₗ[ℚ] V) (u : G → V)
    (hAction : ∀ g h x, A (g * h) x = A g (A h x)) :
    (∀ g h, u (g * h) = A g (u h) + u g) ↔ ∃ p : V, ∀ g, A g p + u g = p := by
  constructor
  · intro hCocycle
    let n : ℚ := Fintype.card G
    have hn : n ≠ 0 := by
      have h : 0 < Fintype.card G := Fintype.card_pos_iff.mpr ⟨1⟩
      dsimp [n]
      exact_mod_cast h.ne'
    let total : V := ∑ g, u g
    let p : V := n⁻¹ • total
    refine ⟨p, fun g => ?_⟩
    have hShift : (∑ h, u (g * h)) = total := Equiv.sum_comp (Equiv.mulLeft g) u
    have hSum : A g total + n • u g = total := by
      simp only [total, n, map_sum, Nat.cast_smul_eq_nsmul]
      calc
        _ = ∑ h, (A g (u h) + u g) := by simp [Finset.sum_add_distrib]
        _ = _ := by simpa only [← hCocycle] using hShift
    change A g (n⁻¹ • total) + u g = n⁻¹ • total
    calc
      _ = n⁻¹ • (A g total + n • u g) := by
        rw [map_smul, smul_add, smul_smul, inv_mul_cancel₀ hn, one_smul]
      _ = _ := by rw [hSum]
  · rintro ⟨p, hp⟩ g h
    have hu (k : G) : u k = p - A k p := by
      calc
        u k = (A k p + u k) - A k p := by abel
        _ = _ := by rw [hp]
    rw [hu (g * h), hu h, hu g, map_sub, hAction]
    abel

/-- Lattice corrections solve all relations exactly when corrected lifts share an origin. -/
theorem finite_spaceGroup_lattice_splitting {G V : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℚ V] (A : G → V →ₗ[ℚ] V) (t : G → V)
    (L : AddSubgroup V) (hAction : ∀ g h x, A (g * h) x = A g (A h x)) :
    (∃ l : G → L, ∀ g h, (l (g * h) : V) + t (g * h) =
      A g ((l h : V) + t h) + ((l g : V) + t g)) ↔
      ∃ (l : G → L) (p : V), ∀ g, A g p + ((l g : V) + t g) = p := by
  constructor
  · rintro ⟨l, hl⟩
    obtain ⟨p, hp⟩ := (finite_affine_shift_fixed_origin A
      (fun g => (l g : V) + t g) hAction).mp hl
    exact ⟨l, p, hp⟩
  · rintro ⟨l, p, hp⟩
    exact ⟨l, (finite_affine_shift_fixed_origin A
      (fun g => (l g : V) + t g) hAction).mpr ⟨p, hp⟩⟩

end Coelestis.SolidState
