import Coelestis.SolidState.FiniteSpaceGroupSplitting

/-!
# SS-36 · Affine lift classes for a fixed rational point-group action

Fix a finite point group, its rational representation and a translation lattice.
Each lattice-valued two-cocycle is the defect of rational affine shifts, obtained
by averaging one cocycle argument. Two systems of lifts differ by an origin
translation and lattice representatives exactly when their defects differ by a
lattice coboundary. The action of linear lattice normalizers and the enumeration
of space groups are outside this result.
-/

set_option autoImplicit false
open scoped BigOperators

namespace Coelestis.SolidState

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℚ V]

/-- Translation defect of representatives of a rational point-group action. -/
def affineLiftDefect (A : G → V →ₗ[ℚ] V) (u : G → V) (g h : G) : V :=
  u g + A g (u h) - u (g * h)

/-- Every lattice-valued two-cocycle arises from a rational system of lifts. -/
theorem space_group_realize_lattice_cocycle [Fintype G]
    (A : G → V →ₗ[ℚ] V) (L : AddSubgroup V) (c : G → G → L)
    (hc : ∀ g h k, (c g h : V) + c (g * h) k = A g (c h k) + c g (h * k)) :
    ∃ u : G → V, ∀ g h, affineLiftDefect A u g h = c g h := by
  let n : ℚ := Fintype.card G
  have hn : n ≠ 0 := by
    have h : 0 < Fintype.card G := Fintype.card_pos_iff.mpr ⟨1⟩
    dsimp [n]
    exact_mod_cast h.ne'
  let total (g : G) : V := ∑ k, (c g k : V)
  refine ⟨fun g => n⁻¹ • total g, fun g h => ?_⟩
  have hShift : (∑ k : G, (c g (h * k) : V)) = total g :=
    Equiv.sum_comp (Equiv.mulLeft h) (fun k => (c g k : V))
  have hSum : (∑ k : G, ((c g h : V) + c (g * h) k)) =
      ∑ k : G, (A g (c h k) + c g (h * k)) :=
    Finset.sum_congr rfl (fun k _ => hc g h k)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ] at hSum
  rw [hShift, ← map_sum] at hSum
  have hSum' : n • (c g h : V) + total (g * h) = A g (total h) + total g := by
    simpa only [n, Nat.cast_smul_eq_nsmul, total] using hSum
  unfold affineLiftDefect
  rw [map_smul, ← smul_add, ← smul_sub, add_comm (total g), ← hSum',
    add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hn, one_smul]

/-- Equality of defect classes detects origin conjugacy with lattice corrections. -/
theorem space_group_origin_conjugacy_iff [Fintype G]
    (A : G → V →ₗ[ℚ] V) (u v : G → V) (L : AddSubgroup V)
    (hAction : ∀ g h x, A (g * h) x = A g (A h x)) :
    (∃ b : G → L, ∀ g h,
      affineLiftDefect A v g h - affineLiftDefect A u g h =
        affineLiftDefect A (fun k => (b k : V)) g h) ↔
    ∃ (b : G → L) (p : V), ∀ g, v g = u g + (b g : V) + (p - A g p) := by
  constructor
  · rintro ⟨b, hb⟩
    let w (g : G) := v g - u g - (b g : V)
    have hw (g h : G) : w (g * h) = A g (w h) + w g := by
      have hzero : affineLiftDefect A w g h = 0 := by
        calc
          _ = affineLiftDefect A v g h - affineLiftDefect A u g h -
              affineLiftDefect A (fun k => (b k : V)) g h := by
            simp only [affineLiftDefect, w, map_sub]
            abel
          _ = 0 := sub_eq_zero.mpr (hb g h)
      exact (sub_eq_zero.mp hzero).symm.trans (add_comm _ _)
    obtain ⟨p, hp⟩ := (finite_affine_shift_fixed_origin A w hAction).mp hw
    refine ⟨b, p, fun g => ?_⟩
    have hg : w g = p - A g p := calc
      w g = (A g p + w g) - A g p := by abel
      _ = _ := by rw [hp]
    rw [← hg]
    dsimp [w]
    abel
  · rintro ⟨b, p, hp⟩
    refine ⟨b, fun g h => ?_⟩
    unfold affineLiftDefect
    rw [hp g, hp h, hp (g * h)]
    simp only [map_add, map_sub, hAction]
    abel

end Coelestis.SolidState
