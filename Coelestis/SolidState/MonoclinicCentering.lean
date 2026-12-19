import Coelestis.SolidState.OrthorhombicCentering

/-!
# SS-11 · Centering of an axis-primitive monoclinic conventional cell

Use half-grid coordinates with the two oblique-plane directions first
and the unique perpendicular axis last. The conventional plane cell
contains every in-plane translation and the axis period is primitive.
The quotient is then primitive or has one center with half-integral
height and nonzero planar parity. Swapping or shearing the in-plane
basis turns each centered representative into the same basal offset.
Obtaining normalized conventional cells from arbitrary lattices is separate.
-/

set_option autoImplicit false
namespace Coelestis.SolidState

/-- Half-grid centering in an oblique plane and a perpendicular axial direction. -/
theorem monoclinic_half_grid_centering (S : Set OrthoParity) (h0 : 0 ∈ S)
    (hAdd : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S)
    (hPlane : ∀ x ∈ S, x.2.2 = 0 → x = 0)
    (hAxis : (0, 0, 1) ∉ S) :
    S = orthoP ∨ S = {0, (1, 0, 1)} ∨ S = {0, (0, 1, 1)} ∨
      S = {0, (1, 1, 1)} := by
  classical
  by_cases hOnly : ∀ x ∈ S, x = 0
  · left
    ext x
    exact ⟨fun hx => Set.mem_singleton_iff.mpr (hOnly x hx), fun hx => by
      have hEq := Set.mem_singleton_iff.mp hx
      simpa [hEq] using h0⟩
  push_neg at hOnly
  obtain ⟨p, hp, hn⟩ := hOnly
  have hVertical (x : OrthoParity) (hx : x ∈ S) (hnx : x ≠ 0) : x.2.2 = 1 := by
    have hne : x.2.2 ≠ 0 := fun h => hnx (hPlane x hx h)
    generalize x.2.2 = z at hne ⊢
    fin_cases z
    · exact False.elim (hne rfl)
    · rfl
  have hUnique (x : OrthoParity) (hx : x ∈ S) (hnx : x ≠ 0) : x = p := by
    have hSum := hPlane (x + p) (hAdd x hx p hp) (by
      change x.2.2 + p.2.2 = 0
      rw [hVertical x hx hnx, hVertical p hp hn]
      decide)
    have hSelf : p + p = 0 := by
      rcases p with ⟨i,j,k⟩
      fin_cases i <;> fin_cases j <;> fin_cases k <;> decide
    calc
      x = x + (p + p) := by rw [hSelf, add_zero]
      _ = p := by rw [← add_assoc, hSum, zero_add]
  have hSet : S = {0, p} := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun hx => or_iff_not_imp_left.mpr (hUnique x hx),
      fun hx => hx.elim (fun h => h.symm ▸ h0) (fun h => h.symm ▸ hp)⟩
  have hpz := hVertical p hp hn
  rcases p with ⟨i,j,k⟩
  change k = 1 at hpz
  subst k
  fin_cases i <;> fin_cases j
  · exact False.elim (hAxis hp)
  · exact Or.inr (Or.inr (Or.inl hSet))
  · exact Or.inr (Or.inl hSet)
  · exact Or.inr (Or.inr (Or.inr hSet))

/-- Swapping or shearing the oblique-plane basis reduces the centered representatives. -/
theorem monoclinic_centering_reindex :
    (fun w : OrthoParity => (w.2.1, w.1, w.2.2)) '' {0, (0, 1, 1)} =
      ({0, (1, 0, 1)} : Set OrthoParity) ∧
    (fun w : OrthoParity => (w.1, w.2.1 + w.1, w.2.2)) '' {0, (1, 1, 1)} =
      ({0, (1, 0, 1)} : Set OrthoParity) := by
  constructor <;> rw [Set.image_insert_eq, Set.image_singleton] <;> rfl

/-- The shear on doubled integer coordinates has a unimodular inverse. -/
theorem monoclinic_integer_shear_inverse :
    Function.LeftInverse
      (fun p : ℤ × ℤ × ℤ => (p.1, p.2.1 - p.1, p.2.2))
      (fun p : ℤ × ℤ × ℤ => (p.1, p.2.1 + p.1, p.2.2)) := by
  rintro ⟨i,j,k⟩
  simp

end Coelestis.SolidState
