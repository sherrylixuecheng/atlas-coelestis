import Mathlib

/-!
# SS-11 · Tetragonal re-selection of centered conventional cells

Use doubled conventional coordinates, so the basal face-centered cell has
equal basal parities and even vertical parity; the all-face-centered cell
has even sum. The integer transformation to a basal square rotated by
45 degrees sends these onto primitive and body-centered tetragonal
coordinates respectively. The metric identity uses new basal period
a/√2 and unchanged vertical period c. This concerns the indicated
conventional cells with the same period on both basal axes.
-/

set_option autoImplicit false
namespace Coelestis.SolidState

def tetragonalReindex (p : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (p.1 + p.2.1, p.1 - p.2.1, p.2.2)

/-- Basal centering becomes primitive upon rotating and shrinking the square cell. -/
theorem tetragonal_base_to_primitive :
    tetragonalReindex '' {p : ℤ × ℤ × ℤ | p.1 % 2 = p.2.1 % 2 ∧ p.2.2 % 2 = 0} =
      {p : ℤ × ℤ × ℤ | p.1 % 2 = 0 ∧ p.2.1 % 2 = 0 ∧ p.2.2 % 2 = 0} := by
  ext p
  rcases p with ⟨u, v, w⟩
  constructor
  · rintro ⟨⟨x, y, z⟩, h, he⟩
    rw [← he]
    change x % 2 = y % 2 ∧ z % 2 = 0 at h
    change (x + y) % 2 = 0 ∧ (x - y) % 2 = 0 ∧ z % 2 = 0
    exact ⟨by omega, by omega, h.2⟩
  · intro h
    change u % 2 = 0 ∧ v % 2 = 0 ∧ w % 2 = 0 at h
    refine ⟨((u + v) / 2, (u - v) / 2, w), ?_, ?_⟩
    · change ((u + v) / 2) % 2 = ((u - v) / 2) % 2 ∧ w % 2 = 0
      exact ⟨by omega, h.2.2⟩
    · apply Prod.ext
      · change (u + v) / 2 + (u - v) / 2 = u
        omega
      · apply Prod.ext
        · change (u + v) / 2 - (u - v) / 2 = v
          omega
        · rfl

/-- Face centering becomes body centering in the same reselected cell. -/
theorem tetragonal_face_to_body :
    tetragonalReindex '' {p : ℤ × ℤ × ℤ | (p.1 + p.2.1 + p.2.2) % 2 = 0} =
      {p : ℤ × ℤ × ℤ | p.1 % 2 = p.2.1 % 2 ∧ p.1 % 2 = p.2.2 % 2} := by
  ext p
  rcases p with ⟨u, v, w⟩
  constructor
  · rintro ⟨⟨x, y, z⟩, h, he⟩
    rw [← he]
    change (x + y + z) % 2 = 0 at h
    change (x + y) % 2 = (x - y) % 2 ∧ (x + y) % 2 = z % 2
    exact ⟨by omega, by omega⟩
  · intro h
    change u % 2 = v % 2 ∧ u % 2 = w % 2 at h
    refine ⟨((u + v) / 2, (u - v) / 2, w), ?_, ?_⟩
    · change ((u + v) / 2 + (u - v) / 2 + w) % 2 = 0
      omega
    · apply Prod.ext
      · change (u + v) / 2 + (u - v) / 2 = u
        omega
      · apply Prod.ext
        · change (u + v) / 2 - (u - v) / 2 = v
          omega
        · rfl

/-- The change in basis preserves the physical squared length. -/
theorem tetragonal_reindex_metric (a c x y z : ℝ) :
    a ^ 2 * (x ^ 2 + y ^ 2) + c ^ 2 * z ^ 2 =
      (a ^ 2 / 2) * ((x + y) ^ 2 + (x - y) ^ 2) + c ^ 2 * z ^ 2 := by
  ring

end Coelestis.SolidState
