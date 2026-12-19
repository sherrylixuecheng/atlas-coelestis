import Mathlib
import Coelestis.SolidState.RhombohedralHexagonalCell

/-!
# SS-11 · Centering in a normalized hexagonal setting

Coordinates are multiplied by three. Pure basal and axial translations
generate the conventional basal cell and the conventional axial period.
Threefold symmetry then permits exactly the primitive cell or the two
orientations of rhombohedral centering. Sixfold symmetry forces the
primitive cell. The tripled grid and the normalized pure sublattices
are hypotheses of this classification.
-/

set_option autoImplicit false
namespace Coelestis.SolidState

abbrev HexTriple := ℤ × ℤ × ℤ

def hexPrimitive : Set HexTriple :=
  {p | 3 ∣ p.1 ∧ 3 ∣ p.2.1 ∧ 3 ∣ p.2.2}

def hexCentered (s : ℤ) : Set HexTriple :=
  {p | 3 ∣ p.1 + s * p.2.2 ∧ 3 ∣ p.2.1 - s * p.2.2}

/-- A sixty-degree rotation sends (x,y) to (x-y,x). With normalized
pure basal and axial translations it excludes centering. -/
theorem hex_sixfold_primitive (L : AddSubgroup HexTriple)
    (hBasal : ∀ x y : ℤ, (x, y, 0) ∈ L ↔ 3 ∣ x ∧ 3 ∣ y)
    (hAxial : ∀ z : ℤ, (0, 0, z) ∈ L ↔ 3 ∣ z)
    (hRot : ∀ x y z : ℤ, (x, y, z) ∈ L → (x - y, x, z) ∈ L) :
    (L : Set HexTriple) = hexPrimitive := by
  ext p
  rcases p with ⟨x,y,z⟩
  change (x,y,z) ∈ L ↔ 3 ∣ x ∧ 3 ∣ y ∧ 3 ∣ z
  constructor
  · intro hp
    have h := L.sub_mem (hRot x y z hp) hp
    have hd : (-y,x-y,0) ∈ L := by
      simpa only [Prod.mk_sub_mk, sub_self, sub_sub_cancel_left] using h
    obtain ⟨hy, hxy⟩ := (hBasal _ _).mp hd
    have hx : 3 ∣ x := by omega
    have hy' : 3 ∣ y := by omega
    have ha : (0,0,z) ∈ L := by
      simpa only [Prod.mk_sub_mk, sub_self, sub_zero] using
        L.sub_mem hp ((hBasal x y).mpr ⟨hx, hy'⟩)
    exact ⟨hx, hy', (hAxial z).mp ha⟩
  · rintro ⟨hx,hy,hz⟩
    simpa only [Prod.mk_add_mk, add_zero, zero_add] using
      L.add_mem ((hBasal x y).mpr ⟨hx,hy⟩) ((hAxial z).mpr hz)

/-- A 120-degree rotation allows primitive or rhombohedral centerings.
A translation at height one generates all nontrivial cosets. -/
theorem hex_threefold_centering (L : AddSubgroup HexTriple)
    (hBasal : ∀ x y : ℤ, (x, y, 0) ∈ L ↔ 3 ∣ x ∧ 3 ∣ y)
    (hAxial : ∀ z : ℤ, (0, 0, z) ∈ L ↔ 3 ∣ z)
    (hRot : ∀ x y z : ℤ, (x, y, z) ∈ L → (-y, x - y, z) ∈ L) :
    (L : Set HexTriple) = hexPrimitive ∨
      (L : Set HexTriple) = hexCentered 1 ∨ (L : Set HexTriple) = hexCentered (-1) := by
  have hP (x y z : ℤ) (hx : 3 ∣ x) (hy : 3 ∣ y) (hz : 3 ∣ z) : (x,y,z) ∈ L := by
    simpa only [Prod.mk_add_mk, add_zero, zero_add] using
      L.add_mem ((hBasal x y).mpr ⟨hx,hy⟩) ((hAxial z).mpr hz)
  by_cases hSeed : ∃ a b : ℤ, (a,b,1) ∈ L
  · obtain ⟨a,b,hs⟩ := hSeed
    have hab : 3 ∣ a + b := by
      have hd := L.sub_mem (hRot a b 1 hs) hs
      simp only [Prod.mk_sub_mk, sub_self] at hd
      have hh := ((hBasal _ _).mp hd).1
      omega
    have hbn : ¬ 3 ∣ b := by
      intro hb
      have ha : 3 ∣ a := by omega
      have hh := L.sub_mem hs ((hBasal a b).mpr ⟨ha,hb⟩)
      have hz : 3 ∣ (1 : ℤ) := (hAxial 1).mp (by
        simpa only [Prod.mk_sub_mk, sub_self, sub_zero] using hh)
      omega
    have hx (x y z : ℤ) : (x,y,z) ∈ L ↔ 3 ∣ x - z * a ∧ 3 ∣ y - z * b := by
      have hm : (z * a,z * b,z) ∈ L := by
        simpa only [Prod.smul_mk, Int.zsmul_eq_mul, mul_one] using L.zsmul_mem hs z
      constructor
      · intro hp
        apply (hBasal _ _).mp
        simpa only [Prod.mk_sub_mk, sub_self] using L.sub_mem hp hm
      · intro hp
        have hp' := L.add_mem ((hBasal _ _).mpr hp) hm
        simpa only [Prod.mk_add_mk, sub_add_cancel, zero_add] using hp'
    have hclass (s : ℤ) (ha : 3 ∣ a + s) (hb : 3 ∣ b - s) :
        (L : Set HexTriple) = hexCentered s := by
      ext p
      rcases p with ⟨x,y,z⟩
      change (x,y,z) ∈ L ↔ 3 ∣ x + s * z ∧ 3 ∣ y - s * z
      rw [hx]
      have hza : 3 ∣ z * (a + s) := dvd_mul_of_dvd_right ha z
      have hzb : 3 ∣ z * (b - s) := dvd_mul_of_dvd_right hb z
      rw [mul_add] at hza
      rw [mul_sub] at hzb
      rw [mul_comm s z]
      constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> omega
    by_cases hb : b % 3 = 1
    · exact Or.inr (Or.inl (hclass 1 (by omega) (by omega)))
    · exact Or.inr (Or.inr (hclass (-1) (by omega) (by omega)))
  · left
    ext p
    rcases p with ⟨x,y,z⟩
    change (x,y,z) ∈ L ↔ 3 ∣ x ∧ 3 ∣ y ∧ 3 ∣ z
    refine ⟨?_, fun h => hP x y z h.1 h.2.1 h.2.2⟩
    intro hp
    have hz : 3 ∣ z := by
      by_contra hn
      apply hSeed
      by_cases hr : z % 3 = 1
      · have h := L.sub_mem hp ((hAxial (z - 1)).mpr (by omega))
        refine ⟨x,y,?_⟩
        simpa only [Prod.mk_sub_mk, sub_zero, sub_sub_cancel] using h
      · have h : (0,0,-z - 1) ∈ L := (hAxial _).mpr (by omega)
        have hn' : (-x,-y,-z) ∈ L := L.neg_mem hp
        refine ⟨-x,-y,?_⟩
        simpa only [Prod.mk_sub_mk, sub_zero, sub_sub_cancel] using L.sub_mem hn' h
    have hb : (x,y,0) ∈ L := by
      simpa only [Prod.mk_sub_mk, sub_zero, sub_self] using
        L.sub_mem hp ((hAxial _).mpr hz)
    exact ⟨((hBasal _ _).mp hb).1, ((hBasal _ _).mp hb).2, hz⟩

theorem hex_centered_basis :
    hexCentered 1 = Set.range rhombohedralHexReindex := by
  ext p
  rcases p with ⟨x,y,z⟩
  change (3 ∣ x + 1 * z ∧ 3 ∣ y - 1 * z) ↔ (x,y,z) ∈ Set.range rhombohedralHexReindex
  rw [rhombohedral_hex_range, one_mul]
  constructor <;> rintro ⟨hx,hy⟩ <;> exact ⟨hx, by omega⟩

end Coelestis.SolidState
