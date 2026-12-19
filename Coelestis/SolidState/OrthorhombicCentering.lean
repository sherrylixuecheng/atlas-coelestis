import Mathlib

/-!
# SS-11 · Orthorhombic conventional-cell centering

In coordinates normalized by the three axial periods, subtracting each sign
reflection forces twice every coordinate to be integral. In doubled coordinates,
reduce the additive subgroup modulo two. Primitive axis periods exclude all
three weight-one residues. Two distinct face centers force the third, while a
body center excludes any face center. Cycling the axes identifies A, B and C.
This classifies the centering patterns P, C, I, F, without asserting that every
three-dimensional Bravais lattice has orthorhombic holohedry.
-/

set_option autoImplicit false
namespace Coelestis.SolidState

abbrev OrthoParity := Fin 2 × Fin 2 × Fin 2

def orthoP : Set OrthoParity := {0}
def orthoC : Set OrthoParity := {0, (1, 1, 0)}
def orthoI : Set OrthoParity := {0, (1, 1, 1)}
def orthoF : Set OrthoParity := {0, (1, 1, 0), (1, 0, 1), (0, 1, 1)}

def orthoCycle (x : OrthoParity) : OrthoParity := (x.2.1, x.2.2, x.1)

/-- The conventional cell is normalized so that every pure axial translation
has integral coordinate. -/
theorem orthorhombic_half_grid (L : AddSubgroup (ℝ × ℝ × ℝ))
    (hx : ∀ a : ℝ, (a, 0, 0) ∈ L → ∃ i : ℤ, a = i)
    (hy : ∀ b : ℝ, (0, b, 0) ∈ L → ∃ j : ℤ, b = j)
    (hz : ∀ c : ℝ, (0, 0, c) ∈ L → ∃ k : ℤ, c = k)
    (a b c : ℝ) (h : (a,b,c) ∈ L) (hrx : (-a,b,c) ∈ L)
    (hry : (a,-b,c) ∈ L) (hrz : (a,b,-c) ∈ L) :
    (∃ i : ℤ, 2 * a = i) ∧ (∃ j : ℤ, 2 * b = j) ∧ (∃ k : ℤ, 2 * c = k) := by
  refine ⟨hx _ ?_, hy _ ?_, hz _ ?_⟩
  · have ha := L.sub_mem h hrx
    simp only [Prod.mk_sub_mk] at ha
    simpa only [sub_neg_eq_add, sub_self, two_mul] using ha
  · simpa only [Prod.mk_sub_mk, sub_neg_eq_add, sub_self, two_mul] using L.sub_mem h hry
  · simpa only [Prod.mk_sub_mk, sub_neg_eq_add, sub_self, two_mul] using L.sub_mem h hrz

/-- Classify the quotient by conventional translations. A single occupied face
pair is listed in each axial orientation, to be identified by axis cycling. -/
theorem orthorhombic_centering_cases (S : Set OrthoParity) (h0 : 0 ∈ S)
    (hadd : ∀ u ∈ S, ∀ v ∈ S, u + v ∈ S)
    (hx : (1,0,0) ∉ S) (hy : (0,1,0) ∉ S) (hz : (0,0,1) ∉ S) :
    S = orthoP ∨ S = orthoC ∨ S = {0, (1,0,1)} ∨ S = {0, (0,1,1)} ∨
      S = orthoI ∨ S = orthoF := by
  classical
  have hab : (1,1,0) ∈ S → (1,0,1) ∈ S → (0,1,1) ∈ S :=
    fun a b => hadd _ a _ b
  have hac : (1,1,0) ∈ S → (0,1,1) ∈ S → (1,0,1) ∈ S :=
    fun a c => hadd _ a _ c
  have hbc : (1,0,1) ∈ S → (0,1,1) ∈ S → (1,1,0) ∈ S :=
    fun b c => hadd _ b _ c
  have he (U : Set OrthoParity) (hu0 : (0,0,0) ∈ U)
      (hux : (1,0,0) ∉ U) (huy : (0,1,0) ∉ U) (huz : (0,0,1) ∉ U)
      (ha : (1,1,0) ∈ S ↔ (1,1,0) ∈ U) (hb : (1,0,1) ∈ S ↔ (1,0,1) ∈ U)
      (hc : (0,1,1) ∈ S ↔ (0,1,1) ∈ U) (hd : (1,1,1) ∈ S ↔ (1,1,1) ∈ U) : S = U := by
    apply Set.ext
    rintro ⟨i,j,k⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> first
        | exact Iff.intro (fun _ => hu0) (fun _ => h0)
        | exact iff_of_false hx hux
        | exact iff_of_false hy huy
        | exact iff_of_false hz huz
        | exact ha
        | exact hb
        | exact hc
        | exact hd
  by_cases d : (1,1,1) ∈ S
  · have a : (1,1,0) ∉ S := fun h => hz (hadd _ d _ h)
    have b : (1,0,1) ∉ S := fun h => hy (hadd _ d _ h)
    have c : (0,1,1) ∉ S := fun h => hx (hadd _ d _ h)
    right; right; right; right; left
    apply he <;> simp [orthoI, a, b, c, d, show (0 : OrthoParity) = (0,0,0) from rfl]
  by_cases a : (1,1,0) ∈ S
  · by_cases b : (1,0,1) ∈ S
    · right; right; right; right; right
      apply he <;> simp [orthoF, a, b, hab a b, d, show (0 : OrthoParity) = (0,0,0) from rfl]
    · have c : (0,1,1) ∉ S := fun h => b (hac a h)
      right; left
      apply he <;> simp [orthoC, a, b, c, d, show (0 : OrthoParity) = (0,0,0) from rfl]
  · by_cases b : (1,0,1) ∈ S
    · have c : (0,1,1) ∉ S := fun h => a (hbc b h)
      right; right; left
      apply he <;> simp [a, b, c, d, show (0 : OrthoParity) = (0,0,0) from rfl]
    · by_cases c : (0,1,1) ∈ S
      · right; right; right; left
        apply he <;> simp [a, b, c, d, show (0 : OrthoParity) = (0,0,0) from rfl]
      · left
        apply he <;> simp [orthoP, a, b, c, d, show (0 : OrthoParity) = (0,0,0) from rfl]

/-- Cycling the conventional axes reduces the three face-pair orientations to C. -/
theorem orthorhombic_centering (S : Set OrthoParity) (h0 : 0 ∈ S)
    (hadd : ∀ u ∈ S, ∀ v ∈ S, u + v ∈ S)
    (hx : (1,0,0) ∉ S) (hy : (0,1,0) ∉ S) (hz : (0,0,1) ∉ S) :
    S = orthoP ∨ S = orthoI ∨ S = orthoF ∨ S = orthoC ∨
      orthoCycle '' S = orthoC ∨ orthoCycle '' (orthoCycle '' S) = orthoC := by
  rcases orthorhombic_centering_cases S h0 hadd hx hy hz with h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · right; right; right; right; right
    rw [h, Set.image_insert_eq, Set.image_singleton, Set.image_insert_eq, Set.image_singleton]
    rfl
  · right; right; right; right; left
    rw [h, Set.image_insert_eq, Set.image_singleton]
    rfl
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))

/-- Half-cell representatives in conventional coordinates. -/
noncomputable def orthoHalf (u : Fin 2) : ℝ := if u = 0 then 0 else 1 / 2

noncomputable def orthoSite (u : OrthoParity) : ℝ × ℝ × ℝ :=
  (orthoHalf u.1, orthoHalf u.2.1, orthoHalf u.2.2)

def orthoCenters (L : AddSubgroup (ℝ × ℝ × ℝ)) : Set OrthoParity :=
  {u | orthoSite u ∈ L}

private lemma ortho_carry (i j : Fin 2) :
    ∃ k : ℤ, orthoHalf i + orthoHalf j - orthoHalf (i + j) = k := by
  fin_cases i <;> fin_cases j
  · exact ⟨0, by norm_num [orthoHalf]⟩
  · exact ⟨0, by norm_num [orthoHalf]⟩
  · exact ⟨0, by norm_num [orthoHalf]⟩
  · exact ⟨1, by norm_num [orthoHalf, show (1 : Fin 2) + 1 = 0 by decide]⟩

/-- Closure modulo conventional translations follows from the real lattice
subgroup. Primitive axis periods rule out the three axial half-translations. -/
theorem orthorhombic_lattice_centering (L : AddSubgroup (ℝ × ℝ × ℝ))
    (hperiod : ∀ i j k : ℤ, ((i : ℝ), (j : ℝ), (k : ℝ)) ∈ L)
    (hx : (1/2,0,0) ∉ L) (hy : (0,1/2,0) ∉ L) (hz : (0,0,1/2) ∉ L) :
    orthoCenters L = orthoP ∨ orthoCenters L = orthoI ∨ orthoCenters L = orthoF ∨
      orthoCenters L = orthoC ∨ orthoCycle '' orthoCenters L = orthoC ∨
      orthoCycle '' (orthoCycle '' orthoCenters L) = orthoC := by
  apply orthorhombic_centering
  · exact L.zero_mem
  · intro u hu v hv
    obtain ⟨i, hi⟩ := ortho_carry u.1 v.1
    obtain ⟨j, hj⟩ := ortho_carry u.2.1 v.2.1
    obtain ⟨k, hk⟩ := ortho_carry u.2.2 v.2.2
    have he : orthoSite u + orthoSite v - orthoSite (u + v) =
        ((i : ℝ), (j : ℝ), (k : ℝ)) := Prod.ext hi (Prod.ext hj hk)
    have hmem := hperiod i j k
    rw [← he] at hmem
    have huv : orthoSite u + orthoSite v ∈ L := L.add_mem hu hv
    change orthoSite (u + v) ∈ L
    simpa only [sub_sub_cancel] using L.sub_mem huv hmem
  · exact hx
  · exact hy
  · exact hz

end Coelestis.SolidState
