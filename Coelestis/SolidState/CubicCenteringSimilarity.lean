import Coelestis.SolidState.OrthorhombicCentering

/-!
# Similarity distinguishes primitive, body-centred and face-centred cubic grids (SS-11)

The grids use doubled conventional cubic coordinates. Their coordinates are integers,
and the residues modulo two prescribe the centring. A similarity sends the set of
shortest nonzero lattice vectors bijectively onto the shortest shell of the image
lattice. The shell sizes distinguish the three cubic centring types.
-/

set_option autoImplicit false

namespace Coelestis.SolidState

/-- The squared Euclidean length of a Cartesian coordinate triple. -/
def cubicSquaredRadius (p : ℝ × ℝ × ℝ) : ℝ :=
  p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2

/-- The three residues of a doubled conventional coordinate triple. -/
def cubicCoordinateResidues (p : ℤ × ℤ × ℤ) : OrthoParity :=
  let residue (n : ℤ) : Fin 2 := if n % 2 = 0 then 0 else 1
  (residue p.1, residue p.2.1, residue p.2.2)

/-- The grid in doubled conventional coordinates, with the prescribed centring cosets. -/
def cubicDoubledGrid (S : Set OrthoParity) : Set (ℝ × ℝ × ℝ) :=
  (fun p : ℤ × ℤ × ℤ => ((p.1 : ℝ), (p.2.1 : ℝ), (p.2.2 : ℝ))) ''
    {p | cubicCoordinateResidues p ∈ S}

/-- Vectors of least positive length in a Cartesian grid. -/
def cubicShortestShell (L : Set (ℝ × ℝ × ℝ)) : Set (ℝ × ℝ × ℝ) :=
  {x | x ∈ L ∧ x ≠ 0 ∧ ∀ y ∈ L, y ≠ 0 → cubicSquaredRadius x ≤ cubicSquaredRadius y}

/-- A similarity mapping a lattice onto a lattice maps the full shortest shell onto the
full shortest shell, with a positive squared scale factor. -/
theorem cubic_shortest_shell_similarity (L K : Set (ℝ × ℝ × ℝ))
    (e : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ × ℝ)) (s : ℝ) (hPos : 0 < s)
    (hScale : ∀ x, cubicSquaredRadius (e x) = s * cubicSquaredRadius x)
    (hGrid : e '' L = K) : e '' cubicShortestShell L = cubicShortestShell K := by
  have hNonzero (x : ℝ × ℝ × ℝ) : e x ≠ 0 ↔ x ≠ 0 := by
    constructor
    · intro hx he
      exact hx (he.symm ▸ e.map_zero)
    · intro hx he
      exact hx (e.injective (he.trans e.map_zero.symm))
  ext z
  constructor
  · rintro ⟨x, ⟨hx, hx0, hxMin⟩, rfl⟩
    have hxK : e x ∈ K := by
      rw [← hGrid]
      exact ⟨x, hx, rfl⟩
    refine ⟨hxK, (hNonzero x).mpr hx0, ?_⟩
    intro y hy hy0
    rw [← hGrid] at hy
    obtain ⟨w, hw, rfl⟩ := hy
    rw [hScale, hScale]
    exact mul_le_mul_of_nonneg_left (hxMin w hw ((hNonzero w).mp hy0)) hPos.le
  · rintro ⟨hz, hz0, hzMin⟩
    rw [← hGrid] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    refine ⟨x, ⟨hx, (hNonzero x).mp hz0, ?_⟩, rfl⟩
    intro y hy hy0
    have hyK : e y ∈ K := by
      rw [← hGrid]
      exact ⟨y, hy, rfl⟩
    have h := hzMin (e y) hyK ((hNonzero y).mpr hy0)
    rw [hScale, hScale] at h
    by_contra! hRev
    exact (not_lt_of_ge h) (mul_lt_mul_of_pos_left hRev hPos)

private def castCubic (p : ℤ × ℤ × ℤ) : ℝ × ℝ × ℝ :=
  ((p.1 : ℝ), (p.2.1 : ℝ), (p.2.2 : ℝ))

private def intRadius (p : ℤ × ℤ × ℤ) : ℤ :=
  p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2

private def boundedCubic (p : Fin 5 × Fin 5 × Fin 5) : ℤ × ℤ × ℤ :=
  ((p.1.val : ℤ) - 2, (p.2.1.val : ℤ) - 2, (p.2.2.val : ℤ) - 2)

private lemma castCubic_injective : Function.Injective castCubic := by
  intro x y he
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) he
  have h₃ := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) he
  change (x.1 : ℝ) = y.1 at h₁
  change (x.2.1 : ℝ) = y.2.1 at h₂
  change (x.2.2 : ℝ) = y.2.2 at h₃
  exact Prod.ext (Int.cast_inj.mp h₁) (Prod.ext (Int.cast_inj.mp h₂) (Int.cast_inj.mp h₃))

private lemma boundedCubic_injective : Function.Injective boundedCubic := by
  intro x y he
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg (fun p : ℤ × ℤ × ℤ => p.2.1) he
  have h₃ := congrArg (fun p : ℤ × ℤ × ℤ => p.2.2) he
  dsimp only [boundedCubic] at h₁ h₂ h₃
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))

private lemma cubicSquaredRadius_cast (p : ℤ × ℤ × ℤ) :
    cubicSquaredRadius (castCubic p) = (intRadius p : ℝ) := by
  simp only [cubicSquaredRadius, castCubic, intRadius, Int.cast_add, Int.cast_pow]

private lemma intRadius_zero_iff (p : ℤ × ℤ × ℤ) : intRadius p = 0 ↔ p = 0 := by
  constructor
  · intro hp
    change p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 0 at hp
    have h₁ : p.1 ^ 2 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2.1, sq_nonneg p.2.2]
    have h₂ : p.2.1 ^ 2 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2.1, sq_nonneg p.2.2]
    have h₃ : p.2.2 ^ 2 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2.1, sq_nonneg p.2.2]
    exact Prod.ext ((pow_eq_zero_iff (by decide)).mp h₁)
      (Prod.ext ((pow_eq_zero_iff (by decide)).mp h₂) ((pow_eq_zero_iff (by decide)).mp h₃))
  · rintro rfl
    rfl

private lemma boundedCubic_covers (p : ℤ × ℤ × ℤ) (hp : intRadius p ≤ 4) :
    ∃ q, boundedCubic q = p := by
  change p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 4 at hp
  have hDecode (t : ℤ) (ht : t ^ 2 ≤ 4) : ∃ i : Fin 5, (i.val : ℤ) - 2 = t := by
    have hLower : -2 ≤ t := by
      by_contra! hn
      have ht' : t ≤ -3 := by omega
      nlinarith [sq_nonneg (t + 3)]
    have hUpper : t ≤ 2 := by
      by_contra! hn
      have ht' : 3 ≤ t := by omega
      nlinarith [sq_nonneg (t - 3)]
    exact ⟨⟨(t + 2).toNat, by omega⟩, by dsimp; omega⟩
  obtain ⟨i, hi⟩ := hDecode p.1 (by nlinarith [sq_nonneg p.2.1, sq_nonneg p.2.2])
  obtain ⟨j, hj⟩ := hDecode p.2.1 (by nlinarith [sq_nonneg p.1, sq_nonneg p.2.2])
  obtain ⟨k, hk⟩ := hDecode p.2.2 (by nlinarith [sq_nonneg p.1, sq_nonneg p.2.1])
  exact ⟨(i, j, k), Prod.ext hi (Prod.ext hj hk)⟩

private def boundedCubicShell (A : Finset OrthoParity) (m : ℤ) :
    Finset (Fin 5 × Fin 5 × Fin 5) :=
  Finset.univ.filter fun q => cubicCoordinateResidues (boundedCubic q) ∈ A ∧
    intRadius (boundedCubic q) = m

private lemma cubic_shell_count (A : Finset OrthoParity) (m : ℤ) (n : ℕ)
    (hm : 0 < m) (hBound : m ≤ 4) (hn : 0 < n)
    (hChecked : ∀ q : Fin 5 × Fin 5 × Fin 5, cubicCoordinateResidues (boundedCubic q) ∈ A →
      intRadius (boundedCubic q) ≠ 0 → m ≤ intRadius (boundedCubic q))
    (hCard : (boundedCubicShell A m).card = n) :
    (cubicShortestShell (cubicDoubledGrid ↑A)).ncard = n := by
  have hCastZero : castCubic 0 = 0 := by simp [castCubic]
  have hMin (p : ℤ × ℤ × ℤ) (ha : cubicCoordinateResidues p ∈ A) (hp : p ≠ 0) :
      m ≤ intRadius p := by
    by_cases hSmall : intRadius p ≤ 4
    · obtain ⟨q, rfl⟩ := boundedCubic_covers p hSmall
      exact hChecked q ha (mt (intRadius_zero_iff _).mp hp)
    · omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rwa [hCard] : 0 < (boundedCubicShell A m).card)
  have hw' := (Finset.mem_filter.mp hw).2
  have hwGrid : castCubic (boundedCubic w) ∈ cubicDoubledGrid ↑A := ⟨_, hw'.1, rfl⟩
  have hw0 : castCubic (boundedCubic w) ≠ 0 := by
    intro hz
    have hz' := castCubic_injective (hz.trans hCastZero.symm)
    have := (intRadius_zero_iff _).mpr hz'
    omega
  have hShell : cubicShortestShell (cubicDoubledGrid ↑A) =
      (castCubic ∘ boundedCubic) '' (↑(boundedCubicShell A m) : Set (Fin 5 × Fin 5 × Fin 5)) := by
    ext x
    constructor
    · rintro ⟨hx, hx0, hxMin⟩
      obtain ⟨p, hp, rfl⟩ := hx
      have hUpper : cubicSquaredRadius (castCubic p) ≤
          cubicSquaredRadius (castCubic (boundedCubic w)) := hxMin _ hwGrid hw0
      rw [cubicSquaredRadius_cast, cubicSquaredRadius_cast, hw'.2] at hUpper
      have hp0 : p ≠ 0 := by
        rintro rfl
        exact hx0 hCastZero
      have hLower := hMin p hp hp0
      have hUpper' : intRadius p ≤ m := by exact_mod_cast hUpper
      have hEq : intRadius p = m := le_antisymm hUpper' hLower
      obtain ⟨q, rfl⟩ := boundedCubic_covers p (hUpper'.trans hBound)
      exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp, hEq⟩, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      have hq' := (Finset.mem_filter.mp hq).2
      refine ⟨⟨_, hq'.1, rfl⟩, ?_, ?_⟩
      · intro he
        have hz := castCubic_injective (he.trans hCastZero.symm)
        have := (intRadius_zero_iff _).mpr hz
        omega
      · rintro _ ⟨p, hp, rfl⟩ hp0
        have hp0' : p ≠ 0 := by
          rintro rfl
          exact hp0 hCastZero
        change cubicSquaredRadius (castCubic (boundedCubic q)) ≤ cubicSquaredRadius (castCubic p)
        rw [cubicSquaredRadius_cast, cubicSquaredRadius_cast, hq'.2]
        exact_mod_cast hMin p hp hp0'
  rw [hShell, Set.ncard_image_of_injective _ (castCubic_injective.comp boundedCubic_injective),
    Set.ncard_coe_finset, hCard]

private def cubicPResidues : Finset OrthoParity := {0}
private def cubicIResidues : Finset OrthoParity := {0, (1, 1, 1)}
private def cubicFResidues : Finset OrthoParity := {0, (1, 1, 0), (1, 0, 1), (0, 1, 1)}

/-- The shortest shells of the three cubic centring types contain 6, 8 and 12 vectors. -/
theorem cubic_centering_shortest_shell_counts :
    (cubicShortestShell (cubicDoubledGrid orthoP)).ncard = 6 ∧
    (cubicShortestShell (cubicDoubledGrid orthoI)).ncard = 8 ∧
    (cubicShortestShell (cubicDoubledGrid orthoF)).ncard = 12 := by
  have hP : (↑cubicPResidues : Set OrthoParity) = orthoP := by simp [cubicPResidues, orthoP]
  have hI : (↑cubicIResidues : Set OrthoParity) = orthoI := by simp [cubicIResidues, orthoI]
  have hF : (↑cubicFResidues : Set OrthoParity) = orthoF := by simp [cubicFResidues, orthoF]
  rw [← hP, ← hI, ← hF]
  exact ⟨cubic_shell_count cubicPResidues 4 6 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel),
    cubic_shell_count cubicIResidues 3 8 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel),
    cubic_shell_count cubicFResidues 2 12 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)⟩

/-- Distinct cubic centring types cannot be carried onto each other by a similarity. -/
theorem cubic_centering_distinct_up_to_similarity (S T : Set OrthoParity)
    (hS : S = orthoP ∨ S = orthoI ∨ S = orthoF)
    (hT : T = orthoP ∨ T = orthoI ∨ T = orthoF) (hDistinct : S ≠ T)
    (e : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ × ℝ)) (s : ℝ) (hPos : 0 < s)
    (hScale : ∀ x, cubicSquaredRadius (e x) = s * cubicSquaredRadius x) :
    e '' cubicDoubledGrid S ≠ cubicDoubledGrid T := by
  intro hGrid
  have hShell := cubic_shortest_shell_similarity _ _ e s hPos hScale hGrid
  have hCard := congrArg Set.ncard hShell
  rw [Set.ncard_image_of_injective _ e.injective] at hCard
  obtain ⟨hP, hI, hF⟩ := cubic_centering_shortest_shell_counts
  rcases hS with rfl | rfl | rfl <;> rcases hT with rfl | rfl | rfl <;>
    first | exact hDistinct rfl | simp [hP, hI, hF] at hCard

end Coelestis.SolidState
