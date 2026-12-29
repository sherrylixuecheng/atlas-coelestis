import Coelestis.SolidState.HexagonalConventionalNormalization
import Coelestis.SolidState.HexagonalTrigonalCentering

/-!
# Tripled hexagonal grid from a discrete threefold-invariant lattice (SS-11)

The pure basal and axial points form a canonical discrete subgroup. The square
of the threefold rotation followed by negation acts as a sixty-degree rotation
on its basal slice, so sixfold normalization supplies its primitive basal and
axial periods. Summing three rotation images gives the triple axial component;
subtracting it from three times the original vector gives the triple basal
component. The resulting integer grid satisfies the hypotheses of the
threefold P/R centring classification.

Catalogue bibliography: Bravais (`bravais1850systemes`) for the lattice types
and Hahn, *International Tables for Crystallography*, Vol. A
(`hahn2006international`) for the crystallographic conventions.
-/

set_option autoImplicit false

namespace Coelestis.SolidState

/-- Embed integer triples in the threefold-scaled grid of a conventional hexagonal cell.
The primitive basal pair in the reference 120-degree coordinates is `(u,v)`, `(-v,u-v)`. -/
noncomputable def trigonalTripleCoordinates (u v c : ℝ) (p : HexTriple) : ℝ × ℝ × ℝ :=
  (((p.1 : ℝ) * u - p.2.1 * v) / 3, ((p.1 : ℝ) * v + p.2.1 * (u - v)) / 3,
    c * (p.2.2 : ℝ) / 3)

/-- Summing a point and its two nonidentity threefold rotation images gives its triple
axial projection. The triple basal projection also lies in the lattice. -/
theorem hex_threefold_triple_components (N : AddSubgroup (ℝ × ℝ × ℝ))
    (hRotate : ∀ x y z : ℝ, (x, y, z) ∈ N → (-y, x - y, z) ∈ N)
    (x y z : ℝ) (hp : (x, y, z) ∈ N) : (3 * x, 3 * y, 0) ∈ N ∧ (0, 0, 3 * z) ∈ N := by
  have ht := hRotate x y z hp
  have ht₂ : (y - x, -x, z) ∈ N := by
    have he : (- (x - y), -y - (x - y), z) = (y - x, -x, z) :=
      Prod.ext (by ring) (Prod.ext (by ring) rfl)
    exact he ▸ hRotate (-y) (x - y) z ht
  have hAxis : (0, 0, 3 * z) ∈ N := by
    have he : ((x, y, z) + (-y, x - y, z) + (y - x, -x, z)) = (0, 0, 3 * z) :=
      Prod.ext (by change x + -y + (y - x) = 0; ring)
        (Prod.ext (by change y + (x - y) + -x = 0; ring)
          (by change z + z + z = 3 * z; ring))
    exact he ▸ N.add_mem (N.add_mem hp ht) ht₂
  have hMultiple : (3 * x, 3 * y, 3 * z) ∈ N := by
    simpa only [Prod.smul_mk, zsmul_eq_mul', Int.cast_ofNat, mul_comm] using N.zsmul_mem hp 3
  exact ⟨by simpa only [Prod.mk_sub_mk, sub_zero, sub_self] using N.sub_mem hMultiple hAxis, hAxis⟩

private def pureHexTranslations (N : AddSubgroup (ℝ × ℝ × ℝ)) : AddSubgroup (ℝ × ℝ × ℝ) where
  carrier := {p | (p.1, p.2.1, 0) ∈ N ∧ (0, 0, p.2.2) ∈ N}
  zero_mem' := ⟨N.zero_mem, N.zero_mem⟩
  add_mem' := by
    rintro ⟨r, s, t⟩ ⟨x, y, z⟩ ⟨hb₁, ha₁⟩ ⟨hb₂, ha₂⟩
    exact ⟨by simpa only [Prod.mk_add_mk, add_zero] using N.add_mem hb₁ hb₂,
      by simpa only [Prod.mk_add_mk, add_zero] using N.add_mem ha₁ ha₂⟩
  neg_mem' := by
    rintro ⟨r, s, t⟩ ⟨hb, ha⟩
    exact ⟨by simpa only [Prod.neg_mk, neg_zero] using N.neg_mem hb,
      by simpa only [Prod.neg_mk, neg_zero] using N.neg_mem ha⟩

private lemma pureHexTranslations_le (N : AddSubgroup (ℝ × ℝ × ℝ)) : pureHexTranslations N ≤ N := by
  rintro ⟨x, y, z⟩ ⟨hb, ha⟩
  simpa only [Prod.mk_add_mk, zero_add, add_zero] using N.add_mem hb ha

private lemma pureHexTranslations_normalization (N : AddSubgroup (ℝ × ℝ × ℝ)) [DiscreteTopology N]
    (hBasal : ∃ x y : ℝ, (x, y, 0) ∈ N ∧ ((x, y, 0) : ℝ × ℝ × ℝ) ≠ 0)
    (hAxial : ∃ z : ℝ, (0, 0, z) ∈ N ∧ z ≠ 0)
    (hRotate : ∀ x y z : ℝ, (x, y, z) ∈ N → (-y, x - y, z) ∈ N) :
    ∃ u v c : ℝ, 0 < u ^ 2 - u * v + v ^ 2 ∧ 0 < c ∧
      (∀ x y : ℝ, (x, y, 0) ∈ N ↔ ∃ i j : ℤ, x = i * u - j * v ∧ y = i * v + j * (u - v)) ∧
      (∀ z : ℝ, (0, 0, z) ∈ N ↔ ∃ k : ℤ, z = c * k) := by
  let W := pureHexTranslations N
  let inclusion : W → N := fun p => ⟨p.val, pureHexTranslations_le N p.property⟩
  have hContinuous : Continuous inclusion := Continuous.subtype_mk continuous_subtypeVal _
  have hInjective : Function.Injective inclusion := by
    intro x y h
    apply Subtype.ext
    exact congrArg (fun p : N => p.val) h
  haveI : DiscreteTopology W := DiscreteTopology.of_continuous_injective hContinuous hInjective
  have hB : ∃ x y : ℝ, (x, y, 0) ∈ W ∧ ((x, y, 0) : ℝ × ℝ × ℝ) ≠ 0 := by
    obtain ⟨x, y, hxy, hne⟩ := hBasal
    exact ⟨x, y, ⟨hxy, N.zero_mem⟩, hne⟩
  have hA : ∃ z : ℝ, (0, 0, z) ∈ W ∧ z ≠ 0 := by
    obtain ⟨z, hz, hne⟩ := hAxial
    exact ⟨z, ⟨N.zero_mem, hz⟩, hne⟩
  have hSix (x y z : ℝ) (h : (x, y, z) ∈ W) : (x - y, x, z) ∈ W := by
    obtain ⟨hb, ha⟩ := h
    have he : - ((-(x - y), -y - (x - y), 0) : ℝ × ℝ × ℝ) = (x - y, x, 0) :=
      Prod.ext (by change -(-(x - y)) = x - y; ring)
        (Prod.ext (by change -(-y - (x - y)) = x; ring) (neg_zero : -(0 : ℝ) = 0))
    exact ⟨he ▸ N.neg_mem (hRotate (-y) (x - y) 0 (hRotate x y 0 hb)), ha⟩
  obtain ⟨u, v, c, huv, hc, hGrid⟩ := hex_sixfold_real_conventional_cell W hB hA hSix
  refine ⟨u, v, c, huv, hc, ?_, ?_⟩
  · intro x y
    constructor
    · intro hb
      obtain ⟨i, j, _, hx, hy, _⟩ := (hGrid x y 0).mp ⟨hb, N.zero_mem⟩
      refine ⟨i + j, j, ?_, ?_⟩
      · rw [hx, Int.cast_add]; ring
      · rw [hy, Int.cast_add]; ring
    · rintro ⟨i, j, hx, hy⟩
      have hp : (x, y, 0) ∈ W := by
        refine (hGrid x y 0).mpr ⟨i - j, j, 0, ?_, ?_, by simp⟩
        · rw [hx, Int.cast_sub]; ring
        · rw [hy, Int.cast_sub]; ring
      exact hp.1
  · intro z
    constructor
    · intro hz
      obtain ⟨_, _, k, _, _, hk⟩ := (hGrid 0 0 z).mp ⟨N.zero_mem, hz⟩
      exact ⟨k, hk⟩
    · rintro ⟨k, hk⟩
      have hz : (0, 0, z) ∈ W := (hGrid 0 0 z).mpr ⟨0, 0, k, by simp, by simp, hk⟩
      exact hz.2

private lemma hex_basal_combination_unique (u v x y x' y' : ℝ)
    (hPos : 0 < u ^ 2 - u * v + v ^ 2)
    (hx : x * u - y * v = x' * u - y' * v)
    (hy : x * v + y * (u - v) = x' * v + y' * (u - v)) : x = x' ∧ y = y' := by
  constructor
  · apply mul_right_cancel₀ hPos.ne'
    linear_combination (u - v) * hx + v * hy
  · apply mul_right_cancel₀ hPos.ne'
    linear_combination u * hy - v * hx

/-- An actual discrete threefold-invariant subgroup with nonzero pure basal and axial
translations admits a primitive or R-centred conventional hexagonal representation. -/
theorem hex_threefold_real_centering (N : AddSubgroup (ℝ × ℝ × ℝ)) [DiscreteTopology N]
    (hBasal : ∃ x y : ℝ, (x, y, 0) ∈ N ∧ ((x, y, 0) : ℝ × ℝ × ℝ) ≠ 0)
    (hAxial : ∃ z : ℝ, (0, 0, z) ∈ N ∧ z ≠ 0)
    (hRotate : ∀ x y z : ℝ, (x, y, z) ∈ N → (-y, x - y, z) ∈ N) :
    ∃ u v c : ℝ, 0 < u ^ 2 - u * v + v ^ 2 ∧ 0 < c ∧
      ∃ S : Set HexTriple, (S = hexPrimitive ∨ S = hexCentered 1 ∨ S = hexCentered (-1)) ∧
        (N : Set (ℝ × ℝ × ℝ)) = trigonalTripleCoordinates u v c '' S := by
  obtain ⟨u, v, c, hPos, hc, hPureBasal, hPureAxis⟩ :=
    pureHexTranslations_normalization N hBasal hAxial hRotate
  let φ : HexTriple →+ (ℝ × ℝ × ℝ) :=
    { toFun := trigonalTripleCoordinates u v c
      map_zero' := by ext <;> simp [trigonalTripleCoordinates]
      map_add' := by
        rintro ⟨i, j, k⟩ ⟨r, s, t⟩
        apply Prod.ext
        · change (((i + r : ℤ) : ℝ) * u - ((j + s : ℤ) : ℝ) * v) / 3 =
            ((i : ℝ) * u - j * v) / 3 + ((r : ℝ) * u - s * v) / 3
          push_cast; ring
        · apply Prod.ext
          · change (((i + r : ℤ) : ℝ) * v + ((j + s : ℤ) : ℝ) * (u - v)) / 3 =
              ((i : ℝ) * v + j * (u - v)) / 3 + ((r : ℝ) * v + s * (u - v)) / 3
            push_cast; ring
          · change c * ((k + t : ℤ) : ℝ) / 3 = c * (k : ℝ) / 3 + c * (t : ℝ) / 3
            push_cast; ring }
  let H := N.comap φ
  have hBasalInt (i j : ℤ) : (i, j, 0) ∈ H ↔ 3 ∣ i ∧ 3 ∣ j := by
    change (((i : ℝ) * u - j * v) / 3, ((i : ℝ) * v + j * (u - v)) / 3, c * (0 : ℝ) / 3) ∈ N ↔ _
    rw [mul_zero, zero_div, hPureBasal]
    constructor
    · rintro ⟨m, n, hx, hy⟩
      have hx' : ((i : ℝ) / 3) * u - ((j : ℝ) / 3) * v = m * u - n * v := by
        linear_combination hx
      have hy' : ((i : ℝ) / 3) * v + ((j : ℝ) / 3) * (u - v) = m * v + n * (u - v) := by
        linear_combination hy
      obtain ⟨hi, hj⟩ := hex_basal_combination_unique _ _ _ _ _ _ hPos hx' hy'
      refine ⟨⟨m, ?_⟩, ⟨n, ?_⟩⟩
      · exact_mod_cast (show (i : ℝ) = 3 * (m : ℝ) by linarith)
      · exact_mod_cast (show (j : ℝ) = 3 * (n : ℝ) by linarith)
    · rintro ⟨⟨m, rfl⟩, ⟨n, rfl⟩⟩
      refine ⟨m, n, ?_, ?_⟩ <;> push_cast <;> ring
  have hAxialInt (k : ℤ) : (0, 0, k) ∈ H ↔ 3 ∣ k := by
    change (((0 : ℝ) * u - 0 * v) / 3, ((0 : ℝ) * v + 0 * (u - v)) / 3, c * (k : ℝ) / 3) ∈ N ↔ _
    simp only [zero_mul, sub_zero, add_zero, zero_div, hPureAxis]
    constructor
    · rintro ⟨n, hn⟩
      refine ⟨n, ?_⟩
      have he : (k : ℝ) = 3 * (n : ℝ) := by
        apply mul_left_cancel₀ hc.ne'
        linear_combination 3 * hn
      exact_mod_cast he
    · rintro ⟨n, rfl⟩
      exact ⟨n, by push_cast; ring⟩
  have hRotateInt (i j k : ℤ) (hp : (i, j, k) ∈ H) : (-j, i - j, k) ∈ H := by
    change trigonalTripleCoordinates u v c (i, j, k) ∈ N at hp
    change trigonalTripleCoordinates u v c (-j, i - j, k) ∈ N
    have he : trigonalTripleCoordinates u v c (-j, i - j, k) =
        (-(((i : ℝ) * v + j * (u - v)) / 3),
          ((i : ℝ) * u - j * v) / 3 - ((i : ℝ) * v + j * (u - v)) / 3, c * (k : ℝ) / 3) := by
      apply Prod.ext
      · dsimp [trigonalTripleCoordinates]; push_cast; ring
      · apply Prod.ext
        · dsimp [trigonalTripleCoordinates]; push_cast; ring
        · rfl
    rw [he]
    exact hRotate _ _ _ hp
  have hClass := hex_threefold_centering H hBasalInt hAxialInt hRotateInt
  refine ⟨u, v, c, hPos, hc, (H : Set HexTriple), hClass, ?_⟩
  ext p
  constructor
  · rcases p with ⟨x, y, z⟩
    intro hp
    obtain ⟨hb, ha⟩ := hex_threefold_triple_components N hRotate x y z hp
    obtain ⟨i, j, hx, hy⟩ := (hPureBasal (3 * x) (3 * y)).mp hb
    obtain ⟨k, hz⟩ := (hPureAxis (3 * z)).mp ha
    have he : trigonalTripleCoordinates u v c (i, j, k) = (x, y, z) := by
      apply Prod.ext
      · dsimp [trigonalTripleCoordinates]; linarith
      · apply Prod.ext
        · dsimp [trigonalTripleCoordinates]; linarith
        · dsimp [trigonalTripleCoordinates]; linarith
    refine ⟨(i, j, k), ?_, he⟩
    change trigonalTripleCoordinates u v c (i, j, k) ∈ N
    rwa [he]
  · rintro ⟨q, hq, rfl⟩
    exact hq

end Coelestis.SolidState
