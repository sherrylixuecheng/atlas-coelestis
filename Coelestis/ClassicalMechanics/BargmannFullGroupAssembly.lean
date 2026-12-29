import CoelestisShared.ClassicalMechanics.RealCocycleExtension
import Coelestis.ClassicalMechanics.BargmannGalileanCocycle

/-!
# The Bargmann mass extension of the full Galilean group

The normalized mass cocycle gives a concrete extension of the Physlib
Galilean group, including its rotations and time translations, by the
additive real line. The kernel is central. In positive spatial dimension
this extension splits exactly at zero mass, and an isomorphism fixing the
kernel and base exists exactly for equal masses. The commutator of an
actual Galilean boost and spatial translation gives the signed mass
pairing in the central coordinate. The statement concerns these concrete
extensions of abstract groups. General cohomology classification and
Lie group structure are separate.

Catalogue id: CM-21. Writer: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics

/-- The full Galilean mass extension has central kernel and splits exactly
at zero mass in positive spatial dimension. -/
theorem bargmann_full_group_extension {d : ℕ} (m : ℝ) :
    ∃ c : RealCentralCocycle (GalileanGroup d), c.value = bargmannCochain m ∧
      (∀ z : Multiplicative ℝ, ∀ e : RealCocycleExtensionElement c,
        Commute ((realCocycleGroupExtension c).inl z) e) ∧
      (0 < d → (Nonempty (realCocycleGroupExtension c).Splitting ↔ m = 0)) := by
  let c : RealCentralCocycle (GalileanGroup d) :=
    { value := bargmannCochain m
      one_left := fun g => by simp [bargmannCochain]
      one_right := fun g => by simp [bargmannCochain, Time.zero_val]
      cocycle := bargmannCochain_cocycle m }
  let S := realCocycleGroupExtension c
  have hc : c.value = bargmannCochain m := rfl
  refine ⟨c, hc, ?_, ?_⟩
  · intro z e
    show S.inl z * e = e * S.inl z
    apply RealCocycleExtensionElement.ext
    · change 1 * e.base = e.base * 1
      rw [one_mul, mul_one]
    · change Multiplicative.toAdd z + e.central + c.value 1 e.base =
        e.central + Multiplicative.toAdd z + c.value e.base 1
      rw [c.one_left, c.one_right, add_zero, add_zero, add_comm]
  · intro hd
    constructor
    · rintro ⟨s⟩
      have hBase (g : GalileanGroup d) : (s g).base = g := s.rightHom_splitting g
      apply (bargmannCochain_coboundary_iff hd m).mp
      refine ⟨fun g => -(s g).central, fun g h => ?_⟩
      have hMul := congrArg (fun e : RealCocycleExtensionElement c => e.central) (map_mul s g h)
      change (s (g * h)).central =
        (s g).central + (s h).central + c.value (s g).base (s h).base at hMul
      rw [hBase, hBase, hc] at hMul
      change bargmannCochain m g h = -(s g).central + -(s h).central - -(s (g * h)).central
      linarith only [hMul]
    · intro hm
      refine ⟨{ toFun := fun g => ⟨g, 0⟩
                map_one' := rfl
                map_mul' := ?_
                rightInverse_rightHom := fun _ => rfl }⟩
      intro g h
      apply RealCocycleExtensionElement.ext
      · rfl
      · change 0 = 0 + 0 + c.value g h
        simp [hc, hm, bargmannCochain]

/-- Equivalences of the concrete extensions fixing the kernel and base
distinguish their masses in positive spatial dimension. -/
theorem bargmann_full_group_extension_equiv_iff {d : ℕ} (hd : 0 < d) {m m' : ℝ}
    (c c' : RealCentralCocycle (GalileanGroup d))
    (hc : c.value = bargmannCochain m) (hc' : c'.value = bargmannCochain m') :
    Nonempty ((realCocycleGroupExtension c).Equiv (realCocycleGroupExtension c')) ↔ m = m' := by
  let S := realCocycleGroupExtension c
  let S' := realCocycleGroupExtension c'
  constructor
  · rintro ⟨F⟩
    have hBase (e : RealCocycleExtensionElement c) : (F e).base = e.base := F.rightHom_map e
    let β (g : GalileanGroup d) := (F (⟨g, 0⟩ : RealCocycleExtensionElement c)).central
    have hFactor (e : RealCocycleExtensionElement c) :
        e = S.inl (Multiplicative.ofAdd e.central) * ⟨e.base, 0⟩ := by
      apply RealCocycleExtensionElement.ext
      · change e.base = 1 * e.base
        rw [one_mul]
      · change e.central = e.central + 0 + c.value 1 e.base
        rw [c.one_left, add_zero, add_zero]
    have hCentral (e : RealCocycleExtensionElement c) :
        (F e).central = e.central + β e.base := by
      calc
        _ = (F (S.inl (Multiplicative.ofAdd e.central) * ⟨e.base, 0⟩)).central :=
          congrArg (fun u => (F u).central) (hFactor e)
        _ = _ := by
          rw [map_mul, F.map_inl]
          change e.central + β e.base +
              c'.value 1 (F (⟨e.base, 0⟩ : RealCocycleExtensionElement c)).base = _
          rw [c'.one_left, add_zero]
    apply bargmannCochain_mass_injective hd m m'
    refine ⟨β, fun g h => ?_⟩
    let x : RealCocycleExtensionElement c := ⟨g, 0⟩
    let y : RealCocycleExtensionElement c := ⟨h, 0⟩
    have hMul := congrArg (fun e : RealCocycleExtensionElement c' => e.central) (map_mul F x y)
    change (F (x * y)).central =
      (F x).central + (F y).central + c'.value (F x).base (F y).base at hMul
    rw [hCentral (x * y), hBase x, hBase y] at hMul
    change (0 + 0 + c.value g h) + β (g * h) = β g + β h + c'.value g h at hMul
    rw [hc, hc'] at hMul
    linarith only [hMul]
  · intro hm
    subst m'
    have hcc : c = c' := RealCentralCocycle.ext (hc.trans hc'.symm)
    subst c'
    exact ⟨GroupExtension.Equiv.refl _⟩

/-- The signed commutator of an active Galilean boost and a spatial
translation equals the central mass pairing. -/
theorem bargmann_full_group_boost_translation_commutator {d : ℕ} {m : ℝ}
    (c : RealCentralCocycle (GalileanGroup d)) (hc : c.value = bargmannCochain m)
    (v a : EuclideanSpace ℝ (Fin d)) :
    let b : RealCocycleExtensionElement c := ⟨⟨1, v, 0, 0⟩, 0⟩
    let t : RealCocycleExtensionElement c := ⟨GalileanGroup.ofSpaceTranslation a, 0⟩
    b * t * b⁻¹ * t⁻¹ = (realCocycleGroupExtension c).inl
      (Multiplicative.ofAdd (m * inner ℝ v a)) := by
  let b : RealCocycleExtensionElement c := ⟨⟨1, v, 0, 0⟩, 0⟩
  let t : RealCocycleExtensionElement c := ⟨GalileanGroup.ofSpaceTranslation a, 0⟩
  let z := (realCocycleGroupExtension c).inl (Multiplicative.ofAdd (m * inner ℝ v a))
  have hBase : b.base * t.base = t.base * b.base := by
    apply GalileanGroup.ext <;> simp [b, t]
  have hForward : c.value b.base t.base = m * inner ℝ v a := by
    rw [hc]
    simp [b, t, bargmannCochain, Time.zero_val]
  have hReverse : c.value t.base b.base = 0 := by
    rw [hc]
    simp [b, t, bargmannCochain, Time.zero_val]
  have hTwist : b * t = z * (t * b) := by
    apply RealCocycleExtensionElement.ext
    · change b.base * t.base = 1 * (t.base * b.base)
      rw [one_mul, hBase]
    · change 0 + 0 + c.value b.base t.base =
        m * inner ℝ v a + (0 + 0 + c.value t.base b.base) + c.value 1 (t.base * b.base)
      rw [hForward, hReverse, c.one_left]
      simp only [add_zero, zero_add]
  change b * t * b⁻¹ * t⁻¹ = z
  rw [hTwist]
  simp [mul_assoc]

end Coelestis.ClassicalMechanics
