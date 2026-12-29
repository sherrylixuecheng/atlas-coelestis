import CoelestisShared.ClassicalMechanics.RealCocycleExtension
import CoelestisStatements.ClassicalMechanics.BargmannGalileanCocycle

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
  sorry

/-- Equivalences of the concrete extensions fixing the kernel and base
distinguish their masses in positive spatial dimension. -/
theorem bargmann_full_group_extension_equiv_iff {d : ℕ} (hd : 0 < d) {m m' : ℝ}
    (c c' : RealCentralCocycle (GalileanGroup d))
    (hc : c.value = bargmannCochain m) (hc' : c'.value = bargmannCochain m') :
    Nonempty ((realCocycleGroupExtension c).Equiv (realCocycleGroupExtension c')) ↔ m = m' := by
  sorry

/-- The signed commutator of an active Galilean boost and a spatial
translation equals the central mass pairing. -/
theorem bargmann_full_group_boost_translation_commutator {d : ℕ} {m : ℝ}
    (c : RealCentralCocycle (GalileanGroup d)) (hc : c.value = bargmannCochain m)
    (v a : EuclideanSpace ℝ (Fin d)) :
    let b : RealCocycleExtensionElement c := ⟨⟨1, v, 0, 0⟩, 0⟩
    let t : RealCocycleExtensionElement c := ⟨GalileanGroup.ofSpaceTranslation a, 0⟩
    b * t * b⁻¹ * t⁻¹ = (realCocycleGroupExtension c).inl
      (Multiplicative.ofAdd (m * inner ℝ v a)) := by
  sorry

end Coelestis.ClassicalMechanics
