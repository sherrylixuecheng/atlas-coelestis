import Mathlib
import Coelestis.QuantumFieldTheory.WignerOrbitInduction

/-!
# QF-02 · Independence of the Wigner orbit section

Changing the boosts used to select an orbit section changes the cocycle
by a little-group coboundary. The pointwise fiber isometries then
intertwine the two induced wavefunction actions. Measurability and
irreducibility/classification of the relativistic representations are
separate.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

/-- Two orbit sections at the same point differ on the right by this little-group element. -/
def wignerSectionChange {G X : Type*} [Group G] [MulAction G X]
    (o : X) (s t : X → G) (hs : ∀ x, s x • o = x) (ht : ∀ x, t x • o = x)
    (x : X) : MulAction.stabilizer G o :=
  ⟨(t x)⁻¹ * s x, by
    change ((t x)⁻¹ * s x) • o = o
    rw [mul_smul, hs, inv_smul_eq_iff, ht]⟩
theorem wigner_section_change_cocycle {G X : Type*} [Group G] [MulAction G X]
    (o : X) (s t : X → G) (hs : ∀ x, s x • o = x) (ht : ∀ x, t x • o = x)
    (g : G) (x : X) :
    wignerSectionChange o s t hs ht (g • x) * wignerOrbitCocycle o s hs g x =
      wignerOrbitCocycle o t ht g x * wignerSectionChange o s t hs ht x := by
  apply Subtype.ext
  simp only [Subgroup.coe_mul, wignerSectionChange, wignerOrbitCocycle]
  group

theorem wigner_section_change_intertwines {G X V : Type*} [Group G] [MulAction G X]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    (o : X) (s t : X → G) (hs : ∀ x, s x • o = x) (ht : ∀ x, t x • o = x)
    (ρ : MulAction.stabilizer G o →* (V ≃ₗᵢ[ℂ] V)) (g : G) (f : X → V) (x : X) :
    ρ (wignerSectionChange o s t hs ht x) (wignerInducedMap o s hs ρ g f x) =
      wignerInducedMap o t ht ρ g (fun y => ρ (wignerSectionChange o s t hs ht y) (f y)) x := by
  have h := wigner_section_change_cocycle o s t hs ht g (g⁻¹ • x)
  rw [smul_inv_smul] at h
  change ρ (wignerSectionChange o s t hs ht x)
      (ρ (wignerOrbitCocycle o s hs g (g⁻¹ • x)) (f (g⁻¹ • x))) =
    ρ (wignerOrbitCocycle o t ht g (g⁻¹ • x))
      (ρ (wignerSectionChange o s t hs ht (g⁻¹ • x)) (f (g⁻¹ • x)))
  simpa only [map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply] using
    congrArg (fun k => ρ k (f (g⁻¹ • x))) h

end Coelestis.QuantumFieldTheory
