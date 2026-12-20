import Coelestis.QuantumFieldTheory.GreenHyperbolicKG

/-!
# QF-01 · Source quotient for a Green-hyperbolic Klein--Gordon operator

The standard CCR construction identifies compactly supported sources modulo the
image of the Klein--Gordon operator.  This file records the representative-level
calculation needed for that quotient.  The right-inverse laws are explicit,
which is the hypothesis that makes the causal map descend to the quotient.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

variable {V : Type*} [AddCommGroup V]

structure GreenHyperbolicKGQuotient (V : Type*) [AddCommGroup V]
    extends GreenHyperbolicKG V where
  advanced_add : ∀ a b, advanced (a + b) = advanced a + advanced b
  retarded_add : ∀ a b, retarded (a + b) = retarded a + retarded b
  right_inverse_advanced : ∀ f, advanced (P f) = f
  right_inverse_retarded : ∀ f, retarded (P f) = f

namespace GreenHyperbolicKGQuotient

 theorem causal_on_image_zero (G : GreenHyperbolicKGQuotient V) (h : V) :
    G.causal (G.P h) = 0 := by
  rw [show G.causal (G.P h) = G.advanced (G.P h) - G.retarded (G.P h) by rfl]
  rw [G.right_inverse_advanced, G.right_inverse_retarded]
  exact sub_self h

 theorem causal_respects_source_equivalence (G : GreenHyperbolicKGQuotient V)
    {f g h : V} (heq : f = g + G.P h) :
    G.causal f = G.causal g := by
  rw [heq]
  have hcausal_add : G.causal (g + G.P h) = G.causal g + G.causal (G.P h) := by
    unfold GreenHyperbolicKG.causal
    rw [G.advanced_add, G.retarded_add]
    abel
  rw [hcausal_add, G.causal_on_image_zero, add_zero]

 theorem causal_pairing_respects_source_equivalence (G : GreenHyperbolicKGQuotient V)
    {f f' g g' : V} (hf : ∃ h, f = f' + G.P h)
    (hg : ∃ h, g = g' + G.P h) :
    G.pairing (G.causal f) (G.causal g) =
      G.pairing (G.causal f') (G.causal g') := by
  rw [G.causal_respects_source_equivalence hf.choose_spec]
  rw [G.causal_respects_source_equivalence hg.choose_spec]

 theorem quotient_commutator_well_defined (G : GreenHyperbolicKGQuotient V)
    {f g f' g' : V} (hf : ∃ h, f = f' + G.P h) (hg : ∃ h, g = g' + G.P h) :
    G.causal f = G.causal f' ∧ G.causal g = G.causal g' := by
  constructor
  · exact G.causal_respects_source_equivalence hf.choose_spec
  · exact G.causal_respects_source_equivalence hg.choose_spec

end GreenHyperbolicKGQuotient
end Coelestis.QuantumFieldTheory
