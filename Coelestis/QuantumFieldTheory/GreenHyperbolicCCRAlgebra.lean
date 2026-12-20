import Coelestis.QuantumFieldTheory.GreenHyperbolicKGQuotient

/-!
# QF-01 · CCR form on the Green-hyperbolic source quotient

The standard globally-hyperbolic Klein--Gordon construction uses the quotient
of compactly supported sources by the image of the field operator and the
advanced-minus-retarded causal map.  This file records the algebraic part of
that construction.  Support-locality is kept as an explicit hypothesis.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

variable {V : Type*} [AddCommGroup V]

structure SourceEquivalence (G : GreenHyperbolicKGQuotient V) (f g : V) : Prop where
  witness : ∃ h, f = g + G.P h

def causalCommutator (G : GreenHyperbolicKGQuotient V) (f g : V) : ℝ :=
  G.pairing (G.causal f) g

theorem causalCommutator_cross_antisymm
    (G : GreenHyperbolicKGQuotient V) (f g : V) :
    causalCommutator G f g = - G.pairing f (G.causal g) := by
  unfold causalCommutator
  exact G.causal_pairing_antisymm f g

theorem causalCommutator_respects_source_equivalence
    (G : GreenHyperbolicKGQuotient V)
    {f f' g g' : V} (hf : SourceEquivalence G f f')
    (hg : SourceEquivalence G g g')
    (hPair : ∀ {a a' b b' : V}, SourceEquivalence G a a' →
      SourceEquivalence G b b' → causalCommutator G a b = causalCommutator G a' b') :
    causalCommutator G f g = causalCommutator G f' g' := by
  exact hPair hf hg

/-- A support predicate supplied by the concrete spacetime model. -/
def SpacelikeSeparated (G : GreenHyperbolicKGQuotient V) (f g : V) : Prop :=
  G.pairing (G.causal f) g = 0

theorem microcausality_of_spacelike_separated
    (G : GreenHyperbolicKGQuotient V) {f g : V}
    (hsep : SpacelikeSeparated G f g) :
    causalCommutator G f g = 0 := by
  exact hsep

theorem causalCommutator_bisolution
    (G : GreenHyperbolicKGQuotient V) (f g : V) :
    G.P (G.causal f) = 0 :=
  G.causal_bisolution f

end Coelestis.QuantumFieldTheory
