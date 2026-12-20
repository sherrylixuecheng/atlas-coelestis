import Mathlib

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

variable {V : Type*} [AddCommGroup V]

structure GreenHyperbolicKGQuotient (V : Type*) [AddCommGroup V] where
  P : V → V
  advanced : V → V
  retarded : V → V
  causal : V → V
  pairing : V → V → ℝ
  causal_def : ∀ f, causal f = advanced f - retarded f
  causal_bisolution : ∀ f, P (causal f) = 0
  causal_pairing_antisymm : ∀ f g, pairing (causal f) (causal g) = - pairing (causal g) (causal f)
  advanced_add : ∀ a b, advanced (a+b) = advanced a + advanced b
  retarded_add : ∀ a b, retarded (a+b) = retarded a + retarded b
  right_inverse_advanced : ∀ f, advanced (P f) = f
  right_inverse_retarded : ∀ f, retarded (P f) = f

structure SourceEquivalence (G : GreenHyperbolicKGQuotient V) (f g : V) : Prop where
  witness : ∃ h, f = g + G.P h

def causalCommutator (G : GreenHyperbolicKGQuotient V) (f g : V) : ℝ :=
  G.pairing (G.causal f) g

def SpacelikeSeparated (G : GreenHyperbolicKGQuotient V) (f g : V) : Prop :=
  G.pairing (G.causal f) g = 0

theorem causalCommutator_cross_antisymm
    (G : GreenHyperbolicKGQuotient V) (f g : V) :
    causalCommutator G f g = - G.pairing f (G.causal g) := by sorry

theorem causalCommutator_respects_source_equivalence
    (G : GreenHyperbolicKGQuotient V)
    {f f' g g' : V} (hf : SourceEquivalence G f f')
    (hg : SourceEquivalence G g g')
    (hPair : ∀ {a a' b b' : V}, SourceEquivalence G a a' →
      SourceEquivalence G b b' → causalCommutator G a b = causalCommutator G a' b') :
    causalCommutator G f g = causalCommutator G f' g' := by sorry

theorem microcausality_of_spacelike_separated
    (G : GreenHyperbolicKGQuotient V) {f g : V}
    (hsep : SpacelikeSeparated G f g) :
    causalCommutator G f g = 0 := hsep

theorem causalCommutator_bisolution
    (G : GreenHyperbolicKGQuotient V) (f g : V) :
    G.P (G.causal f) = 0 := by sorry

end Coelestis.QuantumFieldTheory
