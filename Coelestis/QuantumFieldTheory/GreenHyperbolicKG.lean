import Coelestis.QuantumFieldTheory.KleinGordonCausalCCR

/-!
# QF-01 · Green-hyperbolic Klein--Gordon bridge

This is the algebraic core of the standard globally-hyperbolic construction.
Advanced and retarded Green operators are supplied with their inverse and
support laws.  The causal propagator is then derived as their difference.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

variable {V : Type*} [AddCommGroup V]

structure GreenHyperbolicKG (V : Type*) [AddCommGroup V] where
  P : V → V
  P_add : ∀ a b, P (a + b) = P a + P b
  P_neg : ∀ a, P (-a) = - P a
  P_sub : ∀ a b, P (a - b) = P a - P b
  advanced : V → V
  retarded : V → V
  left_inverse_advanced : ∀ f, P (advanced f) = f
  left_inverse_retarded : ∀ f, P (retarded f) = f
  pairing : V → V → ℝ
  pairing_sub_left : ∀ a b c, pairing (a - b) c = pairing a c - pairing b c
  pairing_add_left : ∀ a b c, pairing (a + b) c = pairing a c + pairing b c
  pairing_neg_left : ∀ a b, pairing (-a) b = - pairing a b
  pairing_add_right : ∀ a b c, pairing a (b + c) = pairing a b + pairing a c
  pairing_neg_right : ∀ a b, pairing a (-b) = - pairing a b
  pairing_sub_right : ∀ a b c, pairing a (b - c) = pairing a b - pairing a c
  adjoint_green : ∀ f g, pairing (advanced f) g = pairing f (retarded g)
  adjoint_retarded : ∀ f g, pairing (retarded f) g = pairing f (advanced g)

def GreenHyperbolicKG.causal (G : GreenHyperbolicKG V) (f : V) : V :=
  G.advanced f - G.retarded f

theorem GreenHyperbolicKG.causal_bisolution
    (G : GreenHyperbolicKG V) (f : V) :
    G.P (G.causal f) = 0 := by
  rw [show G.causal f = G.advanced f - G.retarded f by rfl]
  rw [G.P_sub, G.left_inverse_advanced, G.left_inverse_retarded]
  exact sub_self f

theorem GreenHyperbolicKG.causal_pairing_antisymm
    (G : GreenHyperbolicKG V) (f g : V) :
    G.pairing (G.causal f) g = - G.pairing f (G.causal g) := by
  change G.pairing (G.advanced f - G.retarded f) g = - G.pairing f (G.advanced g - G.retarded g)
  rw [G.pairing_sub_left, G.adjoint_green, G.adjoint_retarded, G.pairing_sub_right]
  ring

theorem GreenHyperbolicKG.causal_ccr
    (G : GreenHyperbolicKG V) (f g : V) :
    G.pairing (G.causal f) g = - G.pairing f (G.causal g) :=
  G.causal_pairing_antisymm f g

end Coelestis.QuantumFieldTheory
