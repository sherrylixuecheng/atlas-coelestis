import Mathlib

/-!
# PL-12 · Helicity conservation with curl integration by parts

Treat magnetic fields and potentials as elements of a real inner-product
space. The continuum calculation needs three identities: curl transfers
between the inner-product slots, the induction source S is pointwise
perpendicular to the field in the integrated pairing, and the gauge term
G is orthogonal to the field. With A' = S + G, B' = curl S and curl A = B,
the helicity derivative vanishes. The identities are explicit hypotheses;
constructing boundary domains, potentials and a compact inverse is separate.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open scoped InnerProductSpace
/-- The helicity chain rule cancels both induction contributions and the gauge term. -/
theorem woltjer_gauge_induction_helicity {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (curl : H → H) (A B S G : ℝ → H)
    (hA : ∀ t, HasDerivAt A (S t + G t) t)
    (hB : ∀ t, HasDerivAt B (curl (S t)) t)
    (hCurl : ∀ t, curl (A t) = B t)
    (hTransfer : ∀ t, ⟪A t, curl (S t)⟫_ℝ = ⟪curl (A t), S t⟫_ℝ)
    (hPerp : ∀ t, ⟪S t, B t⟫_ℝ = 0)
    (hGauge : ∀ t, ⟪G t, B t⟫_ℝ = 0) :
    ∀ t, ⟪A t, B t⟫_ℝ = ⟪A 0, B 0⟫_ℝ := by
  have hDeriv : ∀ t, HasDerivAt (fun s => ⟪A s, B s⟫_ℝ) 0 t := by
    intro t
    have h := (hA t).inner ℝ (hB t)
    rw [inner_add_left, hPerp t, hGauge t, hTransfer t, hCurl t,
      real_inner_comm (S t) (B t), hPerp t] at h
    simpa using h
  intro t
  exact is_const_of_deriv_eq_zero (fun s => (hDeriv s).differentiableAt)
    (fun s => (hDeriv s).deriv) t 0

end Coelestis.Plasma
