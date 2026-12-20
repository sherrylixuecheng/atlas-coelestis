import CoelestisStatements.Plasma.PenroseWaterbagMixture

/-!
# PL-13 · Scope-closed symmetric waterbag response root

This statement fixes a finite symmetric waterbag profile by its positive band
edges and nonnegative heights.  Integrability and sign are therefore explicit
in the finite profile hypotheses, and the threshold is stated as the sum of
the zero-speed responses.  The conclusion is only a real positive imaginary-
axis response root.  It does not derive a Vlasov dispersion relation or the
general Penrose criterion.
-/

set_option autoImplicit false
open scoped BigOperators
namespace Coelestis.Plasma

/-- A prescribed finite symmetric waterbag profile has a response root below
its explicit threshold. -/
theorem penrose_scope_closed_waterbag_response_root {ι : Type*} [Fintype ι]
    (a b h : ι → ℝ) (B k : ℝ) (hB : 0 < B) (hk : 0 < k)
    (ha : ∀ i, 0 < a i) (hab : ∀ i, a i < b i) (hh : ∀ i, 0 ≤ h i)
    (hbound : ∀ i, b i ≤ B)
    (hThreshold : k ^ 2 < ∑ i, 2 * h i * (1 / a i - 1 / b i)) :
    ∃ η : ℝ, 0 < η ∧ η < B ∧
      (∑ i, waterbagDielectricResponse (a i) (b i) (h i) ((η : ℂ) * Complex.I)) =
        (k : ℂ) ^ 2 := by
  sorry

end Coelestis.Plasma
