import CoelestisStatements.Plasma.WoltjerPeriodicHelicity

/-!
# PL-06 · Propagation of the magnetic divergence constraint

For a jointly twice continuously differentiable magnetic field obeying
a curl-form induction equation, the spatial divergence has zero time
derivative. The proof commutes the mixed partial derivatives of the
magnetic field and uses the existing divergence-of-curl identity on
each spatial slice of the induction flux. The physical ideal-MHD
flux is the velocity crossed with the magnetic field. No initial
divergence constraint is needed for conservation; initially zero
divergence is then preserved. These are classical pointwise results.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open scoped BigOperators

/-- The divergence of a classical magnetic field is constant in time under
curl-form induction, in particular for the ideal induction flux. -/
theorem ideal_mhd_divergence_preserved
    (B : ℝ × (Fin 3 → ℝ) → Fin 3 → ℝ)
    (F : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ)
    (hB : ContDiff ℝ 2 B) (hF : ∀ t, ContDiff ℝ 2 (F t))
    (hInd : ∀ t x, fderiv ℝ B (t, x) (1, 0) = torusCurl (F t) x)
    (s t : ℝ) (x : Fin 3 → ℝ) :
    torusDiv (fun y ↦ B (t, y)) x = torusDiv (fun y ↦ B (s, y)) x := by
  sorry

end Coelestis.Plasma
