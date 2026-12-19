import Mathlib

/-!
# EL-10 · Green's second identity for regular fields on a box

For regular complex scalar fields, the divergence of the Green current
is the difference of the two Laplacian pairings. The cross derivatives
cancel before integrating. On a rectangular box the volume pairing is
therefore the oriented sum of face fluxes. The singular source limit,
unbounded boundary, and aperture trace model require separate arguments.
-/

set_option autoImplicit false

namespace Coelestis.Electromagnetism

open Set MeasureTheory
open scoped BigOperators

/-- A coordinate unit direction for partial derivatives on a rectangular box. -/
def kirchhoffBoxAxis {n : ℕ} (i : Fin (n + 1)) : Fin (n + 1) → ℝ :=
  Pi.single i 1

/-- Green's identity on a rectangular box for two scalar fields with
continuous first partials and specified derivatives of those partials. -/
theorem kirchhoff_box_green_identity {n : ℕ}
    (a b : Fin (n + 1) → ℝ) (hab : a ≤ b)
    (u g : (Fin (n + 1) → ℝ) → ℂ)
    (du dg : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] ℂ)
    (ddu ddg : Fin (n + 1) → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] ℂ)
    (hu : ∀ x, HasFDerivAt u (du x) x)
    (hg : ∀ x, HasFDerivAt g (dg x) x)
    (hdu : ∀ i x, HasFDerivAt (fun y => du y (kirchhoffBoxAxis i)) (ddu i x) x)
    (hdg : ∀ i x, HasFDerivAt (fun y => dg y (kirchhoffBoxAxis i)) (ddg i x) x)
    (hIntegrable : IntegrableOn (fun x =>
      u x * (∑ i, ddg i x (kirchhoffBoxAxis i)) -
        g x * (∑ i, ddu i x (kirchhoffBoxAxis i))) (Icc a b)) :
    let flux := fun i x => u x * dg x (kirchhoffBoxAxis i) - g x * du x (kirchhoffBoxAxis i)
    (∫ x in Icc a b, u x * (∑ i, ddg i x (kirchhoffBoxAxis i)) -
        g x * (∑ i, ddu i x (kirchhoffBoxAxis i))) =
      ∑ i : Fin (n + 1),
        ((∫ z in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
            flux i (Fin.insertNth i (b i) z)) -
         ∫ z in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
            flux i (Fin.insertNth i (a i) z)) := by
  sorry

end Coelestis.Electromagnetism
