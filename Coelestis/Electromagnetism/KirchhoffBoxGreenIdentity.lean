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
  dsimp only
  let J (i : Fin (n + 1)) (x : Fin (n + 1) → ℝ) :=
    u x * dg x (kirchhoffBoxAxis i) - g x * du x (kirchhoffBoxAxis i)
  let dJ (i : Fin (n + 1)) (x : Fin (n + 1) → ℝ) :=
    (u x • ddg i x + dg x (kirchhoffBoxAxis i) • du x) -
      (g x • ddu i x + du x (kirchhoffBoxAxis i) • dg x)
  have hJ (i : Fin (n + 1)) (x : Fin (n + 1) → ℝ) :
      HasFDerivAt (J i) (dJ i x) x := by
    simpa only [J, dJ] using!
      (((hu x).fun_mul (hdg i x)).fun_sub ((hg x).fun_mul (hdu i x)))
  have hDiv (x : Fin (n + 1) → ℝ) :
      (∑ i, dJ i x (kirchhoffBoxAxis i)) =
        u x * (∑ i, ddg i x (kirchhoffBoxAxis i)) -
          g x * (∑ i, ddu i x (kirchhoffBoxAxis i)) := by
    calc
      _ = ∑ i, (u x * ddg i x (kirchhoffBoxAxis i) -
          g x * ddu i x (kirchhoffBoxAxis i)) := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [dJ, ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
          ContinuousLinearMap.smul_apply, smul_eq_mul]
        ring
      _ = _ := by rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
  have hInt : IntegrableOn (fun x => ∑ i, dJ i x (Pi.single i 1)) (Icc a b) := by
    change IntegrableOn (fun x => ∑ i, dJ i x (kirchhoffBoxAxis i)) (Icc a b)
    simpa only [hDiv] using hIntegrable
  have h := integral_divergence_of_hasFDerivAt_off_countable' a b hab J dJ
    ∅ Set.countable_empty
    (fun i => (continuous_iff_continuousAt.2 fun x => (hJ i x).continuousAt).continuousOn)
    (fun x _ i => hJ i x) hInt
  have hDivSingle (x : Fin (n + 1) → ℝ) :
      (∑ i, dJ i x (Pi.single i 1)) =
        u x * (∑ i, ddg i x (kirchhoffBoxAxis i)) -
          g x * (∑ i, ddu i x (kirchhoffBoxAxis i)) := hDiv x
  simpa only [hDivSingle, J] using h

end Coelestis.Electromagnetism
