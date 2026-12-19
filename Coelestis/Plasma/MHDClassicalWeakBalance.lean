import Mathlib

/-!
# PL-14 · From classical stress equilibrium to the weak test identity

For a differentiable stress with zero row divergence and a differentiable
vector test vanishing on the faces of a rectangular box, apply the
product rule and the divergence theorem to the stress contracted with the
test. This gives the weak identity used in cutoff virial arguments for
tests supported inside a suitable box. Cutoff construction and the
unbounded-domain limit are separate.
-/

set_option autoImplicit false
namespace Coelestis.Plasma

open MeasureTheory Set
open scoped BigOperators

/-- Classical row-wise equilibrium implies the integrated stress test on a box. -/
theorem mhd_classical_stress_weak_box
    (a b : Fin 3 → ℝ) (hab : a ≤ b)
    (T : Fin 3 → Fin 3 → (Fin 3 → ℝ) → ℝ)
    (v : Fin 3 → (Fin 3 → ℝ) → ℝ)
    (hT : ∀ i j, Differentiable ℝ (T i j)) (hv : ∀ i, Differentiable ℝ (v i))
    (hEq : ∀ x i, ∑ j, fderiv ℝ (T i j) x (Pi.single j 1) = 0)
    (hFace : ∀ i j (y : Fin 2 → ℝ),
      v i (Fin.insertNth j (a j) y) = 0 ∧ v i (Fin.insertNth j (b j) y) = 0)
    (hInt : IntegrableOn (fun x => ∑ i, ∑ j, T i j x *
        fderiv ℝ (v i) x (Pi.single j 1)) (Icc a b)) :
    (∫ x in Icc a b, ∑ i, ∑ j, T i j x * fderiv ℝ (v i) x (Pi.single j 1)) = 0 := by
  let flux := fun j (x : Fin 3 → ℝ) => ∑ i, T i j x * v i x
  let D := fun j (x : Fin 3 → ℝ) => ∑ i, (T i j x • fderiv ℝ (v i) x +
    v i x • fderiv ℝ (T i j) x)
  have hD (j : Fin 3) (x : Fin 3 → ℝ) : HasFDerivAt (flux j) (D j x) x := by
    exact HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      ((hT i j x).hasFDerivAt.mul (hv i x).hasFDerivAt)
  have hDiv (x : Fin 3 → ℝ) :
      (∑ j, D j x (Pi.single j 1)) =
        ∑ i, ∑ j, T i j x * fderiv ℝ (v i) x (Pi.single j 1) := by
    simp only [D, ContinuousLinearMap.sum_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hEq x i, mul_zero, add_zero]
  have hDInt : IntegrableOn (fun x => ∑ j, D j x (Pi.single j 1)) (Icc a b) := by
    simpa only [hDiv] using hInt
  have hc (j : Fin 3) : Continuous (flux j) :=
    (show Differentiable ℝ (flux j) from fun x => (hD j x).differentiableAt).continuous
  have hFront (j : Fin 3) (y : Fin 2 → ℝ) : flux j (Fin.insertNth j (b j) y) = 0 := by
    have hz (i : Fin 3) := (hFace i j y).2
    simp [flux, hz]
  have hBack (j : Fin 3) (y : Fin 2 → ℝ) : flux j (Fin.insertNth j (a j) y) = 0 := by
    have hz (i : Fin 3) := (hFace i j y).1
    simp [flux, hz]
  have h := integral_divergence_of_hasFDerivAt_off_countable' a b hab flux D ∅ countable_empty
    (fun j => (hc j).continuousOn) (fun x _ j => hD j x) hDInt
  simpa only [hDiv, hFront, hBack, Finset.sum_const_zero, integral_zero, sub_self] using h

end Coelestis.Plasma
