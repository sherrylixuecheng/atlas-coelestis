import Mathlib

/-!
# GR-15 · Dimension four forces affine second-jet dependence under the triple-index rule

Along a line of metric second jets the Hessian of one output component
contracts ten-index coefficients with the direction twice. Assume the
normal-tensor rule that a component with any index appearing at least
three times vanishes. Pigeonholing and two mean-value arguments then
exclude nonlinear dependence along every such line. Deriving the rule
from naturality and the divergence identity, and classifying the surviving
linear tensors, remain separate steps.
-/

set_option autoImplicit false
open Set Filter Topology
namespace Coelestis.GeneralRelativity

/-- Two output indices plus two four-slot jet variations exceed 2 × 4. -/
theorem lovelock_ten_slot_zero (T : (Fin 10 → Fin 4) → ℝ)
    (hr : ∀ i : Fin 10 → Fin 4, ∀ y : Fin 4,
      2 < (Finset.univ.filter fun j => i j = y).card → T i = 0)
    (i : Fin 10 → Fin 4) : T i = 0 := by
  by_contra hne
  have hfiber (y : Fin 4) : (Finset.univ.filter fun j => i j = y).card ≤ 2 :=
    Nat.le_of_not_gt fun hy => hne (hr i y hy)
  have htotal : 10 = ∑ y : Fin 4, (Finset.univ.filter fun j => i j = y).card := by
    simpa using (Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Fin 10))) (t := (Finset.univ : Finset (Fin 4)))
      (f := i) (fun _ _ => Finset.mem_univ _))
  have hcapacity : 10 ≤ 8 := calc
    10 = ∑ y : Fin 4, (Finset.univ.filter fun j => i j = y).card := htotal
    _ ≤ ∑ _ : Fin 4, (2 : ℕ) := Finset.sum_le_sum fun y _ => hfiber y
    _ = 8 := by decide
  omega

/-- Integrate the vanishing Hessian along an arbitrary fixed jet line. -/
theorem lovelock_affine_jet_line (f : ℝ → ℝ) (hf : Differentiable ℝ f)
    (hd : Differentiable ℝ (deriv f))
    (T : ℝ → (Fin 10 → Fin 4) → ℝ) (w : (Fin 10 → Fin 4) → ℝ)
    (hr : ∀ t (i : Fin 10 → Fin 4) (y : Fin 4),
      2 < (Finset.univ.filter fun j => i j = y).card → T t i = 0)
    (he : ∀ t, deriv (deriv f) t = ∑ i, T t i * w i)
    (t : ℝ) : f t = f 0 + t * deriv f 0 := by
  have hsecond (x : ℝ) : deriv (deriv f) x = 0 := by
    simp [he x, lovelock_ten_slot_zero (T x) (hr x)]
  have hconstant (x : ℝ) : deriv f x = deriv f 0 :=
    is_const_of_deriv_eq_zero hd hsecond x 0
  have hsecant (a b : ℝ) (hab : a < b) : f b - f a = deriv f 0 * (b - a) := by
    obtain ⟨c, _, hc⟩ := exists_deriv_eq_slope f hab
      hf.continuous.continuousOn hf.differentiableOn
    rw [hconstant c] at hc
    exact ((eq_div_iff (sub_ne_zero.mpr hab.ne')).mp hc).symm
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hs := hsecant t 0 ht
    rw [zero_sub, mul_neg, mul_comm (deriv f 0)] at hs
    linarith
  · simp
  · have hs := hsecant 0 t ht
    rw [sub_zero, mul_comm (deriv f 0)] at hs
    linarith

end Coelestis.GeneralRelativity
