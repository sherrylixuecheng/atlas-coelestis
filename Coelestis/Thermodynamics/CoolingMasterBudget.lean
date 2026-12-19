import Mathlib

/-!
# TH-23 · Finite-time cooling from a time-dependent master equation

Take a two-state system with any finite set of auxiliary states. The
rates may vary with time. Bound only jumps from the excited sector to
the ground sector. Internal redistribution cancels exactly and heating
can only increase the residual excitation. A differentiable accumulated
escape budget gives a time and channel-count bound, without assuming any
time law for the accessible bath bandwidth. This is a classical jump
model and does not constrain general coherent control.
-/

set_option autoImplicit false
open Set
namespace Coelestis.Thermodynamics

variable {V : Type*} [Fintype V]

/-- Sum the forward equation over the excited sector. -/
theorem cooling_excited_sector_loss (p : Bool × V → ℝ) (k : Bool × V → Bool × V → ℝ)
    (L : ℝ) (hp : ∀ x, 0 ≤ p x) (hk : ∀ x y, 0 ≤ k x y)
    (hcap : ∀ i, (∑ j, k (true,i) (false,j)) ≤ L) :
    0 ≤ L * (∑ i, p (true,i)) +
      ∑ i : V, ∑ y, (p y * k y (true,i) - p (true,i) * k (true,i) y) := by
  have hcancel : (∑ i : V, ∑ j : V,
      (p (true,j)*k (true,j) (true,i) - p (true,i)*k (true,i) (true,j))) = 0 := by
    simp only [Finset.sum_sub_distrib]
    rw [Finset.sum_comm (f := fun i j => p (true,j)*k (true,j) (true,i)), sub_self]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Finset.sum_add_distrib,
    hcancel, zero_add, add_zero]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hi := Finset.sum_nonneg (s := Finset.univ) (fun j _ =>
    mul_nonneg (hp (false,j)) (hk (false,j) (true,i)))
  nlinarith [mul_le_mul_of_nonneg_left (hcap i) (hp (true,i))]

/-- A finite integrated escape budget leaves a positive fraction of the
initial excited population, irrespective of internal bath rates. -/
theorem cooling_master_floor
    (p : ℝ → Bool × V → ℝ) (k : ℝ → Bool × V → Bool × V → ℝ)
    (B L : ℝ → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (hp : ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ p t x)
    (hk : ∀ t ∈ Icc 0 T, ∀ x y, 0 ≤ k t x y)
    (hcap : ∀ t ∈ Icc 0 T, ∀ i, (∑ j, k t (true,i) (false,j)) ≤ L t)
    (hb : ∀ t ∈ Icc 0 T, HasDerivAt B (L t) t)
    (hd : ∀ t ∈ Icc 0 T, ∀ x, HasDerivAt (fun s => p s x)
      (∑ y, (p t y * k t y x - p t x * k t x y)) t) :
    Real.exp (B 0 - B T) * (∑ i, p 0 (true,i)) ≤ ∑ i, p T (true,i) := by
  let F := fun t => Real.exp (B t) * ∑ i, p t (true,i)
  have hf (t : ℝ) (ht : t ∈ Icc 0 T) :
      DifferentiableAt ℝ F t ∧ 0 ≤ deriv F t := by
    have hs := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hd t ht (true,i))
    have he : HasDerivAt F
        (Real.exp (B t) * L t * (∑ i, p t (true, i)) +
          Real.exp (B t) * ∑ i, ∑ y,
            (p t y * k t y (true, i) - p t (true, i) * k t (true, i) y)) t :=
      (hb t ht).exp.fun_mul hs
    refine ⟨he.differentiableAt, ?_⟩
    rw [he.deriv]
    have h := cooling_excited_sector_loss (p t) (k t) (L t) (hp t ht) (hk t ht) (hcap t ht)
    convert mul_nonneg (Real.exp_pos (B t)).le h using 1 <;> ring
  have hm : MonotoneOn F (Icc 0 T) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t ht => (hf t ht).1.continuousAt.continuousWithinAt)
      (fun t ht => (hf t (interior_subset ht)).1.differentiableWithinAt)
      (fun t ht => (hf t (interior_subset ht)).2)
  have h := hm (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT
  rw [Real.exp_sub, div_mul_eq_mul_div, div_le_iff₀ (Real.exp_pos _), mul_comm _ (Real.exp (B T))]
  exact h

/-- A Gibbs output at temperature θ requires a budget diverging as 1/θ. -/
theorem cooling_budget_gibbs (p B Δ θ : ℝ) (hp : 0 < p) (hθ : 0 < θ)
    (hf : Real.exp (-B) * p ≤ Real.exp (-Δ/θ) / (1 + Real.exp (-Δ/θ))) :
    Δ / θ + Real.log p ≤ B := by
  have hu := hf.trans (div_le_self (Real.exp_pos _).le (by linarith [Real.exp_pos (-Δ/θ)]))
  have h := Real.log_le_log (mul_pos (Real.exp_pos _) hp) hu
  rw [Real.log_mul (Real.exp_pos _).ne' hp.ne', Real.log_exp, Real.log_exp, neg_div] at h
  linarith

/-- A uniform per-channel rate over N accessible targets supplies an
explicit budget proportional to N times duration. -/
theorem cooling_channel_budget (k : V → V → ℝ) (κ : ℝ) (hk : ∀ i j, k i j ≤ κ)
    (i : V) : (∑ j, k i j) ≤ Fintype.card V * κ := by
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hk i j)

end Coelestis.Thermodynamics
