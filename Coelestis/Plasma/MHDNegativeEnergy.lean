import Coelestis.Plasma.CoerciveMHDEnergy
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# PL-10 · Growth driven by negative perturbation energy

For the mass-normalized displacement model with symmetric bounded stiffness,
a global classical solution released from rest in a direction of negative
potential energy has a squared displacement growing at least quadratically.
The virial identity bounds the second derivative below by minus twice the
conserved doubled energy. The result assumes existence of the trajectory and
does not construct the ideal-MHD force operator, its domain, or a growing eigenmode.

Proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Negative initial potential energy yields a growing displacement lower bound.
In particular the coefficient of the quadratic term is positive when the
initial potential quadratic form is negative. -/
theorem mhd_displacement_sq_ge_of_release_from_rest
    (A : H →L[ℝ] H) (hSym : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ)
    (q v : ℝ → H) (hq : ∀ t, HasDerivAt q (v t) t)
    (hv : ∀ t, HasDerivAt v (-A (q t)) t) (hRest : v 0 = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖q 0‖ ^ 2 - ⟪q 0, A (q 0)⟫_ℝ * t ^ 2 ≤ ‖q t‖ ^ 2 := by
  let E := ⟪q 0, A (q 0)⟫_ℝ
  let g : ℝ → ℝ := fun s => ⟪q s, v s⟫_ℝ + E * s
  have henergy (s : ℝ) : ⟪v s, v s⟫_ℝ + ⟪q s, A (q s)⟫_ℝ = E := by
    simpa [mhdPerturbationEnergy, hRest, E] using
      mhd_perturbation_energy_conserved A hSym q v hq hv 0 s
  have hg (s : ℝ) : HasDerivAt g (2 * ⟪v s, v s⟫_ℝ) s := by
    have h := ((hq s).inner ℝ (hv s)).fun_add (hasDerivAt_const_mul (x := s) E)
    convert h using 1
    rw [inner_neg_right]
    linarith [henergy s]
  have hgMono : Monotone g := monotone_of_deriv_nonneg
    (fun s => (hg s).differentiableAt) (fun s => by
      rw [(hg s).deriv, real_inner_self_eq_norm_sq]
      positivity)
  have hg0 : g 0 = 0 := by simp [g, hRest]
  let f : ℝ → ℝ := fun s => ⟪q s, q s⟫_ℝ + E * s ^ 2
  have hf (s : ℝ) : HasDerivAt f (2 * g s) s := by
    have h := ((hq s).inner ℝ (hq s)).fun_add (((hasDerivAt_id s).fun_pow 2).const_mul E)
    convert h using 1 <;> simp only [f, g, id_eq, real_inner_comm (v s) (q s)] <;> ring
  have hfMono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
      (fun s _ => (hf s).continuousAt.continuousWithinAt)
      (fun s _ => (hf s).differentiableAt.differentiableWithinAt)
    intro s hs
    rw [(hf s).deriv]
    have hs0 : 0 ≤ s := interior_subset hs
    have : 0 ≤ g s := by
      rw [← hg0]
      exact hgMono hs0
    positivity
  have h := hfMono (Set.mem_Ici.mpr (le_refl (0 : ℝ))) (Set.mem_Ici.mpr ht) ht
  simp only [f, real_inner_self_eq_norm_sq, zero_pow (by decide : (2 : ℕ) ≠ 0),
    mul_zero, add_zero] at h
  linarith

/-- A strictly negative initial potential energy gives strict growth at every
positive time under the same release-from-rest hypotheses. -/
theorem mhd_displacement_sq_gt_of_negative_potential
    (A : H →L[ℝ] H) (hSym : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ)
    (q v : ℝ → H) (hq : ∀ t, HasDerivAt q (v t) t)
    (hv : ∀ t, HasDerivAt v (-A (q t)) t) (hRest : v 0 = 0)
    {t : ℝ} (ht : 0 < t)
    (hNeg : ⟪q 0, A (q 0)⟫_ℝ < 0) :
    ‖q 0‖ ^ 2 < ‖q t‖ ^ 2 := by
  have hbound := mhd_displacement_sq_ge_of_release_from_rest
    A hSym q v hq hv hRest ht.le
  have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht
  have hgain : 0 < -⟪q 0, A (q 0)⟫_ℝ * t ^ 2 :=
    mul_pos (neg_pos.mpr hNeg) ht2
  linarith

end Coelestis.Plasma
