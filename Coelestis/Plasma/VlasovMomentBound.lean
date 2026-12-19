import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-!
# Conditional velocity moment growth bound (PL-33)

For a positive m-th velocity moment M=Uᵐ, suppose differentiating the
transport equation has already given M′ ≤ m A Uᵐ⁻¹. This is the usual
moment differential inequality after Hölder, with a supplied uniform
field bound and with the conserved mass factor absorbed into A.
Cancel the positive chain-rule factor to obtain U′ ≤ A. An elementary
mean-value estimate gives M(t) ≤ (U(0)+At)ᵐ throughout the interval.
Derivation of the field bound from Poisson and the global classical
existence argument remain outside this result.
-/

set_option autoImplicit false

open Set

namespace Coelestis.Plasma

/-- A known bound on the rate of a velocity moment gives an explicit
polynomial bound once the positive moment root is differentiable. -/
theorem vlasov_moment_le_pow_of_rate
    (m : ℕ) (A T : ℝ) (U U' : ℝ → ℝ) (hm : m ≠ 0)
    (hU : ∀ t ∈ Icc 0 T, 0 < U t)
    (hd : ∀ t ∈ Icc 0 T, HasDerivAt U (U' t) t)
    (hRate : ∀ t ∈ Icc 0 T, deriv (fun s ↦ U s ^ m) t ≤
      (m : ℝ) * A * U t ^ (m - 1))
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    U t ^ m ≤ (U 0 + A * t) ^ m := by
  have hBound (s : ℝ) (hs : s ∈ Icc 0 T) : U' s ≤ A := by
    have hFactor : 0 < (m : ℝ) * U s ^ (m - 1) :=
      mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hm) (pow_pos (hU s hs) _)
    have h := hRate s hs
    rw [((hd s hs).fun_pow m).deriv] at h
    apply (mul_le_mul_iff_of_pos_left hFactor).mp
    simpa only [mul_assoc, mul_comm, mul_left_comm] using h
  let g : ℝ → ℝ := fun s ↦ U s - A * s
  have hg (s : ℝ) (hs : s ∈ Icc 0 T) : HasDerivAt g (U' s - A) s := by
    have hLinear : HasDerivAt (fun x : ℝ ↦ A * x) A s := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id s).const_mul A
    exact (hd s hs).fun_sub hLinear
  have hAnti : AntitoneOn g (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
    · exact fun s hs ↦ (hg s hs).continuousAt.continuousWithinAt
    · intro s hs
      exact (hg s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs' := interior_subset hs
      rw [(hg s hs').deriv]
      exact sub_nonpos.mpr (hBound s hs')
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have hle : U t ≤ U 0 + A * t := by
    have h := hAnti h0 ht ht.1
    dsimp [g] at h
    linarith
  exact pow_le_pow_left₀ (hU t ht).le hle m

end Coelestis.Plasma
