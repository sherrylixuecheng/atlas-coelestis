import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Flory equilibrium radius (PS-22)

In d spatial dimensions use aR²/N+bN²/Rᵈ for the trial free energy with
a,b,N,R positive and natural d>0. The unique positive minimizer
satisfies R^(d+2)=d b N³/(2a), yielding the exponent 3/(d+2) with the usual
Flory model. This does not establish a polymer scaling limit.
-/

set_option autoImplicit false

namespace Coelestis.SoftMatter

private theorem flory_deriv (a b N R : ℝ) (d : ℕ) (hN : 0 < N) (hR : 0 < R) :
    deriv (fun x : ℝ => a * x ^ 2 / N + b * N ^ 2 / x ^ (d + 1)) R =
      (2 * a * R ^ (d + 3) - ((d + 1 : ℕ) : ℝ) * b * N ^ 3) / (N * R ^ (d + 2)) := by
  have hElastic : HasDerivAt (fun x : ℝ => a * x ^ 2 / N) (2 * a * R / N) R := by
    exact ((((hasDerivAt_id R).pow 2).const_mul a).div_const N).congr_deriv (by
      dsimp
      ring)
  have hExcluded : HasDerivAt (fun x : ℝ => b * N ^ 2 / x ^ (d + 1))
      (-b * N ^ 2 * ((d + 1 : ℕ) : ℝ) / R ^ (d + 2)) R := by
    apply ((hasDerivAt_const R (b * N ^ 2)).div ((hasDerivAt_id R).pow (d + 1))
      (pow_ne_zero (d + 1) hR.ne')).congr_deriv
    simp only [id_eq, Nat.add_sub_cancel, zero_mul, Pi.pow_apply, mul_one, pow_succ R (d + 1),
      pow_succ R d]
    field_simp [hR.ne', pow_ne_zero d hR.ne']
    ring
  rw [(hElastic.fun_add hExcluded).deriv]
  have hRpower : R ^ (d + 2) ≠ 0 := pow_ne_zero _ hR.ne'
  have hNormalized :
      2 * a * R / N + -b * N ^ 2 * ((d + 1 : ℕ) : ℝ) / R ^ (d + 2) =
        (2 * a * R ^ (d + 3) - ((d + 1 : ℕ) : ℝ) * b * N ^ 3) /
          (N * R ^ (d + 2)) := by
    rw [show d + 3 = (d + 2) + 1 by omega, pow_succ R (d + 2)]
    field_simp [hN.ne', hRpower]
    ring
  exact hNormalized

/-- Exact stationary scale in the elastic-plus-excluded-volume trial energy. -/
theorem flory_stationary_radius (a b N R : ℝ) (d : ℕ)
    (ha : 0 < a) (hN : 0 < N) (hR : 0 < R) :
    deriv (fun x : ℝ => a * x ^ 2 / N + b * N ^ 2 / x ^ (d + 1)) R = 0 ↔
      R ^ (d + 3) = ((d + 1 : ℕ) : ℝ) * b * N ^ 3 / (2 * a) := by
  have hRpower : R ^ (d + 2) ≠ 0 := pow_ne_zero _ hR.ne'
  rw [flory_deriv a b N R d hN hR, div_eq_zero_iff, or_iff_left (mul_ne_zero hN.ne' hRpower),
    sub_eq_zero, eq_div_iff (mul_ne_zero two_ne_zero ha.ne')]
  ring_nf

/-- In dimension D=d+1, the unique positive global minimizer scales as N^(3/(D+2)). -/
theorem flory_global_minimum (a b N : ℝ) (d : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hN : 0 < N) :
    let R := (((d + 1 : ℕ) : ℝ) * b * N ^ 3 / (2 * a)) ^ (((d + 3 : ℕ) : ℝ)⁻¹)
    let F := fun x : ℝ => a * x ^ 2 / N + b * N ^ 2 / x ^ (d + 1)
    0 < R ∧ ∀ x : ℝ, 0 < x → x ≠ R → F R < F x := by
  intro R F
  have hR : 0 < R := by unfold R; positivity
  have hpow : R ^ (d + 3) = ((d + 1 : ℕ) : ℝ) * b * N ^ 3 / (2 * a) :=
    Real.rpow_inv_natCast_pow (by positivity) (by omega)
  have hc : ContinuousOn F (Set.Ioi 0) := by
    unfold F
    exact ((continuous_const.mul (continuous_id.pow 2)).div_const N).continuousOn.add
      (continuousOn_const.div (continuous_id.pow (d + 1)).continuousOn
        (fun x hx => pow_ne_zero (d + 1) (ne_of_gt (show 0 < x from hx))))
  have hd (x : ℝ) (hx : 0 < x) :
      deriv F x = 2 * a * (x ^ (d + 3) - R ^ (d + 3)) / (N * x ^ (d + 2)) := by
    unfold F
    rw [flory_deriv a b N x d hN hx, hpow]
    field_simp
  refine ⟨hR, fun x hx hne => ?_⟩
  rcases lt_or_gt_of_ne hne with h | h
  · have hanti : StrictAntiOn F (Set.Ioc 0 R) := by
      apply strictAntiOn_of_deriv_neg (convex_Ioc 0 R) (hc.mono Set.Ioc_subset_Ioi_self)
      rw [interior_Ioc]
      intro y hy
      rw [hd y hy.1]
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity)
        (sub_neg.mpr (pow_lt_pow_left₀ hy.2 hy.1.le (by omega)))) (mul_pos hN (pow_pos hy.1 _))
    exact hanti ⟨hx, h.le⟩ ⟨hR, le_rfl⟩ h
  · have hmono : StrictMonoOn F (Set.Ici R) := by
      apply strictMonoOn_of_deriv_pos (convex_Ici R) (hc.mono (Set.Ici_subset_Ioi.mpr hR))
      rw [interior_Ici]
      intro y hy
      have hRy : R < y := hy
      rw [hd y (hR.trans hRy)]
      exact div_pos (mul_pos (by positivity)
        (sub_pos.mpr (pow_lt_pow_left₀ hRy hR.le (by omega)))) (mul_pos hN (pow_pos (hR.trans hRy) _))
    exact hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr h.le) h

end Coelestis.SoftMatter
