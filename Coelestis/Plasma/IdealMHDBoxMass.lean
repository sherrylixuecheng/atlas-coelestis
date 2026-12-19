import Coelestis.Plasma.IdealMHDBoxConservation

/-!
# PL-06 · Mass balance on a fixed Cartesian box

For C¹ density and velocity satisfying the advective continuity equation,
the derivative of the mass in a fixed box is minus the outward transport
of density by the fluid. The product rule gives the conservative flux
and the fixed-box divergence identity yields the integral balance.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open MeasureTheory Matrix Set
open scoped BigOperators

local notation "R3" => (Fin 3 → ℝ)

/-- Fixed-volume mass balance from the material continuity equation. -/
theorem ideal_mhd_mass_box_balance
    (a b : R3) (hab : a ≤ b) (t : ℝ) (ρ : ℝ → R3 → ℝ) (u : ℝ → R3 → R3)
    (hρ : ContDiff ℝ 1 (Function.uncurry ρ))
    (hu : ContDiff ℝ 1 (Function.uncurry u))
    (hMass : ∀ x ∈ Icc a b, fderiv ℝ (fun s => ρ s x) t 1 +
      fderiv ℝ (ρ t) x (u t x) +
      ρ t x * (∑ j, fderiv ℝ (u t) x (Pi.single j 1) j) = 0) :
    HasDerivAt (fun s => ∫ x in Icc a b, ρ s x)
      (-mhdBoxFlux a b (fun x j => ρ t x * u t x j)) t := by
  let F := fun x j => ρ t x * u t x j
  have hpair : ContDiff ℝ 1 (fun x : R3 => (t, x)) := contDiff_const.prodMk contDiff_id
  have hρx : Differentiable ℝ (ρ t) := (hρ.comp hpair).differentiable one_ne_zero
  have hux : Differentiable ℝ (u t) := (hu.comp hpair).differentiable one_ne_zero
  have hF : Differentiable ℝ F := by
    intro x
    apply differentiableAt_pi.mpr
    intro j
    let L := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j
    exact (hρx x).mul (L.differentiableAt.comp x (hux x))
  apply mhd_box_balance a b hab t ρ F hρ hF
  intro x hx
  have hflux (j : Fin 3) :
      fderiv ℝ F x (Pi.single j 1) j =
        fderiv ℝ (ρ t) x (Pi.single j 1) * u t x j +
          ρ t x * fderiv ℝ (u t) x (Pi.single j 1) j := by
    let L := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j
    have hd₁ := (L.hasFDerivAt.comp x (hF x).hasFDerivAt).fderiv
    have hd₂ := ((hρx x).hasFDerivAt.mul
      (L.hasFDerivAt.comp x (hux x).hasFDerivAt)).fderiv
    have hd := congrArg (fun G : R3 →L[ℝ] ℝ => G (Pi.single j 1))
      (hd₁.symm.trans hd₂)
    simp only [L, Function.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, add_apply, smul_apply, smul_eq_mul] at hd
    linear_combination hd
  have hcoord : u t x = ∑ j : Fin 3, u t x j • Pi.single j (1 : ℝ) := by
    ext i
    simp [Pi.single_apply, Pi.smul_apply, smul_eq_mul, mul_ite, Finset.sum_ite_eq']
  have hsum : fderiv ℝ (ρ t) x (u t x) =
      ∑ j, fderiv ℝ (ρ t) x (Pi.single j 1) * u t x j := by
    conv_lhs => rw [hcoord]
    simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
  simp_rw [hflux, Finset.sum_add_distrib, ← Finset.mul_sum, ← hsum]
  linarith [hMass x hx]

end Coelestis.Plasma
