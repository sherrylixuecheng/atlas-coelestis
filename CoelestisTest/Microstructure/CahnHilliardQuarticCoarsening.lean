import Coelestis.Microstructure.CahnHilliardQuarticCoarsening

/-! MK-33 · Tests for `ch_quartic_coarsening`.

Partial witness: the period `D = 32` and horizon `T = 64` are concrete and their
hypotheses are discharged. The field `c` and its regularity, periodicity, PDE and
initial-data hypotheses stay abstract: a zero-mass classical solution of the
quartic Cahn–Hilliard equation with energy at most `D/4` has no closed form
(constants with zero mass are `c = 0`, whose energy is `D`, see below). -/

set_option autoImplicit false
open Set Function Coelestis.PhaseTransformations
namespace Coelestis.Microstructure

-- Known answer: the quartic well vanishes at the pure phases and equals one at zero.
example : chQuarticWell 1 = 0 ∧ chQuarticWell (-1) = 0 ∧ chQuarticWell 0 = 1 := by
  norm_num [chQuarticWell]

-- Known answer: the homogeneous zero state has zero mass ...
example : cahnHilliardMass 32 (fun _ _ => 0) 0 = 0 := by
  simp [cahnHilliardMass]

-- ... and energy exactly `D = 32`, so the cutoff `E₀ ≤ D/4` excludes it.
example : cahnHilliardEnergy chQuarticWell 2 32 (fun _ _ => 0) 0 = 32 := by
  norm_num [cahnHilliardEnergy, chQuarticWell, intervalIntegral.integral_const, smul_eq_mul]

example : cahnHilliardEnergy chQuarticWell 2 32 (fun _ _ => 0) 0 > 32 / 4 := by
  norm_num [cahnHilliardEnergy, chQuarticWell, intervalIntegral.integral_const, smul_eq_mul]

-- Application at `D = 32`, `T = 64`: the time-integrated squared energy cubed is at least `3/2`.
example {c : ℝ → ℝ → ℝ}
    (hC : ContDiff ℝ 4 (uncurry c))
    (hPer : ∀ t x, c t (x + 32) = c t x)
    (hPDE : ∀ t x, deriv (fun s => c s x) t =
      deriv (deriv (cahnHilliardPotential chQuarticWell 2 c t)) x)
    (hPot : ∀ t, Differentiable ℝ (cahnHilliardPotential chQuarticWell 2 c t))
    (hPotEnd : ∀ t, cahnHilliardPotential chQuarticWell 2 c t 32 =
      cahnHilliardPotential chQuarticWell 2 c t 0)
    (hFlux : ∀ t, Differentiable ℝ
      (deriv (cahnHilliardPotential chQuarticWell 2 c t)))
    (hCJ : Continuous (uncurry (fun t => deriv
      (cahnHilliardPotential chQuarticWell 2 c t))))
    (hCt : Continuous (uncurry (fun t => deriv (deriv
      (cahnHilliardPotential chQuarticWell 2 c t)))))
    (hzero : cahnHilliardMass 32 c 0 = 0)
    (hsmall : cahnHilliardEnergy chQuarticWell 2 32 c 0 ≤ 32 / 4)
    (hlong : 128 * chPrimitiveLength 32 c 0 ^ 3 ≤ 3 * 64) :
    (3 : ℝ) / 2 ≤ (∫ t in (0 : ℝ)..64,
      cahnHilliardEnergy chQuarticWell 2 32 c t ^ 2) ^ 3 := by
  have h := ch_quartic_coarsening (D := 32) (T := 64) (by norm_num) (by norm_num)
    hC hPer hPDE hPot hPotEnd hFlux hCJ hCt hzero hsmall hlong
  calc (3 : ℝ) / 2 = 3 * 64 / 128 := by norm_num
    _ ≤ _ := h

end Coelestis.Microstructure
