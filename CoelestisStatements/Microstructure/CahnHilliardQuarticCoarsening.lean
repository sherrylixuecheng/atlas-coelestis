import CoelestisStatements.Microstructure.CahnHilliardCellInterpolation

/-!
# MK-15 · Time-integrated coarsening for a periodic quartic double well

For unit mobility and κ = 2, propagate zero mass and the energy-density
cutoff from the initial data. Apply the cell interpolation pointwise
and the existing primitive-length dissipation theorem. The conclusion
is the time-integrated lower bound, not a pointwise growth law.
-/

set_option autoImplicit false
open Set Function Coelestis.PhaseTransformations
namespace Coelestis.Microstructure

theorem ch_quartic_coarsening {D T : ℝ} (hD : 27 ≤ D) (hT : 0 ≤ T)
    {c : ℝ → ℝ → ℝ}
    (hC : ContDiff ℝ 4 (uncurry c))
    (hPer : ∀ t x, c t (x + D) = c t x)
    (hPDE : ∀ t x, deriv (fun s => c s x) t =
      deriv (deriv (cahnHilliardPotential chQuarticWell 2 c t)) x)
    (hPot : ∀ t, Differentiable ℝ (cahnHilliardPotential chQuarticWell 2 c t))
    (hPotEnd : ∀ t, cahnHilliardPotential chQuarticWell 2 c t D =
      cahnHilliardPotential chQuarticWell 2 c t 0)
    (hFlux : ∀ t, Differentiable ℝ
      (deriv (cahnHilliardPotential chQuarticWell 2 c t)))
    (hCJ : Continuous (uncurry (fun t => deriv
      (cahnHilliardPotential chQuarticWell 2 c t))))
    (hCt : Continuous (uncurry (fun t => deriv (deriv
      (cahnHilliardPotential chQuarticWell 2 c t)))))
    (hzero : cahnHilliardMass D c 0 = 0)
    (hsmall : cahnHilliardEnergy chQuarticWell 2 D c 0 ≤ D / 4)
    (hlong : 128 * chPrimitiveLength D c 0 ^ 3 ≤ 3 * T) :
    3 * T / 128 ≤ (∫ t in (0 : ℝ)..T,
      cahnHilliardEnergy chQuarticWell 2 D c t ^ 2) ^ 3 := by
  sorry

end Coelestis.Microstructure
