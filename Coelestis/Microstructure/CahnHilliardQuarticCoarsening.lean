import Coelestis.Microstructure.CahnHilliardCellInterpolation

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
  let E := cahnHilliardEnergy chQuarticWell 2 D c
  have dpos : 0 < D := by linarith
  have well : ContDiff ℝ 3 chQuarticWell := by unfold chQuarticWell; fun_prop
  have pde_unit (t x : ℝ) :
      deriv (fun s => c s x) t =
        (1 : ℝ) * deriv (deriv (cahnHilliardPotential chQuarticWell 2 c t)) x := by
    simpa only [one_mul] using hPDE t x
  have admissible (t : ℝ) :
      ContDiff ℝ 1 (c t) ∧ c t D = c t 0 ∧ cahnHilliardMass D c t = 0 :=
    ⟨(hC.comp (contDiff_const.prodMk contDiff_id :
        ContDiff ℝ 4 (fun x : ℝ => (t,x)))).of_le (by norm_num),
      by simpa only [zero_add] using hPer t 0,
      (cahnHilliardMass_const_of_contDiff hC well hPer pde_unit t 0).trans hzero⟩
  have cutoff (t : ℝ) (ht : 0 ≤ t) : E t ≤ D / 4 :=
    (cahnHilliardEnergy_antitone_of_contDiff zero_le_one dpos.le hC well hPer pde_unit ht).trans
      hsmall
  have interp (t : ℝ) (ht : 0 ≤ t) :
      0 < E t ∧ 1 ≤ E t * chPrimitiveLength D c t := by
    obtain ⟨smooth, cyclic, mean⟩ := admissible t
    exact ch_quartic_cell_interpolation hD c t smooth cyclic mean (cutoff t ht)
  apply cahnHilliard_primitive_coarsening dpos hT hC well hPer hPDE hPot hPotEnd
    hFlux hCJ hCt
  · exact fun t ht => (interp t ht.1).1
  · exact fun t ht => (interp t ht.1).2
  · exact hlong

end Coelestis.Microstructure
