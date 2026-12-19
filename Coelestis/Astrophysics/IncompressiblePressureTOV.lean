import PhyslibAlpha.Relativity.General.Schwarzschild.IncompressibleSphere
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# Hydrostatic equilibrium for the incompressible interior (AC-22)

Verify the Tolman–Oppenheimer–Volkoff pressure equation for the imported Schwarzschild
incompressible-sphere pressure. In units c = 1, absorb G into the enclosed mass
μ(r) = r³/(2 Rc²) and use 4πG = 3/(2ρ₀ Rc²). Positive radius strictly inside the surface
and the strict central-pressure bound keep every relevant denominator nonzero.
-/

set_option autoImplicit false

namespace Coelestis.Astrophysics

open GeneralRelativity

/-- The areal-radius pressure of the incompressible Schwarzschild interior solves TOV. -/
theorem incompressible_pressure_tov (S : IncompressibleSphere)
    (hBound : 1 / 3 < S.cosChia) {r : ℝ} (hr : 0 < r) (hrA : r < S.Ra) :
    let P := fun x => S.pressure (Real.arcsin (x / S.Rc))
    let m := r ^ 3 / (2 * S.Rc ^ 2)
    HasDerivAt P
      (-(S.ρ₀ + P r) * (m + (3 / (2 * S.ρ₀ * S.Rc ^ 2)) * r ^ 3 * P r) /
        (r * (r - 2 * m))) r := by
  let A := S.cosChia
  let Q := fun x : ℝ => 1 - x ^ 2 / S.Rc ^ 2
  let C := fun x : ℝ => Real.sqrt (Q x)
  let P := fun x : ℝ => S.ρ₀ * (2 * A / (3 * A - C x)) - S.ρ₀
  let D := 3 * A - C r
  let m := r ^ 3 / (2 * S.Rc ^ 2)
  have hRad : r < S.Rc := hrA.trans S.Ra_lt_Rc
  have hRc := S.Rc_pos.ne'
  have hρ := S.ρ₀_pos.ne'
  have hQ : 0 < Q r := by
    apply sub_pos.mpr
    apply (div_lt_one (sq_pos_of_pos S.Rc_pos)).mpr
    nlinarith
  have hCSq : C r ^ 2 = Q r := Real.sq_sqrt hQ.le
  have hC : C r ≠ 0 := (Real.sqrt_pos.mpr hQ).ne'
  have hC1 : C r ≤ 1 := by
    apply (Real.sqrt_le_left (by norm_num)).mpr
    dsimp [Q]
    nlinarith [div_nonneg (sq_nonneg r) (sq_nonneg S.Rc)]
  have hD : D ≠ 0 := (show 0 < 3 * A - C r by linarith).ne'
  have hP : (fun x => S.pressure (Real.arcsin (x / S.Rc))) = P := by
    funext x
    simp only [IncompressibleSphere.pressure, Real.cos_arcsin, div_pow, P, C, Q, A]
  simp only [hP, congrFun hP r]
  change HasDerivAt P
    (-(S.ρ₀ + P r) * (m + (3 / (2 * S.ρ₀ * S.Rc ^ 2)) * r ^ 3 * P r) /
      (r * (r - 2 * m))) r
  have hQ' : HasDerivAt Q (-(2 * r / S.Rc ^ 2)) r := by
    have h := (((hasDerivAt_id' r).pow 2).div_const (S.Rc ^ 2)).const_sub 1
    simpa [Q] using h
  have hC' : HasDerivAt C (-r / (S.Rc ^ 2 * C r)) r := by
    refine (hQ'.sqrt hQ.ne').congr_deriv ?_
    change -(2 * r / S.Rc ^ 2) / (2 * C r) = _
    field_simp
  have hP' := (((hasDerivAt_const r (2 * A)).div (hC'.const_sub (3 * A)) hD).const_mul
    S.ρ₀).sub_const S.ρ₀
  have hNumerator : m + (3 / (2 * S.ρ₀ * S.Rc ^ 2)) * r ^ 3 * P r =
      r ^ 3 / S.Rc ^ 2 * (C r / D) := by
    change m + (3 / (2 * S.ρ₀ * S.Rc ^ 2)) * r ^ 3 * (S.ρ₀ * (2 * A / D) - S.ρ₀) = _
    unfold m
    field_simp [hD]
    dsimp only [D]
    ring
  have hDenominator : r * (r - 2 * m) = r ^ 2 * C r ^ 2 := by
    rw [hCSq]
    dsimp only [Q, m]
    field_simp
  rw [hNumerator, hDenominator]
  refine hP'.congr_deriv ?_
  change S.ρ₀ * ((0 * D - 2 * A * -(-r / (S.Rc ^ 2 * C r))) / D ^ 2) =
    -(S.ρ₀ + P r) * (r ^ 3 / S.Rc ^ 2 * (C r / D)) / (r ^ 2 * C r ^ 2)
  change _ = -(S.ρ₀ + (S.ρ₀ * (2 * A / D) - S.ρ₀)) *
    (r ^ 3 / S.Rc ^ 2 * (C r / D)) / (r ^ 2 * C r ^ 2)
  field_simp [hr.ne', hC, hD, hRc]
  ring

end Coelestis.Astrophysics
