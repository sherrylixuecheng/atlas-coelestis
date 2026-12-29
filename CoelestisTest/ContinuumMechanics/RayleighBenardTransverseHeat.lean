import Coelestis.ContinuumMechanics.RayleighBenardTransverseHeat

/-! # FL-20 · Nonzero transverse data and the first Neumann shear mode -/

set_option autoImplicit false
open MeasureTheory Set
open scoped NNReal

namespace CoelestisTest.ContinuumMechanics

open Coelestis.ContinuumMechanics DFT.Continuum.Line.GroundState

local notation "Iμ" => (volume.restrict (Ioo (0 : ℝ) 1))

/-- The arbitrary-data theorem applies to a nonzero mode at Pr = 2 and k = 3. -/
example : ∃ (f : Lp ℝ 2 Iμ) (u : ℝ → ℝ → ℝ) (U : ℝ≥0 → Lp ℝ 2 Iμ),
    f ≠ 0 ∧ Continuous U ∧ U 0 = f ∧
    (∀ t : ℝ≥0, 0 < (t : ℝ) → U t =ᵐ[Iμ] u t) ∧
    ∀ t, 0 < t → deriv (u t) 0 = 0 ∧ deriv (u t) 1 = 0 := by
  let f := cb 1
  have hf : f ≠ 0 := by
    intro h
    have hnorm := cb.orthonormal.norm_eq_one 1
    change ‖f‖ = 1 at hnorm
    rw [h, norm_zero] at hnorm
    exact zero_ne_one hnorm
  obtain ⟨u, U, hContinuous, hInitial, _, hAe, _, _, _, _, _, _, hPlate⟩ :=
    rayleigh_benard_transverse_heat 2 18 (by norm_num) (by norm_num) f
  exact ⟨f, u, U, hf, hContinuous, hInitial, hAe, hPlate⟩

/-- The first cosine profile obeys free slip and decays at the known rate for Pr = 2, k = 3. -/
example (t : ℝ) :
    let u := fun s z : ℝ => Real.exp (-(2 * Real.pi ^ 2 + 18) * s) * Real.cos (Real.pi * z)
    deriv (u t) 0 = 0 ∧ deriv (u t) 1 = 0 ∧
      deriv (fun s => u s 0) t = -(2 * Real.pi ^ 2 + 18) * u t 0 := by
  let r := -(2 * Real.pi ^ 2 + 18)
  have hx (z : ℝ) :
      HasDerivAt (fun x => Real.exp (r * t) * Real.cos (Real.pi * x))
        (Real.exp (r * t) * (-Real.sin (Real.pi * z) * Real.pi)) z := by
    simpa using (((hasDerivAt_id z).const_mul Real.pi).cos).const_mul (Real.exp (r * t))
  have ht : HasDerivAt (fun s => Real.exp (r * s) * Real.cos (Real.pi * 0))
      (r * (Real.exp (r * t) * Real.cos (Real.pi * 0))) t := by
    have hExp : HasDerivAt (fun s : ℝ => Real.exp (r * s)) (Real.exp (r * t) * r) t := by
      have h := ((hasDerivAt_id t).const_mul r).exp
      change HasDerivAt (fun s : ℝ => Real.exp (r * s)) (Real.exp (r * t) * (r * 1)) t at h
      simpa only [mul_one] using h
    exact (hExp.mul_const (Real.cos (Real.pi * 0))).congr_deriv (by ring)
  change deriv (fun x => Real.exp (r * t) * Real.cos (Real.pi * x)) 0 = 0 ∧
    deriv (fun x => Real.exp (r * t) * Real.cos (Real.pi * x)) 1 = 0 ∧ _
  rw [(hx 0).deriv, (hx 1).deriv]
  exact ⟨by simp, by simp, ht.deriv⟩

end CoelestisTest.ContinuumMechanics
