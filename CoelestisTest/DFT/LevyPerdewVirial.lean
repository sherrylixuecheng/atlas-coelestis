import Coelestis.DFT.LevyPerdewVirial

/-! # DF-22 · Tests of the Levy–Perdew virial statements -/

namespace Coelestis.DFT

open Filter MeasureTheory
open scoped Topology

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private theorem regular_zero_potential (n : ℝ³ → ℝ) :
    VirialPotentialRegularity n (fun _ => 0) := by
  constructor
  · exact Filter.Eventually.of_forall fun _ => differentiableAt_const 0
  · simp [aestronglyMeasurable_const]
  · simp
  · simp [aestronglyMeasurable_const]
  · refine ⟨Set.univ, Filter.univ_mem, fun _ => 0, integrable_zero _ _ _, ?_⟩
    exact Filter.Eventually.of_forall fun _ => by simp

/-- The exchange hypotheses hold with zero exchange functional and potential. -/
example (n : ℝ³ → ℝ) :
    (0 : ℝ) = -potentialVirial n (fun _ => 0) := by
  apply levyPerdew_exchange_virial n (fun _ => 0) (fun _ => 0)
  · exact regular_zero_potential n
  · simpa [scaledPotentialPairing] using hasDerivAt_const (1 : ℝ) (0 : ℝ)
  · simp

/-- An affine coupling curve gives zero virial with reference exchange–correlation
energy minus one and correlation kinetic energy one. -/
example (n : ℝ³ → ℝ) :
    (-1 : ℝ) + (3 - 2) = -potentialVirial n (fun _ => 0) := by
  let E : ℝ → ℝ := fun γ => γ ^ 2 - 2 * γ
  let F : ℝ → ℝ := fun coupling => 3 + 4 * coupling
  have hVariation :
      HasDerivAt (fun γ => E γ - scaledPotentialPairing n (fun _ => 0) γ) 0 1 := by
    simp only [scaledPotentialPairing, mul_zero, integral_zero, sub_zero]
    convert ((hasDerivAt_id (1 : ℝ)).pow 2).sub
      ((hasDerivAt_id (1 : ℝ)).const_mul 2) using 1
    · funext γ
      simp [E, Pi.sub_apply, Pi.pow_apply]
    · norm_num
  have hScale : E =ᶠ[𝓝 (1 : ℝ)] fun γ => γ ^ 2 * (F γ⁻¹ - 2) - γ * 6 := by
    filter_upwards [eventually_ne_nhds (one_ne_zero : (1 : ℝ) ≠ 0)] with γ hγ
    dsimp [E, F]
    field_simp
    ring
  have hCoupling : HasDerivAt F 4 1 := by
    simpa [F] using ((hasDerivAt_id (1 : ℝ)).const_mul 4).const_add 3
  have hVirial := levyPerdew_xc_virial n (fun _ => 0) E F 3 4 2 6
    (regular_zero_potential n) hVariation hScale hCoupling (by norm_num [F])
  norm_num [E] at hVirial ⊢
  exact hVirial

end Coelestis.DFT
