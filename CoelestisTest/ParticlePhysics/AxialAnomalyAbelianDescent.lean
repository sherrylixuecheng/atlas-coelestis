import Coelestis.ParticlePhysics.AxialAnomalyAbelianDescent

/-! PP-10 · A nonconstant background with a nonzero local anomaly density. -/

set_option autoImplicit false
open scoped BigOperators Matrix

namespace Coelestis.ParticlePhysics

local notation "Point₄" => (Fin 4 → ℝ)

private noncomputable def potential : Fin 4 → Point₄ → ℝ :=
  ![fun _ => 0, fun x => (x 0) ^ 2, fun _ => 0, fun x => x 2]

private noncomputable def samplePoint : Point₄ := ![1, 0, 0, 0]

private theorem coordinatePartial (μ ν : Fin 4) (x : Point₄) :
    abjPartial μ (fun y => y ν) x = if ν = μ then 1 else 0 := by
  let P := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) ν
  change fderiv ℝ (fun y => P y) x (Pi.single μ 1) = _
  rw [P.hasFDerivAt.fderiv]
  simp [P, Pi.single_apply, eq_comm]

private theorem squarePartial (μ : Fin 4) (x : Point₄) :
    abjPartial μ (fun y => (y 0) ^ 2) x = 2 * x 0 * (if (0 : Fin 4) = μ then 1 else 0) := by
  let P := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0
  change fderiv ℝ (fun y => (P y) ^ 2) x (Pi.single μ 1) = _
  rw [(P.hasFDerivAt.pow 2).fderiv]
  simp [P, Pi.single_apply, smul_eq_mul, eq_comm]

example :
    ((-(1 ^ 2 / (4 * Real.pi ^ 2)) *
      ∑ μ, abjPartial μ (abjChernSimonsCurrent potential μ) samplePoint : ℝ) : ℂ) =
      -(1 / (Real.pi : ℂ) ^ 2) := by
  have hSmooth (i : Fin 4) : ContDiffAt ℝ 2 (potential i) samplePoint := by
    fin_cases i <;> simp [potential] <;> fun_prop
  have hField : (fun μ ν => (abjAbelianField potential μ ν samplePoint : ℂ)) =
      fieldTensor 2 0 0 0 0 1 := by
    have hConst (μ : Fin 4) (x : Point₄) : abjPartial μ (fun _ => (0 : ℝ)) x = 0 := by
      simp [abjPartial]
    funext μ ν
    fin_cases μ <;> fin_cases ν <;>
      norm_num [abjAbelianField, potential, samplePoint, fieldTensor, coordinatePartial,
        squarePartial, hConst]
  rw [abj_abelian_chern_simons_divergence 1 potential samplePoint hSmooth,
    hField, wardDensityFour, levi_contraction]
  push_cast
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  field_simp [hπ] <;> ring

end Coelestis.ParticlePhysics
