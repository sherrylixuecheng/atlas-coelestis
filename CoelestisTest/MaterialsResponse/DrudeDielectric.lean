import Coelestis.MaterialsResponse.DrudeDielectric

/-!
# Tests for MR-03 · Drude dielectric function and reflectivity

1. **The hypotheses can hold together**: with `ω_p = 2`, `ω = 1`, `γ = 0`, `ε = −3` and
   `n = i√3` satisfies `n² = ε`, so `drude_total_reflection` applies and gives `R = 1`.
2. **Known answers**: `ε(ω = 1; ω_p = 2, γ = 0) = −3`; `ε(ω = 2; ω_p = 1, γ = 0) = 3/4`;
   `R(n = 3) = ((3 − 1)/(3 + 1))² = 1/4`; with damping, `ε(ω = 1; ω_p = 1, γ = 1) = (1 + i)/2`.
-/

namespace Coelestis.MaterialsResponse.Test

open Coelestis.MaterialsResponse Complex

/-- Known answer: `ε = 1 − 4/1 = −3` below the plasma edge. -/
private theorem epsilon_below : drudeEpsilon 2 0 1 = -3 := by
  rw [drudeEpsilon_lossless]; norm_num

/-- Known answer: `ε = 1 − 1/4 = 3/4` above the plasma edge. -/
private theorem epsilon_above : drudeEpsilon 1 0 2 = 3 / 4 := by
  rw [drudeEpsilon_lossless]; norm_num

/-- Known answer with damping: `ε = 1 − 1/(1 + i) = (1 + i)/2`. -/
private theorem epsilon_damped : drudeEpsilon 1 1 1 = (1 + I) / 2 := by
  unfold drudeEpsilon
  have h : (1 : ℂ) + I ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  push_cast
  field_simp
  ring_nf
  simp

/-- Test 1: `n = i√3` is a refractive index for `ε = −3`, and the reflectivity is one. -/
private theorem total_reflection_witness :
    ((Real.sqrt 3 : ℂ) * I) ^ 2 = drudeEpsilon 2 0 1 ∧
      normalReflectivity ((Real.sqrt 3 : ℂ) * I) = 1 := by
  have hsq : ((Real.sqrt 3 : ℂ) * I) ^ 2 = drudeEpsilon 2 0 1 := by
    rw [epsilon_below, mul_pow, I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    push_cast; ring
  exact ⟨hsq, drude_total_reflection (by norm_num) (by norm_num) hsq⟩

/-- Known answer: `R(3) = 1/4`. -/
private theorem reflectivity_three : normalReflectivity 3 = 1 / 4 := by
  unfold normalReflectivity
  rw [Complex.normSq_div]
  norm_num [Complex.normSq_apply]

/-- Test 2: the above-plasma branch exists for `ω_p = 1`, `ω = 2`. -/
private theorem partial_reflection_witness :
    ∃ n : ℂ, n ^ 2 = drudeEpsilon 1 0 2 ∧ 0 < n.re ∧
      0 < normalReflectivity n ∧ normalReflectivity n < 1 :=
  (drude_partial_reflection_above_plasma (by norm_num) (by norm_num)).2

end Coelestis.MaterialsResponse.Test
